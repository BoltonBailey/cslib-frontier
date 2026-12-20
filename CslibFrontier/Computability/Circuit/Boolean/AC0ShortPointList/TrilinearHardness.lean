/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.MassTransfer
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.Decomposition
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductSpan
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Goldreich–Tal Trilinear Function: Width-`b` CNF Correlation Bound

This module defines the explicit **Goldreich–Tal trilinear Boolean function**
([Goldreich and Tal][GoldreichTal2018], [Chukhin et al.][Chukhin2026],
[Li and Zhong][LiZhong2026]):

`T_a(x, y, z) = ∑_{i, j < a} z_{i + j} x_i y_j (mod 2)`

and proves that for any restriction `ρ` of `(x, y)` leaving free coordinate sets `Jx, Jy ⊆ Fin a`
with bounded difference multiplicity `D`, almost all `z ∈ {0, 1}^{2a}` have exponentially small
correlation with **every** width-`b` CNF simultaneously, by combining:

1. **Bilinear character-sum bound**: for any `𝔽₂`-matrix `M` and arbitrary affine terms `u, v, c`,
   `|𝔼_{x, y}[(-1)^{xᵀ M y + u·x + v·y + c}]| ≤ kerCard(M) / 2 ^ |Jx|`.
2. **Cauchy–Schwarz + Jensen moment tail**: for any fixed `1`-bounded function `f`, the fraction of
   `z` with `|𝔼[(-1)^{T_a} · f]| ≥ γ` is at most `γ ^ (-2t) · 𝔼_z[(kerCard(M_z) / 2 ^ |Jx|) ^ t]`.
3. **Echelon-form Toeplitz kernel moment**: every `k`-dimensional subspace of `𝔽₂^{Jx}` has a basis
   with `k` distinct maximum pivots `I ⊆ Jx`; inclusion–exclusion using the difference-multiplicity
   bound `D` gives `|I + Jy| ≥ k · |Jy| / 2`, and back-substitution on `z` bounds
   `Pr_z[M_z|_U = 0] ≤ 2 ^ (-|I + Jy|)`. Summing over `k ≤ t` yields
   `𝔼_z[(kerCard(M_z) / 2 ^ |Jx|) ^ t] ≤ (t + 1) · 2 ^ (-3 * t * r / 8)`.
4. **Point-list union bound (`exists_bad_z_widthCNF_le`)**: applying `exists_pointList_partition`
   and union-bounding over all `2 ^ (m_free * L)` point lists `A` of size `≤ L`
   simultaneously controls **every** width-`b` CNF on the restricted subcube `ρ`.

## Main definitions

* `Cslib.Circuits.Boolean.AC0ShortPointList.trilinearSum`: `T_a(x, y, z) ∈ ZMod 2`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.goldreichTal`: explicit Boolean function family on
  `BitString n` evaluating `T_{n / 4}` on the first `4 * (n / 4)` bits.
* `Cslib.Circuits.Boolean.AC0ShortPointList.diffMult`: difference multiplicity
  `#{j ∈ Jy | j + Δ ∈ Jy}`.

## Main results

* `Cslib.Circuits.Boolean.AC0ShortPointList.exists_bad_z_widthCNF_le`: simultaneous exponential
  correlation bound for `T_a(·, z)|_ρ` against every width-`b` CNF via short point lists.

## References

* [O. Goldreich, A. Tal, *Matrix rigidity of random Toeplitz matrices*][GoldreichTal2018]
* [N. Chukhin, X. Li, I. Mihajlin, Y. Zhong, *Breaking the Parity Barrier for Constant-Depth
  Circuits*][Chukhin2026]
* [X. Li, Y. Zhong, *Short Point Lists for CNFs and Stronger Constant-Depth Circuit
  Hardness*][LiZhong2026]
-/

public section

namespace Cslib.Circuits.Boolean.AC0ShortPointList

open Cslib.BitString Cslib.Circuits.Boolean Cslib.Logic.PL Finset

/-! ### The Goldreich–Tal trilinear function -/

/-- The Goldreich–Tal trilinear form `T_a(x, y, z) = ∑_{i, j < a} z_{i + j} x_i y_j ∈ ZMod 2`
[GoldreichTal2018], [Chukhin2026], [LiZhong2026]. -/
@[expose] def trilinearSum (a : ℕ) (x y : BitString a) (z : BitString (2 * a)) : ZMod 2 :=
  ∑ i : Fin a, ∑ j : Fin a,
    if z ⟨i.val + j.val, by omega⟩ && x i && y j then (1 : ZMod 2) else 0

/-- The explicit **Goldreich–Tal trilinear Boolean function family** on `n` bits:
splits the first `4 * (n / 4)` input bits into `(x, y, z) ∈ {0, 1}^a × {0, 1}^a × {0, 1}^{2a}`
where `a = n / 4`, and outputs `T_a(x, y, z) ∈ Bool`. -/
@[expose] def goldreichTal (n : ℕ) : BooleanFunction n :=
  fun w => decide (trilinearSum (n / 4)
    (fun i => w ⟨i.val, by omega⟩)
    (fun j => w ⟨n / 4 + j.val, by omega⟩)
    (fun k => w ⟨2 * (n / 4) + k.val, by omega⟩) = 1)

/-- Difference multiplicity of a coordinate set `Jy ⊆ Fin a` at shift `Δ`: the number of `j ∈ Jy`
such that `j + Δ ∈ Jy`. -/
@[expose] def diffMult {a : ℕ} (Jy : Finset (Fin a)) (Δ : ℕ) : ℕ :=
  #(Jy.filter fun j : Fin a => ∃ h : j.val + Δ < a, ⟨j.val + Δ, h⟩ ∈ Jy)

/-! ### Bilinear character sum via kernel cardinality -/

/-- Cardinality of the left kernel `{x | ∀ j, ∑ i, M i j * x i = 0}` of a `ZMod 2`-matrix `M`. -/
private def kerCard {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (M : α → β → ZMod 2) : ℕ :=
  #(univ.filter fun x : α → ZMod 2 => ∀ j : β, ∑ i : α, M i j * x i = 0)

private theorem abs_sum_bilinear_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (M : α → β → ZMod 2) (u : α → ZMod 2) (v : β → ZMod 2) (c : ZMod 2) :
    |∑ x : α → ZMod 2, ∑ y : β → ZMod 2,
        signVal (bitEquiv ((∑ i : α, ∑ j : β, M i j * x i * y j) +
          (∑ i : α, u i * x i) + (∑ j : β, v j * y j) + c))| ≤
      (2 : ℝ) ^ Fintype.card β * (kerCard M : ℝ) := by
  classical
  have hdot (w : β → ZMod 2) :
      ∑ y : β → ZMod 2, signVal (bitEquiv (∑ j : β, w j * y j)) =
        if w = 0 then (2 : ℝ) ^ Fintype.card β else 0 := by
    have hsum (s : Finset β) (g : β → ZMod 2) :
        signVal (bitEquiv (∑ i ∈ s, g i)) = ∏ i ∈ s, signVal (bitEquiv (g i)) := by
      induction s using Finset.induction_on with
      | empty => simp [Bool.zero_eq_false]
      | insert a s ha ih => rw [sum_insert ha, prod_insert ha, signVal_bitEquiv_add, ih]
    have h1 (d : ZMod 2) :
        ∑ b : ZMod 2, signVal (bitEquiv (d * b)) = if d = 0 then (2 : ℝ) else 0 := by
      rw [Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide) fun y ⟨h0, h1⟩ => by
        rcases ZMod.eq_zero_or_one y with rfl | rfl <;> contradiction]
      rcases ZMod.eq_zero_or_one d with rfl | rfl <;> norm_num [bitEquiv, signVal]
    rw [show (∑ y : β → ZMod 2, signVal (bitEquiv (∑ j : β, w j * y j))) =
        ∏ j : β, ∑ b : ZMod 2, signVal (bitEquiv (w j * b)) by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun y _ => hsum univ _]
    simp_rw [h1]
    by_cases hw : w = 0
    · subst hw
      simp
    · simp only [hw, ↓reduceIte]
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
      exact Finset.prod_eq_zero (mem_univ j) (by simpa using hj)
  have habs_x (x : α → ZMod 2) :
      |∑ y : β → ZMod 2, signVal (bitEquiv ((∑ i : α, ∑ j : β, M i j * x i * y j) +
          (∑ i : α, u i * x i) + (∑ j : β, v j * y j) + c))| =
      if (fun j : β => (∑ i : α, M i j * x i) + v j) = 0 then (2 : ℝ) ^ Fintype.card β else 0 := by
    rw [show (∑ y : β → ZMod 2, signVal (bitEquiv ((∑ i : α, ∑ j : β, M i j * x i * y j) +
          (∑ i : α, u i * x i) + (∑ j : β, v j * y j) + c))) =
        signVal (bitEquiv ((∑ i : α, u i * x i) + c)) *
          ∑ y : β → ZMod 2, signVal (bitEquiv (∑ j : β, ((∑ i : α, M i j * x i) + v j) * y j)) by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun y _ => by
          rw [← signVal_bitEquiv_add]
          congr 2
          sum_ring,
      abs_mul, abs_signVal, one_mul, hdot]
    split_ifs <;> simp [abs_of_nonneg]
  have hcard_aff : #(univ.filter fun x : α → ZMod 2 =>
      (fun j : β => (∑ i : α, M i j * x i) + v j) = 0) ≤ kerCard M := by
    rcases (univ.filter fun x : α → ZMod 2 =>
        (fun j : β => (∑ i : α, M i j * x i) + v j) = 0).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · simp [hemp]
    · refine card_le_card_of_injOn (· - x₀)
        (fun x hx => mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun j => ?_⟩))
        (fun _ _ _ _ h => sub_left_inj.1 h)
      rw [show (∑ i : α, M i j * (x - x₀) i) =
          ((∑ i : α, M i j * x i) + v j) - ((∑ i : α, M i j * x₀ i) + v j) by
          sum_ring [Pi.sub_apply],
        congrFun (mem_filter.1 hx).2 j, congrFun (mem_filter.1 hx₀).2 j, sub_self]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [habs_x, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_aff) (by positivity)

/-! ### Free-coordinate projection of `T_a(x, y, z)` and Cauchy–Schwarz + Jensen tail -/

/-- Free `x`-coordinates in `Fin a` left unset by `ρ : PartialAssignment (Fin (2 * a))`. -/
@[expose] def freeX {a : ℕ} (ρ : PartialAssignment (Fin (2 * a))) : Finset (Fin a) :=
  univ.filter fun i : Fin a => ρ ⟨i.val, by omega⟩ = none

/-- Free `y`-coordinates in `Fin a` left unset by `ρ : PartialAssignment (Fin (2 * a))`. -/
@[expose] def freeY {a : ℕ} (ρ : PartialAssignment (Fin (2 * a))) : Finset (Fin a) :=
  univ.filter fun j : Fin a => ρ ⟨a + j.val, by omega⟩ = none

private def idxX {a : ℕ} (i : Fin a) : Fin (2 * a) := ⟨i.val, by omega⟩
private def idxY {a : ℕ} (j : Fin a) : Fin (2 * a) := ⟨a + j.val, by omega⟩
private def idxSum {a : ℕ} (i j : Fin a) : Fin (2 * a) := ⟨i.val + j.val, by omega⟩

private def embX (a : ℕ) : Fin a ↪ Fin (2 * a) :=
  ⟨idxX, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩

private def embY (a : ℕ) : Fin a ↪ Fin (2 * a) :=
  ⟨idxY, fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩

theorem card_free_eq_add_freeX_freeY {a : ℕ} (ρ : PartialAssignment (Fin (2 * a))) :
    #ρ.free = #(freeX ρ) + #(freeY ρ) := by
  have heq : ρ.free = (freeX ρ).map (embX a) ∪ (freeY ρ).map (embY a) := by
    ext k
    simp only [PartialAssignment.mem_free, mem_union, mem_map, embX, embY,
      freeX, freeY, mem_filter, mem_univ, true_and]
    refine ⟨fun hk => ?_, fun h => h.elim (fun ⟨_, hi, h⟩ => h ▸ hi) (fun ⟨_, hj, h⟩ => h ▸ hj)⟩
    by_cases hka : k.val < a
    · exact Or.inl ⟨⟨k.val, hka⟩, hk, Fin.ext rfl⟩
    · have hkeq : idxY (⟨k.val - a, by omega⟩ : Fin a) = k := Fin.ext (by dsimp [idxY]; omega)
      exact Or.inr ⟨⟨k.val - a, by omega⟩,
        by rwa [show (⟨a + (k.val - a), _⟩ : Fin (2 * a)) = k from hkeq], hkeq⟩
  have hdisj : Disjoint ((freeX ρ).map (embX a)) ((freeY ρ).map (embY a)) :=
    Finset.disjoint_left.2 fun k h1 h2 => by
      obtain ⟨i, -, rfl⟩ := mem_map.1 h1
      obtain ⟨j, -, hEq⟩ := mem_map.1 h2
      have : a + j.val = i.val := Fin.mk.inj hEq
      omega
  rw [heq, card_union_of_disjoint hdisj, card_map, card_map]

/-- The Toeplitz submatrix `M_z(i, j) = z_{i + j} ∈ ZMod 2` indexed by `freeX ρ × freeY ρ`. -/
private def toeplitzSub {a : ℕ} (ρ : PartialAssignment (Fin (2 * a))) (z : BitString (2 * a))
    (i : freeX ρ) (j : freeY ρ) : ZMod 2 :=
  bitEquiv.symm (z (idxSum i.val j.val))

/-- Correlation of `T_a(·, z)` under `ρ` with `f : BitString (2 * a) → ℝ`. -/
@[expose] noncomputable def trilinearCorr {a : ℕ} (ρ : PartialAssignment (Fin (2 * a)))
    (z : BitString (2 * a)) (f : BitString (2 * a) → ℝ) : ℝ :=
  (∑ w : BitString (2 * a),
      signVal (bitEquiv (trilinearSum a
        (fun i => ρ.fill w ⟨i.val, by omega⟩)
        (fun j => ρ.fill w ⟨a + j.val, by omega⟩) z)) * f w) / (2 : ℝ) ^ (2 * a)

/-- Coordinate-splitting equivalence `BitString (2 * a) ≃ ((freeX ρ → ZMod 2) × (freeY ρ → ZMod 2))
× (ρ.support → Bool)` separating free `x`-, free `y`-, and fixed coordinates. -/
private def splitBitStringEquiv {a : ℕ} (ρ : PartialAssignment (Fin (2 * a))) :
    BitString (2 * a) ≃ ((freeX ρ → ZMod 2) × (freeY ρ → ZMod 2)) × (ρ.support → Bool) where
  toFun w :=
    ((fun i => bitEquiv.symm (w (idxX i.val)), fun j => bitEquiv.symm (w (idxY j.val))),
      fun k => w k.val)
  invFun p k :=
    if hk : k ∈ ρ.support then p.2 ⟨k, hk⟩
    else if hka : k.val < a then
      bitEquiv (p.1.1 ⟨⟨k.val, hka⟩, mem_filter.2 ⟨mem_univ _,
        Option.not_isSome_iff_eq_none.1 fun h => hk (PartialAssignment.mem_support.2 h)⟩⟩)
    else
      bitEquiv (p.1.2 ⟨⟨k.val - a, by omega⟩, mem_filter.2 ⟨mem_univ _, by
        have hkeq : (⟨a + (k.val - a), by omega⟩ : Fin (2 * a)) = k := Fin.ext (by dsimp; omega)
        rw [hkeq]
        exact Option.not_isSome_iff_eq_none.1 fun h => hk (PartialAssignment.mem_support.2 h)⟩⟩)
  left_inv w := funext fun k => by
    dsimp only
    split_ifs with hk hka
    · rfl
    · exact bitEquiv.apply_symm_apply (w k)
    · have hkeq : idxY (⟨k.val - a, by omega⟩ : Fin a) = k := Fin.ext (by dsimp [idxY]; omega)
      rw [hkeq, bitEquiv.apply_symm_apply]
  right_inv := fun ⟨⟨x, y⟩, r⟩ =>
    Prod.ext (Prod.ext (funext fun i => by
      have hns : idxX i.val ∉ ρ.support := by
        rw [PartialAssignment.mem_support, idxX, (mem_filter.1 i.property).2]
        simp
      have hlt : (idxX i.val).val < a := i.val.isLt
      dsimp only
      rw [dite_eq_right hns, dite_eq_left hlt, bitEquiv.symm_apply_apply]
      exact congrArg x (Subtype.ext (Fin.ext rfl)))
      (funext fun j => by
      have hns : idxY j.val ∉ ρ.support := by
        rw [PartialAssignment.mem_support, idxY, (mem_filter.1 j.property).2]
        simp
      have hlt : ¬ ((idxY j.val).val < a) := by dsimp [idxY]; omega
      dsimp only
      rw [dite_eq_right hns, dite_eq_right hlt, bitEquiv.symm_apply_apply]
      exact congrArg y (Subtype.ext (Fin.ext (by dsimp [idxY]; omega)))))
      (funext fun k => dite_eq_left k.property)

/-- Under `splitBitStringEquiv`, the restricted trilinear form `T_a(ρ.fill w, z)` expands into
the Toeplitz bilinear form on `(freeX ρ, freeY ρ)` plus linear and constant terms independent of
`ρ.support`. -/
private theorem trilinearSum_splitBitString {a : ℕ} (ρ : PartialAssignment (Fin (2 * a)))
    (z : BitString (2 * a)) (x : freeX ρ → ZMod 2) (y : freeY ρ → ZMod 2) (r : ρ.support → Bool) :
    let Fx := freeX ρ
    let Fy := freeY ρ
    let fixedX (i : Fin a) : ZMod 2 := bitEquiv.symm ((ρ (idxX i)).getD false)
    let fixedY (j : Fin a) : ZMod 2 := bitEquiv.symm ((ρ (idxY j)).getD false)
    let uLin (i : Fx) : ZMod 2 := ∑ j ∈ univ \ Fy, bitEquiv.symm (z (idxSum i.val j)) * fixedY j
    let vLin (j : Fy) : ZMod 2 := ∑ i ∈ univ \ Fx, bitEquiv.symm (z (idxSum i j.val)) * fixedX i
    let cConst : ZMod 2 :=
      ∑ i ∈ univ \ Fx, ∑ j ∈ univ \ Fy, bitEquiv.symm (z (idxSum i j)) * fixedX i * fixedY j
    trilinearSum a
      (fun i => ρ.fill ((splitBitStringEquiv ρ).symm ((x, y), r)) (idxX i))
      (fun j => ρ.fill ((splitBitStringEquiv ρ).symm ((x, y), r)) (idxY j)) z =
    (∑ i : Fx, ∑ j : Fy, toeplitzSub ρ z i j * x i * y j) +
      (∑ i : Fx, uLin i * x i) + (∑ j : Fy, vLin j * y j) + cConst := by
  intro Fx Fy fixedX fixedY uLin vLin cConst
  set w := (splitBitStringEquiv ρ).symm ((x, y), r)
  have heW := (splitBitStringEquiv ρ).apply_symm_apply ((x, y), r)
  have hcoord {idx : Fin a → Fin (2 * a)} {F : Finset (Fin a)} {vec : F → ZMod 2}
      (hmem : ∀ k, k ∈ F ↔ ρ (idx k) = none)
      (hfree : ∀ k : F, bitEquiv.symm (w (idx k.val)) = vec k) (k : Fin a) :
      bitEquiv.symm (ρ.fill w (idx k)) =
        if hk : k ∈ F then vec ⟨k, hk⟩ else bitEquiv.symm ((ρ (idx k)).getD false) := by
    by_cases hk : k ∈ F
    · rw [dite_eq_left hk, PartialAssignment.fill_of_eq_none ((hmem k).1 hk)]
      exact hfree ⟨k, hk⟩
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 fun h => hk ((hmem k).2 h)
      rw [dite_eq_right hk, PartialAssignment.fill_of_eq_some hv, hv, Option.getD_some]
  have hx_val := hcoord (idx := idxX) (F := Fx) (vec := x)
    (fun k => by simp [Fx, freeX, idxX]) (fun k => congrFun (congrArg (Prod.fst ∘ Prod.fst) heW) k)
  have hy_val := hcoord (idx := idxY) (F := Fy) (vec := y)
    (fun k => by simp [Fy, freeY, idxY]) (fun k => congrFun (congrArg (Prod.snd ∘ Prod.fst) heW) k)
  let term (i j : Fin a) : ZMod 2 :=
    bitEquiv.symm (z (idxSum i j)) * (if hi : i ∈ Fx then x ⟨i, hi⟩ else fixedX i) *
      (if hj : j ∈ Fy then y ⟨j, hj⟩ else fixedY j)
  have hterm (i j : Fin a) :
      (if z ⟨i.val + j.val, by omega⟩ && ρ.fill w (idxX i) && ρ.fill w (idxY j) then
        (1 : ZMod 2) else 0) = term i j := by
    dsimp only [term]
    rw [← hx_val i, ← hy_val j]
    dsimp only [idxSum]
    cases z ⟨i.val + j.val, by omega⟩ <;> cases ρ.fill w (idxX i) <;>
      cases ρ.fill w (idxY j) <;> decide
  have hsplit (S : Finset (Fin a)) (F : Fin a → ZMod 2) :
      (∑ i : Fin a, F i) = (∑ i ∈ S, F i) + ∑ i ∈ univ \ S, F i := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ S)]
  unfold trilinearSum
  simp_rw [hterm]
  rw [hsplit Fx]
  simp_rw [hsplit Fy]
  rw [sum_add_distrib, sum_add_distrib,
    show ∑ i ∈ Fx, ∑ j ∈ Fy, term i j = ∑ i : Fx, ∑ j : Fy, toeplitzSub ρ z i j * x i * y j from
      (sum_coe_sort Fx _).symm.trans <| sum_congr rfl fun i _ =>
        (sum_coe_sort Fy _).symm.trans <| sum_congr rfl fun j _ => by
          simp only [term, dite_eq_left i.property, dite_eq_left j.property, toeplitzSub,
            Subtype.coe_eta],
    show ∑ i ∈ Fx, ∑ j ∈ univ \ Fy, term i j = ∑ i : Fx, uLin i * x i from
      (sum_coe_sort Fx _).symm.trans <| sum_congr rfl fun i _ =>
        (sum_congr rfl fun j hj => by
          simp only [term, dite_eq_left i.property, dite_eq_right (mem_sdiff.1 hj).2,
            Subtype.coe_eta]
          ring).trans (Finset.sum_mul ..).symm,
    show ∑ i ∈ univ \ Fx, ∑ j ∈ Fy, term i j = ∑ j : Fy, vLin j * y j from
      (Finset.sum_comm.trans (sum_coe_sort Fy _).symm).trans <| sum_congr rfl fun j _ =>
        (sum_congr rfl fun i hi => by
          simp only [term, dite_eq_right (mem_sdiff.1 hi).2, dite_eq_left j.property,
            Subtype.coe_eta]).trans
          (Finset.sum_mul ..).symm,
    show ∑ i ∈ univ \ Fx, ∑ j ∈ univ \ Fy, term i j = cConst from
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
        simp only [term, dite_eq_right (mem_sdiff.1 hi).2, dite_eq_right (mem_sdiff.1 hj).2]]
  ring

/-- Averaging `signVal (bitEquiv (T_a(ρ.fill w, z)))` over `w : BitString (2 * a)` is bounded by
`kerCard (toeplitzSub ρ z) / 2 ^ #(freeX ρ)`. -/
private theorem abs_expect_trilinear_le {a : ℕ} (ρ : PartialAssignment (Fin (2 * a)))
    (z : BitString (2 * a)) :
    |∑ w : BitString (2 * a),
        signVal (bitEquiv (trilinearSum a
          (fun i => ρ.fill w (idxX i))
          (fun j => ρ.fill w (idxY j)) z))| / (2 : ℝ) ^ (2 * a) ≤
      (kerCard (toeplitzSub ρ z) : ℝ) / (2 : ℝ) ^ #(freeX ρ) := by
  let Fx := freeX ρ
  let Fy := freeY ρ
  let uLin (i : Fx) : ZMod 2 :=
    ∑ j ∈ univ \ Fy, bitEquiv.symm (z (idxSum i.val j)) * bitEquiv.symm ((ρ (idxY j)).getD false)
  let vLin (j : Fy) : ZMod 2 :=
    ∑ i ∈ univ \ Fx, bitEquiv.symm (z (idxSum i j.val)) * bitEquiv.symm ((ρ (idxX i)).getD false)
  let cConst : ZMod 2 := ∑ i ∈ univ \ Fx, ∑ j ∈ univ \ Fy,
    bitEquiv.symm (z (idxSum i j)) * bitEquiv.symm ((ρ (idxX i)).getD false) *
      bitEquiv.symm ((ρ (idxY j)).getD false)
  have hsum_eq :
      (∑ w : BitString (2 * a), signVal (bitEquiv (trilinearSum a
        (fun i => ρ.fill w (idxX i)) (fun j => ρ.fill w (idxY j)) z))) =
      (2 : ℝ) ^ #ρ.support * ∑ x : Fx → ZMod 2, ∑ y : Fy → ZMod 2,
        signVal (bitEquiv ((∑ i : Fx, ∑ j : Fy, toeplitzSub ρ z i j * x i * y j) +
          (∑ i : Fx, uLin i * x i) + (∑ j : Fy, vLin j * y j) + cConst)) := by
    rw [← Fintype.sum_equiv (splitBitStringEquiv ρ).symm _ _ (fun _ => rfl),
      Fintype.sum_prod_type_right]
    simp_rw [Fintype.sum_prod_type, trilinearSum_splitBitString]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [hsum_eq, abs_mul, abs_of_nonneg (by positivity)]
  have hbil := abs_sum_bilinear_le (toeplitzSub ρ z) uLin vLin cConst
  rw [Fintype.card_coe] at hbil
  have hpow_tot : (2 : ℝ) ^ (2 * a) = (2 : ℝ) ^ #ρ.support * (2 : ℝ) ^ #Fy * (2 : ℝ) ^ #Fx := by
    have hcomp : #ρ.support + #ρ.free = 2 * a := by
      rw [← PartialAssignment.compl_support, card_add_card_compl, Fintype.card_fin]
    rw [card_free_eq_add_freeX_freeY] at hcomp
    rw [← pow_add, ← pow_add, show #ρ.support + #Fy + #Fx = 2 * a by dsimp only [Fx, Fy]; omega]
  rw [div_le_div_iff₀ (by positivity) (by positivity), hpow_tot]
  have := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbil (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ #ρ.support))
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ #Fx)
  linarith

/-- Cauchy–Schwarz second-moment bound on summed trilinear correlations over any set `Sbad`. -/
private theorem sq_sum_abs_trilinearCorr_le {a : ℕ} (ρ : PartialAssignment (Fin (2 * a)))
    (f : BitString (2 * a) → ℝ) (hf : ∀ w, |f w| ≤ 1) (Sbad : Finset (BitString (2 * a))) :
    (∑ z ∈ Sbad, |trilinearCorr ρ z f|) ^ 2 ≤
      ∑ z₁ ∈ Sbad, ∑ z₂ ∈ Sbad,
        (kerCard (toeplitzSub ρ (fun k => z₁ k ^^ z₂ k)) : ℝ) / (2 : ℝ) ^ #(freeX ρ) := by
  let sgn (z : BitString (2 * a)) : ℝ := if 0 ≤ trilinearCorr ρ z f then 1 else -1
  have hsgn_mul (z : BitString (2 * a)) : sgn z * trilinearCorr ρ z f = |trilinearCorr ρ z f| := by
    dsimp only [sgn]
    split_ifs with h
    · exact (one_mul _).trans (abs_of_nonneg h).symm
    · exact (neg_one_mul _).trans (abs_of_neg (lt_of_not_ge h)).symm
  have hsgn_abs (z : BitString (2 * a)) : |sgn z| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hxor (x y : BitString a) (z₁ z₂ : BitString (2 * a)) :
      trilinearSum a x y z₁ + trilinearSum a x y z₂ =
        trilinearSum a x y (fun k => z₁ k ^^ z₂ k) := by
    unfold trilinearSum
    simp_rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      (by decide : ∀ b₁ b₂ c d : Bool, (if b₁ && c && d then (1 : ZMod 2) else 0) +
        (if b₂ && c && d then 1 else 0) = if (b₁ ^^ b₂) && c && d then 1 else 0) _ _ _ _
  let G (w : BitString (2 * a)) : ℝ := ∑ z ∈ Sbad, sgn z * signVal (bitEquiv (trilinearSum a
    (fun i => ρ.fill w (idxX i)) (fun j => ρ.fill w (idxY j)) z))
  have hswap : (∑ z ∈ Sbad, |trilinearCorr ρ z f|) =
      (∑ w : BitString (2 * a), f w * G w) / (2 : ℝ) ^ (2 * a) := by
    rw [sum_congr rfl fun z _ => (hsgn_mul z).symm]
    sum_ring [trilinearCorr, G, idxX, idxY]
  have hf2 : (∑ w : BitString (2 * a), f w ^ 2) ≤ (2 : ℝ) ^ (2 * a) :=
    (sum_le_sum (g := fun _ => (1 : ℝ)) fun w _ => by
      nlinarith [abs_le.1 (hf w)]).trans_eq (by simp)
  have hG2 : (∑ w : BitString (2 * a), G w ^ 2) / (2 : ℝ) ^ (2 * a) ≤
      ∑ z₁ ∈ Sbad, ∑ z₂ ∈ Sbad,
        (kerCard (toeplitzSub ρ (fun k => z₁ k ^^ z₂ k)) : ℝ) / (2 : ℝ) ^ #(freeX ρ) := by
    rw [show ∑ w : BitString (2 * a), G w ^ 2 =
        ∑ z₁ ∈ Sbad, ∑ z₂ ∈ Sbad, (sgn z₁ * sgn z₂) * ∑ w : BitString (2 * a),
          signVal (bitEquiv (trilinearSum a (fun i => ρ.fill w (idxX i))
            (fun j => ρ.fill w (idxY j)) (fun k => z₁ k ^^ z₂ k))) by
      sum_ring [G, ← hxor, signVal_bitEquiv_add], Finset.sum_div]
    refine sum_le_sum fun z₁ _ => (Finset.sum_div ..).trans_le <|
      sum_le_sum fun z₂ _ => (le_abs_self _).trans ?_
    rw [abs_div, abs_mul, abs_mul, hsgn_abs, hsgn_abs, one_mul, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * a))]
    exact abs_expect_trilinear_le ρ _
  rw [hswap, div_pow]
  refine (div_le_div_of_nonneg_right
    (Finset.sum_mul_sq_le_sq_mul_sq univ f G) (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf2 (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)).trans ?_
  rwa [sq, mul_div_mul_left _ _ (by positivity)]

/-- Cauchy–Schwarz + Jensen `t`-th power correlation tail for a single `1`-bounded function `f`
against `T_a(·, z)` under a fixed restriction `ρ`. -/
private theorem card_bad_z_le_kerCard_moment {a t : ℕ}
    (ρ : PartialAssignment (Fin (2 * a))) (f : BitString (2 * a) → ℝ)
    (hf : ∀ w, |f w| ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    (#(univ.filter fun z : BitString (2 * a) => γ ≤ |trilinearCorr ρ z f|) : ℝ) /
        (2 : ℝ) ^ (2 * a) ≤
      (1 / γ ^ (2 * t)) *
        ((∑ z : BitString (2 * a),
            ((kerCard (toeplitzSub ρ z) : ℝ) / (2 : ℝ) ^ #(freeX ρ)) ^ t) /
          (2 : ℝ) ^ (2 * a)) := by
  let Sbad : Finset (BitString (2 * a)) := univ.filter fun z => γ ≤ |trilinearCorr ρ z f|
  rcases Sbad.eq_empty_or_nonempty with hemp | hSne
  · simp only [show #(univ.filter fun z : BitString (2 * a) => γ ≤ |trilinearCorr ρ z f|) = 0 from
      card_eq_zero.2 hemp, Nat.cast_zero, zero_div]
    positivity
  · have hSpos : (0 : ℝ) < #Sbad := Nat.cast_pos.2 hSne.card_pos
    let hval (p : BitString (2 * a) × BitString (2 * a)) : ℝ :=
      (kerCard (toeplitzSub ρ (fun k => p.1 k ^^ p.2 k)) : ℝ) / (2 : ℝ) ^ #(freeX ρ)
    have havg : γ ^ 2 ≤ (∑ p ∈ Sbad ×ˢ Sbad, hval p) / ((#Sbad : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity), ← mul_pow, Finset.sum_product]
      have h1 : γ * (#Sbad : ℝ) ≤ ∑ z ∈ Sbad, |trilinearCorr ρ z f| := by
        simpa only [sum_const, nsmul_eq_mul, mul_comm] using
          sum_le_sum fun z (hz : z ∈ Sbad) => (mem_filter.1 hz).2
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans (sq_sum_abs_trilinearCorr_le ρ f hf Sbad)
    have hjensen : ((∑ p ∈ Sbad ×ˢ Sbad, hval p) / ((#Sbad : ℝ) ^ 2)) ^ t ≤
        (∑ p ∈ Sbad ×ˢ Sbad, (hval p) ^ t) / ((#Sbad : ℝ) ^ 2) := by
      have hcard_prod : ((#(Sbad ×ˢ Sbad) : ℕ) : ℝ) = (#Sbad : ℝ) ^ 2 := by
        rw [card_product, Nat.cast_mul, sq]
      rcases eq_or_ne t 0 with rfl | ht0
      · simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one, hcard_prod,
          div_self (by positivity : ((#Sbad : ℝ) ^ 2) ≠ 0), le_refl]
      · have hconv := ConvexOn.map_sum_le
          (convexOn_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.2 ht0 : (1 : ℝ) ≤ t))
          (t := Sbad ×ˢ Sbad) (w := fun _ => (1 : ℝ) / ((#Sbad : ℝ) ^ 2)) (p := hval)
          (fun _ _ => by positivity)
          (by rw [sum_const, nsmul_eq_mul, hcard_prod, mul_one_div_cancel (by positivity)])
          (fun _ _ => Set.mem_Ici.2 (by dsimp only [hval]; positivity))
        simpa only [Real.rpow_natCast, smul_eq_mul, one_div, ← div_eq_inv_mul,
          ← Finset.sum_div] using hconv
    have hsum_z2 (z₁ : BitString (2 * a)) : (∑ z₂ ∈ Sbad, (hval (z₁, z₂)) ^ t) ≤
        ∑ z : BitString (2 * a), ((kerCard (toeplitzSub ρ z) : ℝ) / (2 : ℝ) ^ #(freeX ρ)) ^ t := by
      have hinj : Function.Injective (fun z₂ : BitString (2 * a) => fun k => z₁ k ^^ z₂ k) :=
        fun u v h => funext fun k => by
          have hk : (z₁ k ^^ u k) = (z₁ k ^^ v k) := congrFun h k
          cases h1 : z₁ k <;> cases h2 : u k <;> cases h3 : v k <;> simp_all
      exact (Finset.sum_image
        (f := fun z => ((kerCard (toeplitzSub ρ z) : ℝ) / (2 : ℝ) ^ #(freeX ρ)) ^ t)
        fun _ _ _ _ h => hinj h).symm.trans_le
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
    have hpow_le : γ ^ (2 * t) * ((#Sbad : ℝ) ^ 2) ≤ (#Sbad : ℝ) *
        ∑ z : BitString (2 * a), ((kerCard (toeplitzSub ρ z) : ℝ) / (2 : ℝ) ^ #(freeX ρ)) ^ t := by
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (#Sbad : ℝ) ^ 2)).1
        ((pow_mul γ 2 t).symm ▸ (pow_le_pow_left₀ (by positivity) havg t).trans hjensen)
      rw [Finset.sum_product] at h2
      exact h2.trans ((sum_le_sum fun z₁ _ => hsum_z2 z₁).trans_eq
        (by rw [sum_const, nsmul_eq_mul]))
    rw [one_div, inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmain : γ ^ (2 * t) * (#Sbad : ℝ) ≤
        ∑ z : BitString (2 * a), ((kerCard (toeplitzSub ρ z) : ℝ) / (2 : ℝ) ^ #(freeX ρ)) ^ t := by
      nlinarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * a) := by positivity
    nlinarith

/-! ### Echelon-form pivot extraction and Toeplitz kernel moment -/

/-- Every `k`-dimensional subspace `U` of `Jx → ZMod 2` contains `k` vectors with distinct
maximum nonzero coordinates in `Jx`. -/
private theorem exists_distinct_max_basis {a : ℕ} {Jx : Finset (Fin a)} :
    ∀ (k : ℕ) (U : Submodule (ZMod 2) (Jx → ZMod 2)),
      Module.finrank (ZMod 2) U = k →
      ∃ (w : Fin k → (Jx → ZMod 2)) (piv : Fin k → Jx),
        (∀ u, w u ∈ U) ∧
        Function.Injective piv ∧
        (∀ u, w u (piv u) = 1) ∧
        (∀ u (i : Jx), (piv u).val.val < i.val.val → w u i = 0) := by
  classical
  intro k
  induction k with
  | zero => exact fun _ _ => ⟨Fin.elim0, Fin.elim0, fun u => u.elim0, fun u => u.elim0,
      fun u => u.elim0, fun u => u.elim0⟩
  | succ k ih =>
    intro U hdim
    let active : Finset Jx := univ.filter fun i : Jx => ∃ v ∈ U, v i ≠ 0
    have hact_ne : active.Nonempty := by
      have hUne : ∃ v ∈ U, v ≠ 0 := by
        by_contra hall
        push Not at hall
        rw [show U = ⊥ from eq_bot_iff.2 fun v hv => (Submodule.mem_bot (ZMod 2)).2 (hall v hv),
          finrank_bot] at hdim
        omega
      obtain ⟨v, hvU, hv0⟩ := hUne
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
      exact ⟨i, mem_filter.2 ⟨mem_univ _, v, hvU, hi⟩⟩
    obtain ⟨iMax, hiMax_mem, hiMax_ge⟩ :=
      Finset.exists_max_image active (fun i : Jx => i.val.val) hact_ne
    obtain ⟨vMax, hvMaxU, hvMax_ne⟩ := (mem_filter.1 hiMax_mem).2
    have hvMax_one : vMax iMax = 1 := (ZMod.eq_zero_or_one (vMax iMax)).resolve_left hvMax_ne
    have habove : ∀ v ∈ U, ∀ i : Jx, iMax.val.val < i.val.val → v i = 0 := fun v hvU i hlt =>
      by_contra fun hne => absurd (hiMax_ge i (mem_filter.2 ⟨mem_univ _, v, hvU, hne⟩)) (by omega)
    let ev : U →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => v.val iMax, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hsurj : LinearMap.range ev = ⊤ := eq_top_iff.2 fun c _ =>
      ⟨c • ⟨vMax, hvMaxU⟩, by change (c • vMax) iMax = c; simp [hvMax_one]⟩
    have hU'_dim : Module.finrank (ZMod 2) ((LinearMap.ker ev).map U.subtype) = k := by
      rw [← (Submodule.equivMapOfInjective U.subtype U.injective_subtype
        (LinearMap.ker ev)).finrank_eq]
      have hrt := LinearMap.finrank_range_add_finrank_ker ev
      rw [hsurj, finrank_top, Module.finrank_self, hdim] at hrt
      omega
    obtain ⟨w', piv', hw'U', hpiv'_inj, hw'_one, hw'_zero⟩ := ih _ hU'_dim
    have hw'_in_U (u : Fin k) : w' u ∈ U :=
      let ⟨⟨_, hvU⟩, _, h⟩ := Submodule.mem_map.1 (hw'U' u); h ▸ hvU
    have hpiv'_lt (u : Fin k) : (piv' u).val.val < iMax.val.val := by
      obtain ⟨⟨v, _⟩, hker, hveq⟩ := Submodule.mem_map.1 (hw'U' u)
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.1 hge) with heq | hgt
      · exact absurd (hker.symm.trans (show v iMax = 1 by
          change v = w' u at hveq
          rw [← show piv' u = iMax from Subtype.ext (Fin.ext heq.symm), hveq,
            hw'_one u])) (by decide)
      · exact absurd ((habove (w' u) (hw'_in_U u) (piv' u) hgt).symm.trans (hw'_one u)) (by decide)
    refine ⟨Fin.cons vMax w', Fin.cons iMax piv', Fin.cases hvMaxU hw'_in_U, fun u₁ u₂ => ?_,
      Fin.cases hvMax_one hw'_one, Fin.cases (habove vMax hvMaxU) hw'_zero⟩
    refine Fin.cases (Fin.cases (fun _ => rfl) fun u₂' h => by
        rw [Fin.cons_zero, Fin.cons_succ] at h
        exact absurd (h ▸ hpiv'_lt u₂') (lt_irrefl _))
      (fun u₁' => Fin.cases (fun h => by
        rw [Fin.cons_zero, Fin.cons_succ] at h
        exact absurd (h.symm ▸ hpiv'_lt u₁') (lt_irrefl _))
        fun u₂' h => congrArg Fin.succ (hpiv'_inj h)) u₁ u₂

/-- Inclusion–exclusion lower bound on `|I + Jy|` from the difference-multiplicity bound `D`. -/
private theorem card_sumset_ge {a D : ℕ} {I Jy : Finset (Fin a)}
    (hD : ∀ Δ : ℕ, 1 ≤ Δ → Δ < a → diffMult Jy Δ ≤ D) :
    #I * #Jy ≤ #(I.biUnion fun i => Jy.image fun j => idxSum i j) +
      (#I * (#I - 1) / 2) * D := by
  let T (x : Fin a) : Finset (Fin (2 * a)) := Jy.image fun j => idxSum x j
  have hT_card (x : Fin a) : #(T x) = #Jy :=
    card_image_of_injective Jy fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)
  have hinter_pair (i₁ i₂ : Fin a) (hne : i₁ ≠ i₂) : #(T i₁ ∩ T i₂) ≤ D := by
    wlog hlt : i₁.val < i₂.val generalizing i₁ i₂
    · rw [inter_comm]
      exact this i₂ i₁ hne.symm (lt_of_le_of_ne (not_lt.1 hlt) (fun h => hne (Fin.ext h.symm)))
    let Δ : ℕ := i₂.val - i₁.val
    have hsub : T i₁ ∩ T i₂ ⊆ (Jy.filter fun j : Fin a =>
        ∃ h : j.val + Δ < a, ⟨j.val + Δ, h⟩ ∈ Jy).image (fun j : Fin a => idxSum i₂ j) := by
      intro s hs
      obtain ⟨hs1, hs2⟩ := mem_inter.1 hs
      obtain ⟨j₁, hj₁, rfl⟩ := mem_image.1 hs1
      obtain ⟨j₂, hj₂, heq⟩ := mem_image.1 hs2
      have hsum : i₂.val + j₂.val = i₁.val + j₁.val := Fin.mk.inj heq
      exact mem_image.2 ⟨j₂, mem_filter.2 ⟨hj₂, by omega,
        (show (⟨j₂.val + Δ, by omega⟩ : Fin a) = j₁ from Fin.ext (by dsimp [Δ]; omega)).symm ▸ hj₁⟩,
        Fin.ext hsum⟩
    exact (card_le_card hsub).trans (card_image_le.trans (hD Δ (by omega) (by omega)))
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I' hi ih =>
    let S (X : Finset (Fin a)) : Finset (Fin (2 * a)) := X.biUnion T
    have hinter_le : #(T i ∩ S I') ≤ #I' * D :=
      ((card_le_card fun s hs => by
        obtain ⟨hsT, hsS⟩ := mem_inter.1 hs
        obtain ⟨i', hi', hsTi'⟩ := mem_biUnion.1 hsS
        exact mem_biUnion.2 ⟨i', hi', mem_inter.2 ⟨hsT, hsTi'⟩⟩).trans card_biUnion_le).trans
        ((sum_le_sum fun i' hi' => hinter_pair i i' (fun h => hi (h ▸ hi'))).trans_eq
          (by rw [sum_const, smul_eq_mul]))
    have hunion_card := card_union_add_card_inter (T i) (S I')
    have htri : (#I' + 1) * #I' / 2 = #I' * (#I' - 1) / 2 + #I' := by
      simpa [Nat.choose_two_right, add_comm] using Nat.choose_succ_succ #I' 1
    change #(insert i I') * #Jy ≤
      #(S (insert i I')) + (#(insert i I') * (#(insert i I') - 1) / 2) * D
    rw [card_insert_of_notMem hi, Nat.add_sub_cancel, htri, Nat.add_mul, Nat.add_mul, one_mul,
      show S (insert i I') = T i ∪ S I' by simp [S, biUnion_insert]]
    have hTi := hT_card i
    have hih : #I' * #Jy ≤ #(S I') + #I' * (#I' - 1) / 2 * D := ih
    omega

/-- Back-substitution injectivity: if `k` vectors `w u` have distinct maximum pivots `piv u ∈ Jx`,
the solutions `z : BitString (2 * a)` to `M_z^T (w u) = 0` number at most `2 ^ (2 * a - |I + Jy|)`.
-/
private theorem card_z_vanish_le {a k : ℕ} {ρ : PartialAssignment (Fin (2 * a))}
    (w : Fin k → (freeX ρ → ZMod 2)) (piv : Fin k → freeX ρ)
    (hpiv_one : ∀ u, w u (piv u) = 1)
    (hpiv_zero : ∀ u (i : freeX ρ), (piv u).val.val < i.val.val → w u i = 0) :
    #(univ.filter fun z : BitString (2 * a) =>
        ∀ (u : Fin k) (j : freeY ρ), ∑ i : freeX ρ, toeplitzSub ρ z i j * w u i = 0) ≤
      2 ^ (2 * a - #((univ.image fun u : Fin k => (piv u).val).biUnion fun i =>
        (freeY ρ).image fun j => idxSum i j)) := by
  let Ssum : Finset (Fin (2 * a)) :=
    (univ.image fun u : Fin k => (piv u).val).biUnion fun i => (freeY ρ).image fun j => idxSum i j
  let Sol : Finset (BitString (2 * a)) :=
    univ.filter fun z : BitString (2 * a) =>
      ∀ (u : Fin k) (j : freeY ρ), ∑ i : freeX ρ, toeplitzSub ρ z i j * w u i = 0
  let proj (z : BitString (2 * a)) : {s : Fin (2 * a) // s ∉ Ssum} → Bool := fun s => z s.val
  have hinj : Set.InjOn proj Sol := fun z₁ hz₁ z₂ hz₂ hproj => by
    have hall : ∀ (s : ℕ) (hs : s < 2 * a), z₁ ⟨s, hs⟩ = z₂ ⟨s, hs⟩ := fun s => by
      induction s using Nat.strongRecOn with
      | ind s ih =>
        intro hs
        by_cases hmem : (⟨s, hs⟩ : Fin (2 * a)) ∈ Ssum
        · obtain ⟨i₀, hi₀, hsj⟩ := mem_biUnion.1 hmem
          obtain ⟨u, -, rfl⟩ := mem_image.1 hi₀
          obtain ⟨j₀, hj₀, hsum_eq⟩ := mem_image.1 hsj
          have hs_eq : (piv u).val.val + j₀.val = s := Fin.mk.inj hsum_eq
          have hrest :
              ∑ i ∈ univ.erase (piv u), toeplitzSub ρ z₁ i ⟨j₀, hj₀⟩ * w u i =
              ∑ i ∈ univ.erase (piv u), toeplitzSub ρ z₂ i ⟨j₀, hj₀⟩ * w u i :=
            sum_congr rfl fun i hi => by
              by_cases hgt : (piv u).val.val < i.val.val
              · rw [hpiv_zero u i hgt, mul_zero, mul_zero]
              · have hne : i.val.val ≠ (piv u).val.val :=
                  fun h => (mem_erase.1 hi).1 (Subtype.ext (Fin.ext h))
                have hzeq := ih (i.val.val + j₀.val) (by omega) (by omega)
                simp only [toeplitzSub, idxSum, hzeq]
          have heq1 := (mem_filter.1 hz₁).2 u ⟨j₀, hj₀⟩
          have heq2 := (mem_filter.1 hz₂).2 u ⟨j₀, hj₀⟩
          rw [← add_sum_erase _ _ (mem_univ (piv u)), hpiv_one u, mul_one] at heq1 heq2
          have htop : toeplitzSub ρ z₁ (piv u) ⟨j₀, hj₀⟩ = toeplitzSub ρ z₂ (piv u) ⟨j₀, hj₀⟩ :=
            add_right_cancel (heq1.trans (heq2.symm.trans (by rw [hrest])))
          simp only [toeplitzSub, show idxSum (piv u).val j₀ = ⟨s, hs⟩ from Fin.ext hs_eq] at htop
          exact bitEquiv.symm.injective htop
        · exact congrFun hproj ⟨⟨s, hs⟩, hmem⟩
    exact funext fun ⟨s, hs⟩ => hall s hs
  exact ((card_image_of_injOn hinj).symm.trans_le (card_le_univ _)).trans_eq (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_coe])

/-- Counting `t`-tuples of vectors in `α → ZMod 2` whose `ZMod 2`-span has `finrank = k`,
proved by direct induction on `t`. -/
private theorem card_tuples_finrank_eq_le {α : Type} [Fintype α] [DecidableEq α] :
    ∀ (t k : ℕ),
      #(univ.filter fun x : Fin t → (α → ZMod 2) =>
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x)) = k) ≤
        t.choose k * 2 ^ (k * Fintype.card α + k * (t - k)) := by
  classical
  let rk {n : ℕ} (x : Fin n → (α → ZMod 2)) : ℕ :=
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x))
  have hrk_cons {t : ℕ} (v : α → ZMod 2) (x : Fin t → (α → ZMod 2)) :
      rk (Fin.cons v x) = if v ∈ Submodule.span (ZMod 2) (Set.range x) then rk x else rk x + 1 := by
    dsimp only [rk]
    rw [Fin.range_cons, Submodule.span_insert]
    split_ifs with hv
    · rw [sup_eq_right.2 (Submodule.span_le.2 (Set.singleton_subset_iff.2 hv))]
    · have hdisj : Submodule.span (ZMod 2) ({v} : Set (α → ZMod 2)) ⊓
          Submodule.span (ZMod 2) (Set.range x) = ⊥ := eq_bot_iff.2 fun w ⟨hwL, hwU⟩ => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hwL
        rcases ZMod.eq_zero_or_one c with rfl | rfl <;> simp_all
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span (ZMod 2) ({v} : Set (α → ZMod 2))) (Submodule.span (ZMod 2) (Set.range x))
      rw [hdisj, finrank_bot, add_zero,
        finrank_span_singleton (K := ZMod 2) (v := v)
          fun h => hv (h ▸ Submodule.zero_mem _)] at hsum
      omega
  intro t
  induction t with
  | zero =>
    intro k
    cases k <;> simp [show ∀ x : Fin 0 → (α → ZMod 2),
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x)) = 0 from
      fun x => by rw [Set.range_eq_empty x, Submodule.span_empty, finrank_bot]]
  | succ t ih =>
    intro k
    let eCons := (Fin.consEquiv (fun _ : Fin (t + 1) => α → ZMod 2))
    let P : Finset ((α → ZMod 2) × (Fin t → (α → ZMod 2))) :=
      univ.filter fun p => rk (Fin.cons p.1 p.2) = k
    rw [show #(univ.filter fun x : Fin (t + 1) → (α → ZMod 2) => rk x = k) = #P from
      Finset.card_equiv eCons.symm fun x => by
        simp only [mem_filter, mem_univ, true_and, P]
        change rk x = k ↔ rk (eCons (eCons.symm x)) = k
        rw [eCons.apply_symm_apply]]
    let P1 := P.filter fun p => p.1 ∈ Submodule.span (ZMod 2) (Set.range p.2)
    let P2 := P.filter fun p => p.1 ∉ Submodule.span (ZMod 2) (Set.range p.2)
    have hP_split : #P = #P1 + #P2 := (card_filter_add_card_filter_not (s := P)
      (fun p => p.1 ∈ Submodule.span (ZMod 2) (Set.range p.2))).symm
    have hfib_le (Q : Finset ((α → ZMod 2) × (Fin t → (α → ZMod 2)))) (x : Fin t → (α → ZMod 2))
        (T : Finset (α → ZMod 2)) (hQT : ∀ p ∈ Q, p.2 = x → p.1 ∈ T) :
        #(Q.filter fun p => p.2 = x) ≤ #T :=
      card_le_card_of_injOn Prod.fst
        (fun p hp => mem_coe.2 (hQT p (mem_filter.1 hp).1 (mem_filter.1 hp).2))
        fun _ hp₁ _ hp₂ hfst => Prod.ext hfst
          ((mem_filter.1 hp₁).2.trans (mem_filter.1 hp₂).2.symm)
    have hP1 : #P1 ≤ t.choose k * 2 ^ (k * Fintype.card α + k * (t + 1 - k)) := by
      rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ.filter fun x => rk x = k)
        (fun p hp => mem_filter.2 ⟨mem_univ _, by
          have h := (mem_filter.1 (mem_filter.1 hp).1).2
          rwa [hrk_cons, ite_eq_left (mem_filter.1 hp).2] at h⟩)]
      have hsum1 : (∑ x ∈ univ.filter fun x => rk x = k, #(P1.filter fun p => p.2 = x)) ≤
          (t.choose k * 2 ^ (k * Fintype.card α + k * (t - k))) * 2 ^ k :=
        ((sum_le_sum (g := fun _ => 2 ^ k) fun x hx =>
          (hfib_le P1 x (univ.filter fun v => v ∈ Submodule.span (ZMod 2) (Set.range x))
            fun p hp hpx => mem_filter.2 ⟨mem_univ _, hpx ▸ (mem_filter.1 hp).2⟩).trans_eq (by
              rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
              exact congrArg (2 ^ ·) (mem_filter.1 hx).2)).trans_eq
          (by rw [sum_const, smul_eq_mul])).trans (Nat.mul_le_mul_right _ (ih k))
      rcases le_or_gt k t with hkt | hkt
      · exact hsum1.trans_eq (by
          rw [mul_assoc, ← pow_add, show t + 1 - k = (t - k) + 1 by omega]
          congr 2
          ring)
      · simpa only [Nat.choose_eq_zero_of_lt hkt, zero_mul] using hsum1
    cases k with
    | zero =>
      have hP2 : P2 = ∅ := eq_empty_iff_forall_notMem.2 fun p hp => by
        have h := (mem_filter.1 (mem_filter.1 hp).1).2
        rw [hrk_cons, ite_eq_right (mem_filter.1 hp).2] at h
        omega
      simpa [hP_split, hP2] using hP1
    | succ k' =>
      have hP2 : #P2 ≤ t.choose k' * 2 ^ ((k' + 1) * Fintype.card α + (k' + 1) * (t - k')) := by
        rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ.filter fun x => rk x = k')
          (fun p hp => mem_filter.2 ⟨mem_univ _, by
            have h := (mem_filter.1 (mem_filter.1 hp).1).2
            rw [hrk_cons, ite_eq_right (mem_filter.1 hp).2] at h
            omega⟩)]
        have hsum2 : (∑ x ∈ univ.filter fun x => rk x = k', #(P2.filter fun p => p.2 = x)) ≤
            t.choose k' * 2 ^ (k' * Fintype.card α + k' * (t - k') + Fintype.card α) := by
          rw [pow_add, ← mul_assoc]
          exact ((sum_le_sum fun x _ => (hfib_le P2 x univ fun _ _ _ => mem_univ _).trans_eq
            (by rw [card_univ, Fintype.card_fun, ZMod.card])).trans_eq
            (by rw [sum_const, smul_eq_mul])).trans (Nat.mul_le_mul_right _ (ih k'))
        exact hsum2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
          (by linarith [Nat.mul_le_mul_right (t - k') (Nat.le_succ k')])))
      rw [hP_split, Nat.choose_succ_succ, Nat.add_mul, Nat.add_sub_add_right]
      exact (Nat.add_le_add (by simpa only [Nat.add_sub_add_right] using hP1) hP2).trans_eq
        (add_comm _ _)

private theorem sumset_card_ge_half_mul {a t D k : ℕ} {I Jy : Finset (Fin a)}
    (hI : #I = k) (hkt : k ≤ t) (htD : t * D ≤ #Jy)
    (hD : ∀ Δ : ℕ, 1 ≤ Δ → Δ < a → diffMult Jy Δ ≤ D) :
    k * #Jy / 2 ≤ #(I.biUnion fun i => Jy.image fun j => idxSum i j) := by
  have hge := hI ▸ card_sumset_ge (I := I) (Jy := Jy) hD
  have hq : k * (k - 1) / 2 * D * 2 ≤ k * #Jy := by
    have h1 : k * (k - 1) / 2 * 2 ≤ k * k :=
      (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))
    have h2 : k * D ≤ #Jy := (Nat.mul_le_mul_right D hkt).trans htD
    nlinarith
  omega

/-- Vanishing count for a `t`-tuple of vectors in `freeX ρ → ZMod 2` whose span has dimension `k`:
combining echelon-form pivot extraction (`exists_distinct_max_basis`), sumset inclusion–exclusion
(`card_sumset_ge`), and back-substitution (`card_z_vanish_le`). -/
private theorem card_z_vanish_tuple_le {a t D k : ℕ} {ρ : PartialAssignment (Fin (2 * a))}
    (hkt : k ≤ t) (htD : t * D ≤ #(freeY ρ))
    (hD : ∀ Δ : ℕ, 1 ≤ Δ → Δ < a → diffMult (freeY ρ) Δ ≤ D)
    (x : Fin t → (freeX ρ → ZMod 2))
    (hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x)) = k) :
    #(univ.filter fun z : BitString (2 * a) =>
        ∀ (u : Fin t) (j : freeY ρ), ∑ i : freeX ρ, toeplitzSub ρ z i j * x u i = 0) ≤
      2 ^ (2 * a - k * #(freeY ρ) / 2) := by
  obtain ⟨w, piv, hw_mem, hpiv_inj, hw_one, hw_zero⟩ :=
    exists_distinct_max_basis k (Submodule.span (ZMod 2) (Set.range x)) hdim
  have hI_card : #(univ.image fun u : Fin k => (piv u).val) = k := by
    rw [card_image_of_injective _ (fun _ _ h => hpiv_inj (Subtype.ext h)), card_univ,
      Fintype.card_fin]
  have hsub_z : (univ.filter fun z : BitString (2 * a) =>
      ∀ (u : Fin t) (j : freeY ρ), ∑ i : freeX ρ, toeplitzSub ρ z i j * x u i = 0) ⊆
      (univ.filter fun z : BitString (2 * a) =>
        ∀ (u : Fin k) (j : freeY ρ), ∑ i : freeX ρ, toeplitzSub ρ z i j * w u i = 0) :=
    fun z hz => mem_filter.2 ⟨mem_univ _, fun u j => (dotProduct_comm _ _).trans <|
      Cslib.ForMathlib.dotProduct_eq_zero_of_mem_span_left
        (v := fun i => toeplitzSub ρ z i j)
        (Set.forall_mem_range.2 fun u' =>
          (dotProduct_comm _ _).trans ((mem_filter.1 hz).2 u' j)) (hw_mem u)⟩
  exact ((card_le_card hsub_z).trans (card_z_vanish_le w piv hw_one hw_zero)).trans
    (Nat.pow_le_pow_right (by norm_num)
      (Nat.sub_le_sub_left (sumset_card_ge_half_mul hI_card hkt htD hD) _))

/-- Toeplitz kernel moment bound: if `freeY ρ` has difference multiplicity at most `D`,
`r = min #(freeX ρ) #(freeY ρ) ≥ 16`, `1 ≤ t`, `4 * t ≤ r`, and `t * D ≤ #(freeY ρ)`, then
`𝔼_z[(kerCard(M_z) / 2 ^ #(freeX ρ)) ^ t] ≤ (t + 1) * 2 ^ (-(3 * t * r) / 8)`. -/
private theorem expect_kerCard_pow_le {a t D r : ℕ} {ρ : PartialAssignment (Fin (2 * a))}
    (hrx : r ≤ #(freeX ρ)) (hry : r ≤ #(freeY ρ)) (hr16 : 16 ≤ r) (ht1 : 1 ≤ t)
    (ht4 : 4 * t ≤ r) (htD : t * D ≤ #(freeY ρ))
    (hD : ∀ Δ : ℕ, 1 ≤ Δ → Δ < a → diffMult (freeY ρ) Δ ≤ D) :
    (∑ z : BitString (2 * a),
        ((kerCard (toeplitzSub ρ z) : ℝ) / (2 : ℝ) ^ #(freeX ρ)) ^ t) / (2 : ℝ) ^ (2 * a) ≤
      ((t : ℝ) + 1) * (2 : ℝ) ^ (-((3 * (t : ℝ) * (r : ℝ)) / 8)) := by
  classical
  let Fx := freeX ρ
  let Fy := freeY ρ
  have hdouble : (∑ z : BitString (2 * a), (kerCard (toeplitzSub ρ z)) ^ t) =
      ∑ x : Fin t → (Fx → ZMod 2), #(univ.filter fun z : BitString (2 * a) =>
        ∀ (u : Fin t) (j : Fy), ∑ i : Fx, toeplitzSub ρ z i j * x u i = 0) := by
    have hpow (z : BitString (2 * a)) : (kerCard (toeplitzSub ρ z)) ^ t =
        #(univ.filter fun x : Fin t → (Fx → ZMod 2) =>
          ∀ (u : Fin t) (j : Fy), ∑ i : Fx, toeplitzSub ρ z i j * x u i = 0) := by
      rw [show (univ.filter fun x : Fin t → (Fx → ZMod 2) =>
            ∀ (u : Fin t) (j : Fy), ∑ i : Fx, toeplitzSub ρ z i j * x u i = 0) =
          Fintype.piFinset (fun _ : Fin t => univ.filter fun v : Fx → ZMod 2 =>
            ∀ j : Fy, ∑ i : Fx, toeplitzSub ρ z i j * v i = 0) by ext; simp [Fintype.mem_piFinset],
        Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      rfl
    simp_rw [hpow, Finset.card_filter]
    exact Finset.sum_comm
  rw [show (∑ z : BitString (2 * a), ((kerCard (toeplitzSub ρ z) : ℝ) / (2 : ℝ) ^ #Fx) ^ t) /
        (2 : ℝ) ^ (2 * a) =
      ((∑ z : BitString (2 * a), (kerCard (toeplitzSub ρ z)) ^ t : ℕ) : ℝ) /
        (2 : ℝ) ^ (2 * a + t * #Fx) by
      simp_rw [div_pow, ← Finset.sum_div, div_div, mul_comm (((2 : ℝ) ^ #Fx) ^ t),
        ← pow_mul, mul_comm #Fx t, ← pow_add]
      push_cast
      rfl,
    hdouble, ← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin t → (Fx → ZMod 2) =>
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x))) (t := range (t + 1))
      (fun x _ => mem_range.2 (Nat.lt_succ_of_le
        ((finrank_span_le_card (R := ZMod 2) (Set.range x)).trans
          (by rw [Set.toFinset_range]; exact card_image_le.trans (by simp))))),
    Nat.cast_sum, Finset.sum_div]
  refine (sum_le_sum fun k hk => ?_).trans_eq (by
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])
  have hkt : k ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hinner :
      (∑ x ∈ univ.filter (fun x : Fin t → (Fx → ZMod 2) =>
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x)) = k),
        #(univ.filter fun z : BitString (2 * a) =>
          ∀ (u : Fin t) (j : Fy), ∑ i : Fx, toeplitzSub ρ z i j * x u i = 0)) ≤
      2 ^ (t + (k * #Fx + k * (t - k)) + (2 * a - k * #Fy / 2)) := by
    have hcnt := card_tuples_finrank_eq_le (α := Fx) t k
    rw [Fintype.card_coe] at hcnt
    have hch_le : t.choose k ≤ 2 ^ t :=
      (single_le_sum (f := t.choose) (fun _ _ => Nat.zero_le _)
        (mem_range.2 (Nat.lt_succ_of_le hkt))).trans (Nat.sum_range_choose t).le
    refine ((sum_le_sum fun x hx =>
      card_z_vanish_tuple_le hkt htD hD x (mem_filter.1 hx).2).trans_eq
      (by rw [sum_const, smul_eq_mul])).trans ?_
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul_right _ (hcnt.trans (Nat.mul_le_mul_right _ hch_le))
  have hhalf : k * #Fy / 2 ≤ 2 * a := by
    have : #(freeX ρ) ≤ a := (card_le_univ _).trans (by simp)
    obtain ⟨I, -, hI⟩ :=
      Finset.exists_subset_card_eq (s := (univ : Finset (Fin a))) (n := k) (by simp; omega)
    exact (sumset_card_ge_half_mul hI hkt htD hD).trans ((card_le_univ _).trans (by simp))
  refine (div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ).2 hinner).trans_eq (by push_cast; rfl))
    (by positivity)).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hdiv_nat : k * #Fy ≤ 2 * (k * #Fy / 2) + 1 := by omega
  have h1 : ((t : ℝ) - k) * (3 * (r : ℝ) / 4) ≤ ((t : ℝ) - k) * ((#Fx : ℝ) - k) :=
    mul_le_mul_of_nonneg_left (by cast_linarith) (by cast_linarith)
  have h2 : (k : ℝ) * r ≤ (k : ℝ) * #Fy :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hry) (Nat.cast_nonneg k)
  push_cast [hhalf, hkt]
  cast_nlinarith

/-! ### Simultaneous correlation bound against EVERY width-`b` CNF via short point lists -/

/-- Project a restricted CNF `H.restrictBy ρ` onto the free coordinates `Fin #ρ.free` via an
equivalence `eF : Fin #ρ.free ≃ ρ.free`, preserving width and evaluation. -/
private def projectRestrictedCNF {m : ℕ} {ρ : PartialAssignment (Fin m)}
    (eF : Fin #ρ.free ≃ ρ.free) (H : CNF (Fin m)) : CNF (Fin #ρ.free) :=
  (H.restrictBy ρ).map fun c => c.filterMap fun l =>
    if hl : l.1 ∈ ρ.free then some (eF.symm ⟨l.1, hl⟩, l.2) else none

private theorem eval_projectRestrictedCNF {m : ℕ} {ρ : PartialAssignment (Fin m)}
    (eF : Fin #ρ.free ≃ ρ.free) (H : CNF (Fin m)) (w : BitString m) :
    (projectRestrictedCNF eF H).eval (fun j => w (eF j).val) = (H.restrictBy ρ).eval w := by
  rw [Bool.eq_iff_iff, projectRestrictedCNF, CNF.eval_map_eq_true_iff, CNF.eval_eq_true_iff]
  refine forall₂_congr fun c hc => ?_
  rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  refine ⟨fun ⟨l', hl', hxl'⟩ => ?_, fun ⟨l, hlc, hxl⟩ => ?_⟩
  · obtain ⟨l, hlc, hlmap⟩ := List.mem_filterMap.1 hl'
    by_cases hlfree : l.1 ∈ ρ.free
    · simp only [hlfree, ↓reduceDIte, Option.some.injEq] at hlmap
      exact ⟨l, hlc, by simpa only [← hlmap, Equiv.apply_symm_apply] using hxl'⟩
    · simp [hlfree] at hlmap
  · have hlfree : l.1 ∈ ρ.free :=
      PartialAssignment.mem_free.2 (CNF.eq_none_of_mem_restrictBy hc hlc)
    exact ⟨(eF.symm ⟨l.1, hlfree⟩, l.2), List.mem_filterMap.2 ⟨l, hlc, by simp [hlfree]⟩,
      by simpa using hxl⟩

/-- Single-function trilinear correlation tail: for any `1`-bounded `f`, at most a
`(t + 1) * 2 ^ (-t * r / 8)` fraction of `z` achieves correlation `≥ 2 ^ (-r / 8)`. -/
private theorem card_bad_z_single_le {a t D r : ℕ} (ht : 1 ≤ t)
    {ρ : PartialAssignment (Fin (2 * a))}
    (hrx : r ≤ #(freeX ρ)) (hry : r ≤ #(freeY ρ)) (hr16 : 16 ≤ r)
    (ht4 : 4 * t ≤ r) (htD : t * D ≤ #(freeY ρ))
    (hD : ∀ Δ : ℕ, 1 ≤ Δ → Δ < a → diffMult (freeY ρ) Δ ≤ D)
    (f : BitString (2 * a) → ℝ) (hf : ∀ w, |f w| ≤ 1) :
    (#(univ.filter fun z : BitString (2 * a) =>
        (2 : ℝ) ^ (-((r : ℝ) / 8)) ≤ |trilinearCorr ρ z f|) : ℝ) / (2 : ℝ) ^ (2 * a) ≤
      ((t : ℝ) + 1) * (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) := by
  refine (card_bad_z_le_kerCard_moment (t := t) (γ := (2 : ℝ) ^ (-((r : ℝ) / 8))) ρ f hf
    (Real.rpow_pos_of_pos two_pos _)).trans
    ((mul_le_mul_of_nonneg_left
      (expect_kerCard_pow_le hrx hry hr16 ht ht4 htD hD) (by positivity)).trans_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, one_div, ← Real.rpow_neg two_pos.le,
    mul_left_comm, ← Real.rpow_add two_pos]
  congr 2
  push_cast
  ring

/-- **Simultaneous correlation bound against all width-`b` CNFs** for `T_a(·, z)` under a good
restriction `ρ` of `(x, y)` ([Li and Zhong][LiZhong2026], Appendix D.1 Proposition D.1):
if `r ≤ min #(freeX ρ) #(freeY ρ)`, `m_free = #ρ.free ≤ 6 * r`, `4 * t ≤ r`,
`t * D ≤ #(freeY ρ)`, and `freeY ρ` has difference multiplicity at most `D`, then there exists a
bad set `Bad : Finset (BitString (2 * a))` of fraction at most
`(2 : ℝ) ^ (m_free * L) * (t + 1) * 2 ^ (-t * r / 8)` such that for every `z ∉ Bad` and **every**
width-`b` CNF `H` on `Fin (2 * a)`,
`|trilinearCorr ρ z (cnfInd (H.restrictBy ρ))| ≤ 2 ^ (-r / 30)`. -/
theorem exists_bad_z_widthCNF_le {a b t D r : ℕ}
    {ρ : PartialAssignment (Fin (2 * a))}
    (hrx : r ≤ #(freeX ρ)) (hry : r ≤ #(freeY ρ))
    (hm_le : #ρ.free ≤ 6 * r)
    (ht4 : 4 * t ≤ r) (htD : t * D ≤ #(freeY ρ))
    (hD : ∀ Δ : ℕ, 1 ≤ Δ → Δ < a → diffMult (freeY ρ) Δ ≤ D) :
    let mFree := #ρ.free
    let L := 2 ^ (1000 * b) * (b * (Nat.log 2 (2 * mFree + 1) + 1) + 1)
    ∃ Bad : Finset (BitString (2 * a)),
      (#Bad : ℝ) / (2 : ℝ) ^ (2 * a) ≤
        (2 : ℝ) ^ (mFree * L) * ((t : ℝ) + 1) * (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) ∧
      ∀ z : BitString (2 * a), z ∉ Bad →
        ∀ H : CNF (Fin (2 * a)), (∀ c ∈ H, c.length ≤ b) →
          |trilinearCorr ρ z (cnfInd (H.restrictBy ρ))| ≤ (2 : ℝ) ^ (-((r : ℝ) / 30)) := by
  intro mFree L
  by_cases hcond : 1 ≤ t ∧ 16 ≤ r
  swap
  · refine ⟨univ, ?_, fun z hz => absurd (mem_univ z) hz⟩
    have hmL : 2 * r ≤ mFree * L :=
      (by have := card_free_eq_add_freeX_freeY ρ; dsimp only [mFree]; omega : 2 * r ≤ mFree).trans
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)))
    have ht3 : t ≤ 3 := by omega
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, div_self (by positivity), mul_right_comm,
      ← Real.rpow_natCast (2 : ℝ) (mFree * L), ← Real.rpow_add two_pos]
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow one_le_two (by cast_nlinarith [Nat.cast_nonneg (α := ℝ) r]))
      (by linarith [Nat.cast_nonneg (α := ℝ) t])
  obtain ⟨ht, hr16⟩ := hcond
  let eF : Fin mFree ≃ ρ.free := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let liftInd (K : Finset (BitString mFree)) (w : BitString (2 * a)) : ℝ :=
    if (fun j : Fin mFree => w (eF j).val) ∈ K then 1 else 0
  let γ : ℝ := (2 : ℝ) ^ (-((r : ℝ) / 8))
  let badFor (seq : Fin L → BitString mFree) : Finset (BitString (2 * a)) :=
    univ.filter fun z => γ ≤ |trilinearCorr ρ z (liftInd (widthClosure b (univ.image seq)))|
  let Bad : Finset (BitString (2 * a)) := (univ : Finset (Fin L → BitString mFree)).biUnion badFor
  refine ⟨Bad, ?_, fun z hz H hH => ?_⟩
  · refine (div_le_div_of_nonneg_right
        ((Nat.cast_le (α := ℝ).2 (card_biUnion_le (s := (univ : Finset (Fin L → BitString mFree)))
          (t := badFor))).trans_eq (Nat.cast_sum ..)) (by positivity)).trans ?_
    rw [Finset.sum_div]
    simpa [nsmul_eq_mul, ← pow_mul, mul_assoc] using
      sum_le_sum (s := (univ : Finset (Fin L → BitString mFree))) fun seq _ =>
        card_bad_z_single_le ht hrx hry hr16 ht4 htD hD _ fun w => by
          dsimp only [liftInd]
          split_ifs <;> norm_num
  · obtain ⟨R, A, hR, hA, hdisj, hcov⟩ := exists_pointList_partition (C := 1000) (by norm_num)
      (projectRestrictedCNF eF H) fun c' hc' => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
        exact (List.length_filterMap_le _ _).trans (CNF.length_le_of_mem_restrictBy hH _ hc)
    have hexp_ind (w : BitString (2 * a)) :
        cnfInd (H.restrictBy ρ) w = ∑ i : Fin R, liftInd (widthClosure b (A i)) w := by
      dsimp only [cnfInd, liftInd]
      rw [← eval_projectRestrictedCNF eF H w]
      by_cases he : (projectRestrictedCNF eF H).eval (fun j => w (eF j).val) = true
      · obtain ⟨i₀, hi₀⟩ := (hcov _).1 he
        rw [ite_eq_left he, Finset.sum_eq_single i₀
          (fun i _ hne => ite_eq_right fun hi =>
            Finset.disjoint_left.1 (hdisj i₀ i hne.symm) hi₀ hi)
          (fun h => absurd (mem_univ _) h), ite_eq_left hi₀]
      · rw [ite_eq_right he]
        exact (Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => he ((hcov _).2 ⟨i, hi⟩)).symm
    have hpiece_le (i : Fin R) : |trilinearCorr ρ z (liftInd (widthClosure b (A i)))| ≤ γ := by
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (hA i).1
      let eA : Fin #(A i) ≃ A i := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
      let seq : Fin L → BitString mFree :=
        fun j => if hj : j.val < #(A i) then (eA ⟨j.val, hj⟩).val else a₀
      have himg_eq : univ.image seq = A i := by
        ext x
        simp only [mem_image, mem_univ, true_and, seq]
        refine ⟨fun ⟨j, hj⟩ => hj ▸ by
            split_ifs with h
            · exact (eA ⟨j.val, h⟩).property
            · exact ha₀,
          fun hx => ⟨⟨(eA.symm ⟨x, hx⟩).val, lt_of_lt_of_le (eA.symm ⟨x, hx⟩).isLt (hA i).2.1⟩,
            by simp only [dite_eq_left (eA.symm ⟨x, hx⟩).isLt, Fin.eta, Equiv.apply_symm_apply]⟩⟩
      have hnot : z ∉ badFor seq := fun h => hz (mem_biUnion.2 ⟨seq, mem_univ seq, h⟩)
      simp only [badFor, mem_filter, mem_univ, true_and, not_le, himg_eq] at hnot
      exact hnot.le
    have hR_mul_γ : (R : ℝ) * γ ≤ (2 : ℝ) ^ (-((r : ℝ) / 30)) := by
      have h8000 : ((8 * (1000 : ℕ) : ℝ) ^ (((1000 : ℕ) : ℝ)⁻¹)) ≤ (2 : ℝ) ^ ((14 : ℝ) / 1000) :=
        (Real.rpow_le_rpow (by norm_num) (by norm_num : (8 * (1000 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ))
          (by positivity)).trans_eq (by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
            norm_num)
      have hR_bound : (R : ℝ) ≤ (2 : ℝ) ^ ((14 : ℝ) / 1000 * (mFree : ℝ)) := by
        rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
        exact (Nat.cast_le.2 hR).trans ((sum_choose_mul_two_pow_le (by norm_num)).trans
          (pow_le_pow_left₀ (by positivity) h8000 mFree))
      exact (mul_le_mul_of_nonneg_right hR_bound (Real.rpow_pos_of_pos two_pos _).le).trans (by
        rw [← Real.rpow_add two_pos]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by cast_linarith))
    exact ((show trilinearCorr ρ z (cnfInd (H.restrictBy ρ)) =
        ∑ i : Fin R, trilinearCorr ρ z (liftInd (widthClosure b (A i))) by
          sum_ring [trilinearCorr, hexp_ind] ▸
      abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hpiece_le i).trans
      (by simp [nsmul_eq_mul]))).trans hR_mul_γ

end Cslib.Circuits.Boolean.AC0ShortPointList
