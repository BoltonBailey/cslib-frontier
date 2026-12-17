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
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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

private theorem signVal_bitEquiv_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signVal (bitEquiv (∑ i ∈ s, f i)) = ∏ i ∈ s, signVal (bitEquiv (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bool.zero_eq_false]
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, signVal_bitEquiv_add, ih]

private theorem sum_signVal_bitEquiv_mul (c : ZMod 2) :
    ∑ y : ZMod 2, signVal (bitEquiv (c * y)) = if c = 0 then (2 : ℝ) else 0 := by
  have h : (∑ y : ZMod 2, signVal (bitEquiv (c * y))) =
      signVal (bitEquiv (c * 0)) + signVal (bitEquiv (c * 1)) :=
    Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide) fun y ⟨hy0, hy1⟩ => by
      rcases ZMod.eq_zero_or_one y with rfl | rfl
      · exact absurd rfl hy0
      · exact absurd rfl hy1
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [h]
  rcases ZMod.eq_zero_or_one c with rfl | rfl
  · simp [Bool.zero_eq_false]; norm_num
  · simp [h10, bitEquiv]

private theorem sum_signVal_bitEquiv_dotProduct {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → ZMod 2) :
    ∑ y : α → ZMod 2, signVal (bitEquiv (∑ i : α, v i * y i)) =
      if v = 0 then (2 : ℝ) ^ Fintype.card α else 0 := by
  have hprod : (∑ y : α → ZMod 2, signVal (bitEquiv (∑ i : α, v i * y i))) =
      ∏ i : α, ∑ b : ZMod 2, signVal (bitEquiv (v i * b)) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun y _ => signVal_bitEquiv_sum univ _
  rw [hprod]
  simp_rw [sum_signVal_bitEquiv_mul]
  by_cases hv : v = 0
  · subst hv
    simp only [Pi.zero_apply, ↓reduceIte, prod_const, card_univ]
  · simp only [hv, ↓reduceIte]
    have hex : ∃ i : α, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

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
  have hsplit (x : α → ZMod 2) :
      (∑ y : β → ZMod 2, signVal (bitEquiv ((∑ i : α, ∑ j : β, M i j * x i * y j) +
          (∑ i : α, u i * x i) + (∑ j : β, v j * y j) + c))) =
      signVal (bitEquiv ((∑ i : α, u i * x i) + c)) *
        ∑ y : β → ZMod 2, signVal (bitEquiv (∑ j : β, ((∑ i : α, M i j * x i) + v j) * y j)) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← signVal_bitEquiv_add]
    congr 2
    sum_ring
  have habs_x (x : α → ZMod 2) :
      |∑ y : β → ZMod 2, signVal (bitEquiv ((∑ i : α, ∑ j : β, M i j * x i * y j) +
          (∑ i : α, u i * x i) + (∑ j : β, v j * y j) + c))| =
      if (fun j : β => (∑ i : α, M i j * x i) + v j) = 0 then (2 : ℝ) ^ Fintype.card β else 0 := by
    rw [hsplit x, abs_mul, abs_signVal, one_mul, sum_signVal_bitEquiv_dotProduct]
    split_ifs
    · exact abs_of_nonneg (by positivity)
    · exact abs_zero
  have hcard_aff : #(univ.filter fun x : α → ZMod 2 =>
      (fun j : β => (∑ i : α, M i j * x i) + v j) = 0) ≤ kerCard M := by
    unfold kerCard
    by_cases hne : (univ.filter fun x : α → ZMod 2 =>
        (fun j : β => (∑ i : α, M i j * x i) + v j) = 0).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx₀' : ∀ j : β, (∑ i : α, M i j * x₀ i) + v j = 0 :=
        fun j => congrFun (mem_filter.1 hx₀).2 j
      refine card_le_card_of_injOn (fun x => x - x₀) (fun x hx => ?_)
        (fun x₁ _ x₂ _ h => sub_left_inj.1 h)
      have hx' : ∀ j : β, (∑ i : α, M i j * x i) + v j = 0 :=
        fun j => congrFun (mem_filter.1 hx).2 j
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun j => ?_⟩)
      have h1 : (∑ i : α, M i j * (x - x₀) i) =
          ((∑ i : α, M i j * x i) + v j) - ((∑ i : α, M i j * x₀ i) + v j) := by
        sum_ring [Pi.sub_apply]
      rw [h1, hx' j, hx₀' j, sub_self]
    · rw [not_nonempty_iff_eq_empty.1 hne, card_empty]
      exact Nat.zero_le _
  calc |∑ x : α → ZMod 2, ∑ y : β → ZMod 2, _|
      ≤ ∑ x : α → ZMod 2, |∑ y : β → ZMod 2, _| := abs_sum_le_sum_abs _ _
    _ = ∑ x : α → ZMod 2, if (fun j : β => (∑ i : α, M i j * x i) + v j) = 0 then
          (2 : ℝ) ^ Fintype.card β else 0 := sum_congr rfl fun x _ => habs_x x
    _ = (#(univ.filter fun x : α → ZMod 2 =>
          (fun j : β => (∑ i : α, M i j * x i) + v j) = 0) : ℝ) * (2 : ℝ) ^ Fintype.card β := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ = (2 : ℝ) ^ Fintype.card β * (#(univ.filter fun x : α → ZMod 2 =>
          (fun j : β => (∑ i : α, M i j * x i) + v j) = 0) : ℝ) := mul_comm _ _
    _ ≤ (2 : ℝ) ^ Fintype.card β * (kerCard M : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_aff) (by positivity)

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
    constructor
    · intro hk
      by_cases hka : k.val < a
      · left; exact ⟨⟨k.val, hka⟩, hk, Fin.ext rfl⟩
      · right
        have hkeq : idxY (⟨k.val - a, by omega⟩ : Fin a) = k := Fin.ext (by dsimp [idxY]; omega)
        refine ⟨⟨k.val - a, by omega⟩, ?_, hkeq⟩
        change ρ (idxY ⟨k.val - a, by omega⟩) = none
        rwa [hkeq]
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact hi
      · exact hj
  have hdisj : Disjoint ((freeX ρ).map (embX a)) ((freeY ρ).map (embY a)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    obtain ⟨i, -, rfl⟩ := mem_map.1 h1
    obtain ⟨j, -, hEq⟩ := mem_map.1 h2
    have hval : a + j.val = i.val := Fin.mk.inj hEq
    omega
  rw [heq, card_union_of_disjoint hdisj, card_map, card_map]

/-- The Toeplitz submatrix `M_z(i, j) = z_{i + j} ∈ ZMod 2` indexed by `freeX ρ × freeY ρ`. -/
private def toeplitzSub {a : ℕ} (ρ : PartialAssignment (Fin (2 * a))) (z : BitString (2 * a))
    (i : freeX ρ) (j : freeY ρ) : ZMod 2 :=
  if z (idxSum i.val j.val) then 1 else 0

/-- Correlation of `T_a(·, z)` under `ρ` with `f : BitString (2 * a) → ℝ`. -/
@[expose] noncomputable def trilinearCorr {a : ℕ} (ρ : PartialAssignment (Fin (2 * a)))
    (z : BitString (2 * a)) (f : BitString (2 * a) → ℝ) : ℝ :=
  (∑ w : BitString (2 * a),
      signVal (bitEquiv (trilinearSum a
        (fun i => ρ.fill w ⟨i.val, by omega⟩)
        (fun j => ρ.fill w ⟨a + j.val, by omega⟩) z)) * f w) / (2 : ℝ) ^ (2 * a)

private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0
private def z2b (v : ZMod 2) : Bool := decide (v = 1)

private theorem b2z_z2b (v : ZMod 2) : b2z (z2b v) = v := by
  rcases ZMod.eq_zero_or_one v with rfl | rfl <;> decide

private theorem z2b_b2z (b : Bool) : z2b (b2z b) = b := by
  cases b <;> decide

/-- Coordinate-splitting equivalence `BitString (2 * a) ≃ ((freeX ρ → ZMod 2) × (freeY ρ → ZMod 2))
× (ρ.support → Bool)` separating free `x`-, free `y`-, and fixed coordinates. -/
private def splitBitStringEquiv {a : ℕ} (ρ : PartialAssignment (Fin (2 * a))) :
    BitString (2 * a) ≃ ((freeX ρ → ZMod 2) × (freeY ρ → ZMod 2)) × (ρ.support → Bool) where
  toFun w := ((fun i => b2z (w (idxX i.val)), fun j => b2z (w (idxY j.val))), fun k => w k.val)
  invFun p k :=
    if hk : k ∈ ρ.support then p.2 ⟨k, hk⟩
    else if hka : k.val < a then
      z2b (p.1.1 ⟨⟨k.val, hka⟩, mem_filter.2 ⟨mem_univ _,
        Option.not_isSome_iff_eq_none.1 fun h => hk (PartialAssignment.mem_support.2 h)⟩⟩)
    else
      z2b (p.1.2 ⟨⟨k.val - a, by omega⟩, mem_filter.2 ⟨mem_univ _, by
        have hkeq : (⟨a + (k.val - a), by omega⟩ : Fin (2 * a)) = k := Fin.ext (by dsimp; omega)
        rw [hkeq]
        exact Option.not_isSome_iff_eq_none.1 fun h => hk (PartialAssignment.mem_support.2 h)⟩⟩)
  left_inv w := funext fun k => by
    dsimp only
    split_ifs with hk hka
    · rfl
    · exact z2b_b2z (w k)
    · have hkeq : idxY (⟨k.val - a, by omega⟩ : Fin a) = k := Fin.ext (by dsimp [idxY]; omega)
      rw [hkeq, z2b_b2z]
  right_inv := fun ⟨⟨x, y⟩, r⟩ =>
    Prod.ext (Prod.ext (funext fun i => by
      have hns : idxX i.val ∉ ρ.support := by
        rw [PartialAssignment.mem_support, idxX, (mem_filter.1 i.property).2]
        simp
      have hlt : (idxX i.val).val < a := i.val.isLt
      dsimp only
      rw [dite_eq_right hns, dite_eq_left hlt, b2z_z2b]
      exact congrArg x (Subtype.ext (Fin.ext rfl)))
      (funext fun j => by
      have hns : idxY j.val ∉ ρ.support := by
        rw [PartialAssignment.mem_support, idxY, (mem_filter.1 j.property).2]
        simp
      have hlt : ¬ ((idxY j.val).val < a) := by
        dsimp [idxY]
        omega
      dsimp only
      rw [dite_eq_right hns, dite_eq_right hlt, b2z_z2b]
      exact congrArg y (Subtype.ext (Fin.ext (by dsimp [idxY]; omega)))))
      (funext fun k => dite_eq_left k.property)

/-- Under `splitBitStringEquiv`, the restricted trilinear form `T_a(ρ.fill w, z)` expands into
the Toeplitz bilinear form on `(freeX ρ, freeY ρ)` plus linear and constant terms independent of
`ρ.support`. -/
private theorem trilinearSum_splitBitString {a : ℕ} (ρ : PartialAssignment (Fin (2 * a)))
    (z : BitString (2 * a)) (x : freeX ρ → ZMod 2) (y : freeY ρ → ZMod 2) (r : ρ.support → Bool) :
    let Fx := freeX ρ
    let Fy := freeY ρ
    let fixedX (i : Fin a) : ZMod 2 := b2z ((ρ (idxX i)).getD false)
    let fixedY (j : Fin a) : ZMod 2 := b2z ((ρ (idxY j)).getD false)
    let uLin (i : Fx) : ZMod 2 := ∑ j ∈ univ \ Fy, b2z (z (idxSum i.val j)) * fixedY j
    let vLin (j : Fy) : ZMod 2 := ∑ i ∈ univ \ Fx, b2z (z (idxSum i j.val)) * fixedX i
    let cConst : ZMod 2 :=
      ∑ i ∈ univ \ Fx, ∑ j ∈ univ \ Fy, b2z (z (idxSum i j)) * fixedX i * fixedY j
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
      (hfree : ∀ k : F, b2z (w (idx k.val)) = vec k) (k : Fin a) :
      b2z (ρ.fill w (idx k)) =
        if hk : k ∈ F then vec ⟨k, hk⟩ else b2z ((ρ (idx k)).getD false) := by
    by_cases hk : k ∈ F
    · rw [dite_eq_left hk, PartialAssignment.fill_of_eq_none ((hmem k).1 hk)]
      exact hfree ⟨k, hk⟩
    · rw [dite_eq_right hk]
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 fun h => hk ((hmem k).2 h)
      rw [PartialAssignment.fill_of_eq_some hv, hv, Option.getD_some]
  have hx_val := hcoord (idx := idxX) (F := Fx) (vec := x)
    (fun k => by simp [Fx, freeX, idxX])
    (fun k => congrFun (congrArg Prod.fst (congrArg Prod.fst heW)) k)
  have hy_val := hcoord (idx := idxY) (F := Fy) (vec := y)
    (fun k => by simp [Fy, freeY, idxY])
    (fun k => congrFun (congrArg Prod.snd (congrArg Prod.fst heW)) k)
  have hterm (i j : Fin a) :
      (if z ⟨i.val + j.val, by omega⟩ && ρ.fill w (idxX i) && ρ.fill w (idxY j) then
        (1 : ZMod 2) else 0) =
      b2z (z (idxSum i j)) * (if hi : i ∈ Fx then x ⟨i, hi⟩ else fixedX i) *
        (if hj : j ∈ Fy then y ⟨j, hj⟩ else fixedY j) := by
    rw [← hx_val i, ← hy_val j]
    dsimp only [b2z, idxSum]
    cases z ⟨i.val + j.val, by omega⟩ <;> cases ρ.fill w (idxX i) <;>
      cases ρ.fill w (idxY j) <;> decide
  have hsplit (S : Finset (Fin a)) (F : Fin a → ZMod 2) :
      (∑ i : Fin a, F i) = (∑ i ∈ S, F i) + ∑ i ∈ univ \ S, F i := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ S)]
  unfold trilinearSum
  simp_rw [hterm]
  rw [hsplit Fx]
  simp_rw [hsplit Fy]
  rw [sum_add_distrib, sum_add_distrib]
  have hFF : (∑ i ∈ Fx, ∑ j ∈ Fy, b2z (z (idxSum i j)) *
      (if hi : i ∈ Fx then x ⟨i, hi⟩ else fixedX i) *
      (if hj : j ∈ Fy then y ⟨j, hj⟩ else fixedY j)) =
      ∑ i : Fx, ∑ j : Fy, toeplitzSub ρ z i j * x i * y j := by
    rw [← sum_coe_sort Fx]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_coe_sort Fy]
    exact sum_congr rfl fun j _ => by
      rw [dite_eq_left i.property, dite_eq_left j.property]
      rfl
  have hFc : (∑ i ∈ Fx, ∑ j ∈ univ \ Fy, b2z (z (idxSum i j)) *
      (if hi : i ∈ Fx then x ⟨i, hi⟩ else fixedX i) *
      (if hj : j ∈ Fy then y ⟨j, hj⟩ else fixedY j)) = ∑ i : Fx, uLin i * x i := by
    rw [← sum_coe_sort Fx]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact sum_congr rfl fun j hj => by
      rw [dite_eq_left i.property, dite_eq_right (mem_sdiff.1 hj).2]
      ring
  have hcF : (∑ i ∈ univ \ Fx, ∑ j ∈ Fy, b2z (z (idxSum i j)) *
      (if hi : i ∈ Fx then x ⟨i, hi⟩ else fixedX i) *
      (if hj : j ∈ Fy then y ⟨j, hj⟩ else fixedY j)) = ∑ j : Fy, vLin j * y j := by
    rw [Finset.sum_comm, ← sum_coe_sort Fy]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact sum_congr rfl fun i hi => by
      rw [dite_eq_right (mem_sdiff.1 hi).2, dite_eq_left j.property]
  have hcc : (∑ i ∈ univ \ Fx, ∑ j ∈ univ \ Fy, b2z (z (idxSum i j)) *
      (if hi : i ∈ Fx then x ⟨i, hi⟩ else fixedX i) *
      (if hj : j ∈ Fy then y ⟨j, hj⟩ else fixedY j)) = cConst :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [dite_eq_right (mem_sdiff.1 hi).2, dite_eq_right (mem_sdiff.1 hj).2]
  rw [hFF, hFc, hcF, hcc]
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
  let fixedX (i : Fin a) : ZMod 2 := b2z ((ρ (idxX i)).getD false)
  let fixedY (j : Fin a) : ZMod 2 := b2z ((ρ (idxY j)).getD false)
  let uLin (i : Fx) : ZMod 2 := ∑ j ∈ univ \ Fy, b2z (z (idxSum i.val j)) * fixedY j
  let vLin (j : Fy) : ZMod 2 := ∑ i ∈ univ \ Fx, b2z (z (idxSum i j.val)) * fixedX i
  let cConst : ZMod 2 :=
    ∑ i ∈ univ \ Fx, ∑ j ∈ univ \ Fy, b2z (z (idxSum i j)) * fixedX i * fixedY j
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
    rw [← pow_add, ← pow_add]
    congr 1
    dsimp only [Fx, Fy]
    omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (2 : ℝ) ^ #ρ.support * |∑ x : Fx → ZMod 2, ∑ y : Fy → ZMod 2, _| * (2 : ℝ) ^ #Fx
      ≤ (2 : ℝ) ^ #ρ.support * ((2 : ℝ) ^ #Fy * (kerCard (toeplitzSub ρ z) : ℝ)) *
          (2 : ℝ) ^ #Fx :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbil (by positivity)) (by positivity)
    _ = (kerCard (toeplitzSub ρ z) : ℝ) * ((2 : ℝ) ^ #ρ.support * (2 : ℝ) ^ #Fy * (2 : ℝ) ^ #Fx) :=
        by ring
    _ = (kerCard (toeplitzSub ρ z) : ℝ) * (2 : ℝ) ^ (2 * a) := by rw [← hpow_tot]

private theorem trilinearSum_xor {a : ℕ} (x y : BitString a) (z₁ z₂ : BitString (2 * a)) :
    trilinearSum a x y z₁ + trilinearSum a x y z₂ =
      trilinearSum a x y (fun k => z₁ k ^^ z₂ k) := by
  unfold trilinearSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hbit : ∀ b₁ b₂ c d : Bool,
      (if b₁ && c && d then (1 : ZMod 2) else 0) + (if b₂ && c && d then 1 else 0) =
        if (b₁ ^^ b₂) && c && d then 1 else 0 := by decide
  exact hbit _ _ _ _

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
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hsgn_abs (z : BitString (2 * a)) : |sgn z| = 1 := by
    dsimp only [sgn]
    split_ifs <;> norm_num
  let G (w : BitString (2 * a)) : ℝ := ∑ z ∈ Sbad, sgn z * signVal (bitEquiv (trilinearSum a
    (fun i => ρ.fill w (idxX i)) (fun j => ρ.fill w (idxY j)) z))
  have hswap : (∑ z ∈ Sbad, |trilinearCorr ρ z f|) =
      (∑ w : BitString (2 * a), f w * G w) / (2 : ℝ) ^ (2 * a) := by
    rw [sum_congr rfl fun z _ => (hsgn_mul z).symm]
    sum_ring [trilinearCorr, G, idxX, idxY]
  have hf2 : (∑ w : BitString (2 * a), f w ^ 2) ≤ (2 : ℝ) ^ (2 * a) := by
    calc ∑ w : BitString (2 * a), f w ^ 2
        ≤ ∑ _w : BitString (2 * a), (1 : ℝ) := sum_le_sum fun w _ => by nlinarith [abs_le.1 (hf w)]
      _ = (2 : ℝ) ^ (2 * a) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hG2 : (∑ w : BitString (2 * a), G w ^ 2) / (2 : ℝ) ^ (2 * a) ≤
      ∑ z₁ ∈ Sbad, ∑ z₂ ∈ Sbad,
        (kerCard (toeplitzSub ρ (fun k => z₁ k ^^ z₂ k)) : ℝ) / (2 : ℝ) ^ #(freeX ρ) := by
    have hexp : ∑ w : BitString (2 * a), G w ^ 2 =
        ∑ z₁ ∈ Sbad, ∑ z₂ ∈ Sbad, (sgn z₁ * sgn z₂) * ∑ w : BitString (2 * a),
          signVal (bitEquiv (trilinearSum a (fun i => ρ.fill w (idxX i))
            (fun j => ρ.fill w (idxY j)) (fun k => z₁ k ^^ z₂ k))) := by
      sum_ring [G, ← trilinearSum_xor, signVal_bitEquiv_add]
    rw [hexp, Finset.sum_div]
    refine sum_le_sum fun z₁ _ => ?_
    rw [Finset.sum_div]
    refine sum_le_sum fun z₂ _ => (le_abs_self _).trans ?_
    rw [abs_div, abs_mul, abs_mul, hsgn_abs, hsgn_abs, one_mul, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * a))]
    exact abs_expect_trilinear_le ρ _
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * a) := by positivity
  calc (∑ z ∈ Sbad, |trilinearCorr ρ z f|) ^ 2
      = (∑ w : BitString (2 * a), f w * G w) ^ 2 / ((2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ (2 * a)) := by
          rw [hswap, div_pow, sq ((2 : ℝ) ^ (2 * a))]
    _ ≤ ((∑ w : BitString (2 * a), f w ^ 2) * (∑ w : BitString (2 * a), G w ^ 2)) /
          ((2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ (2 * a)) :=
        div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq univ f G) (by positivity)
    _ ≤ ((2 : ℝ) ^ (2 * a) * (∑ w : BitString (2 * a), G w ^ 2)) /
          ((2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ (2 * a)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hf2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (by positivity)
    _ = (∑ w : BitString (2 * a), G w ^ 2) / (2 : ℝ) ^ (2 * a) := by field_simp [hpos2.ne']
    _ ≤ _ := hG2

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
  by_cases hSne : Sbad.Nonempty
  · have hSpos : (0 : ℝ) < #Sbad := Nat.cast_pos.2 hSne.card_pos
    let hval (p : BitString (2 * a) × BitString (2 * a)) : ℝ :=
      (kerCard (toeplitzSub ρ (fun k => p.1 k ^^ p.2 k)) : ℝ) / (2 : ℝ) ^ #(freeX ρ)
    have hcs_sq : (γ * (#Sbad : ℝ)) ^ 2 ≤ ∑ p ∈ Sbad ×ˢ Sbad, hval p := by
      rw [Finset.sum_product]
      have h1 : γ * (#Sbad : ℝ) ≤ ∑ z ∈ Sbad, |trilinearCorr ρ z f| := by
        simpa only [sum_const, nsmul_eq_mul, mul_comm] using
          sum_le_sum fun z (hz : z ∈ Sbad) => (mem_filter.1 hz).2
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans (sq_sum_abs_trilinearCorr_le ρ f hf Sbad)
    have havg : γ ^ 2 ≤ (∑ p ∈ Sbad ×ˢ Sbad, hval p) / ((#Sbad : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      simpa only [mul_pow] using hcs_sq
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
    have hsum_z2 (z₁ : BitString (2 * a)) :
        (∑ z₂ ∈ Sbad, (hval (z₁, z₂)) ^ t) ≤
        ∑ z : BitString (2 * a),
          ((kerCard (toeplitzSub ρ z) : ℝ) / (2 : ℝ) ^ #(freeX ρ)) ^ t := by
      let xorEquiv : BitString (2 * a) ≃ BitString (2 * a) :=
        { toFun := fun z₂ k => z₁ k ^^ z₂ k
          invFun := fun z k => z₁ k ^^ z k
          left_inv := fun z₂ => funext fun k => by
            dsimp only
            cases z₁ k <;> cases z₂ k <;> rfl
          right_inv := fun z => funext fun k => by
            dsimp only
            cases z₁ k <;> cases z k <;> rfl }
      have himg : ∑ z₂ ∈ Sbad, (hval (z₁, z₂)) ^ t =
          ∑ z ∈ Sbad.image xorEquiv,
            ((kerCard (toeplitzSub ρ z) : ℝ) / (2 : ℝ) ^ #(freeX ρ)) ^ t := by
        dsimp only [hval, xorEquiv]
        exact (Finset.sum_image
          (f := fun z => ((kerCard (toeplitzSub ρ z) : ℝ) / (2 : ℝ) ^ #(freeX ρ)) ^ t)
          fun _ _ _ _ h => xorEquiv.injective h).symm
      exact himg.le.trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
    have hpow_le : γ ^ (2 * t) * ((#Sbad : ℝ) ^ 2) ≤
        (#Sbad : ℝ) * ∑ z : BitString (2 * a),
          ((kerCard (toeplitzSub ρ z) : ℝ) / (2 : ℝ) ^ #(freeX ρ)) ^ t := by
      have h1 : γ ^ (2 * t) ≤ (∑ p ∈ Sbad ×ˢ Sbad, (hval p) ^ t) / ((#Sbad : ℝ) ^ 2) := by
        rw [pow_mul]
        exact (pow_le_pow_left₀ (by positivity) havg t).trans hjensen
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (#Sbad : ℝ) ^ 2)).1 h1
      rw [Finset.sum_product] at h2
      exact h2.trans
        ((sum_le_sum fun z₁ _ => hsum_z2 z₁).trans_eq (by rw [sum_const, nsmul_eq_mul]))
    have hmain : γ ^ (2 * t) * (#Sbad : ℝ) ≤
        ∑ z : BitString (2 * a), ((kerCard (toeplitzSub ρ z) : ℝ) / (2 : ℝ) ^ #(freeX ρ)) ^ t := by
      nlinarith
    have hγpow_pos : 0 < γ ^ (2 * t) := by positivity
    rw [one_div, inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * a) := by positivity
    nlinarith
  · rw [show #(univ.filter fun z : BitString (2 * a) => γ ≤ |trilinearCorr ρ z f|) = 0 from
      card_eq_zero.2 (not_nonempty_iff_eq_empty.1 hSne)]
    simp only [Nat.cast_zero, zero_div]
    positivity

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
  | zero =>
    intro _ _
    exact ⟨Fin.elim0, Fin.elim0, fun u => u.elim0, fun u => u.elim0, fun u => u.elim0,
      fun u => u.elim0⟩
  | succ k ih =>
    intro U hdim
    have hUne : ∃ v ∈ U, v ≠ 0 := by
      by_contra hall
      push Not at hall
      have hbot : U = ⊥ := eq_bot_iff.2 fun v hv => (Submodule.mem_bot (ZMod 2)).2 (hall v hv)
      rw [hbot, finrank_bot] at hdim
      omega
    let active : Finset Jx := univ.filter fun i : Jx => ∃ v ∈ U, v i ≠ 0
    have hact_ne : active.Nonempty := by
      obtain ⟨v, hvU, hv0⟩ := hUne
      have ⟨i, hi⟩ : ∃ i : Jx, v i ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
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
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ev) = k := by
      have hrt := LinearMap.finrank_range_add_finrank_ker ev
      rw [hsurj, finrank_top, Module.finrank_self, hdim] at hrt
      omega
    let U' : Submodule (ZMod 2) (Jx → ZMod 2) := (LinearMap.ker ev).map U.subtype
    have hU'_dim : Module.finrank (ZMod 2) U' = k := by
      have h1 := LinearEquiv.finrank_eq
        (LinearEquiv.ofInjective (U.subtype.comp (LinearMap.ker ev).subtype)
          (U.injective_subtype.comp (LinearMap.ker ev).injective_subtype))
      have hrange : LinearMap.range (U.subtype.comp (LinearMap.ker ev).subtype) = U' := by
        ext v; simp [U', Submodule.mem_map]
      rw [hrange] at h1
      exact h1.symm.trans hker_dim
    obtain ⟨w', piv', hw'U', hpiv'_inj, hw'_one, hw'_zero⟩ := ih U' hU'_dim
    have hw'_in_U : ∀ u, w' u ∈ U := fun u => by
      obtain ⟨⟨v, hvU⟩, -, rfl⟩ := Submodule.mem_map.1 (hw'U' u); exact hvU
    have hpiv'_lt : ∀ u, (piv' u).val.val < iMax.val.val := fun u => by
      obtain ⟨⟨v, _⟩, hker, hveq⟩ := Submodule.mem_map.1 (hw'U' u)
      have hv_iMax : w' u iMax = 0 := hveq ▸ hker
      have hne : (piv' u).val.val ≠ iMax.val.val := fun h => by
        have h1 := hw'_one u
        rw [show piv' u = iMax from Subtype.ext (Fin.ext h), hv_iMax] at h1
        exact absurd h1 (by decide)
      have hle : (piv' u).val.val ≤ iMax.val.val := by
        by_contra hgt; push Not at hgt
        have h0 := habove (w' u) (hw'_in_U u) (piv' u) hgt
        rw [hw'_one u] at h0; exact absurd h0 (by decide)
      omega
    refine ⟨Fin.cons vMax w', Fin.cons iMax piv',
      Fin.cases hvMaxU hw'_in_U, ?_, Fin.cases hvMax_one hw'_one,
      Fin.cases (habove vMax hvMaxU) hw'_zero⟩
    intro u₁ u₂
    refine Fin.cases (Fin.cases (fun _ => rfl) fun u₂' h => ?_)
      (fun u₁' => Fin.cases (fun h => ?_) fun u₂' h => congrArg Fin.succ (hpiv'_inj h)) u₁ u₂
    · rw [Fin.cons_zero, Fin.cons_succ] at h
      exact absurd (h ▸ hpiv'_lt u₂') (lt_irrefl _)
    · rw [Fin.cons_zero, Fin.cons_succ] at h
      exact absurd (h.symm ▸ hpiv'_lt u₁') (lt_irrefl _)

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
    · have hgt : i₂.val < i₁.val := by
        have : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
        omega
      rw [inter_comm]
      exact this i₂ i₁ hne.symm hgt
    let Δ : ℕ := i₂.val - i₁.val
    have hΔ1 : 1 ≤ Δ := by omega
    have hΔa : Δ < a := by omega
    have hsub : T i₁ ∩ T i₂ ⊆ (Jy.filter fun j : Fin a =>
        ∃ h : j.val + Δ < a, ⟨j.val + Δ, h⟩ ∈ Jy).image (fun j : Fin a => idxSum i₂ j) := by
      intro s hs
      obtain ⟨hs1, hs2⟩ := mem_inter.1 hs
      obtain ⟨j₁, hj₁, rfl⟩ := mem_image.1 hs1
      obtain ⟨j₂, hj₂, heq⟩ := mem_image.1 hs2
      have hsum : i₂.val + j₂.val = i₁.val + j₁.val := Fin.mk.inj heq
      have hj1_eq : j₂.val + Δ = j₁.val := by omega
      refine mem_image.2 ⟨j₂, mem_filter.2 ⟨hj₂, by omega, ?_⟩, Fin.ext hsum⟩
      have : (⟨j₂.val + Δ, by omega⟩ : Fin a) = j₁ := Fin.ext hj1_eq
      rwa [this]
    exact (card_le_card hsub).trans (card_image_le.trans (hD Δ hΔ1 hΔa))
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I' hi ih =>
    let S (X : Finset (Fin a)) : Finset (Fin (2 * a)) := X.biUnion T
    have hS_ins : S (insert i I') = T i ∪ S I' := by simp [S, biUnion_insert]
    have hinter_le : #(T i ∩ S I') ≤ #I' * D := by
      have hsub : T i ∩ S I' ⊆ I'.biUnion fun i' => T i ∩ T i' := by
        intro s hs
        obtain ⟨hsT, hsS⟩ := mem_inter.1 hs
        obtain ⟨i', hi', hsTi'⟩ := mem_biUnion.1 hsS
        exact mem_biUnion.2 ⟨i', hi', mem_inter.2 ⟨hsT, hsTi'⟩⟩
      calc #(T i ∩ S I')
          ≤ #(I'.biUnion fun i' => T i ∩ T i') := card_le_card hsub
        _ ≤ ∑ i' ∈ I', #(T i ∩ T i') := card_biUnion_le
        _ ≤ ∑ _i' ∈ I', D := sum_le_sum fun i' hi' => hinter_pair i i' (fun h => hi (h ▸ hi'))
        _ = #I' * D := by rw [sum_const, smul_eq_mul]
    have hunion_card : #(T i ∪ S I') + #(T i ∩ S I') = #(T i) + #(S I') :=
      card_union_add_card_inter _ _
    have htri : (#I' + 1) * #I' / 2 = #I' * (#I' - 1) / 2 + #I' := by
      rcases eq_or_ne #I' 0 with h0 | hne
      · simp [h0]
      · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
        rw [hn]
        have h1 : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
        simp
    change #(insert i I') * #Jy ≤
      #(S (insert i I')) + (#(insert i I') * (#(insert i I') - 1) / 2) * D
    rw [card_insert_of_notMem hi, Nat.add_sub_cancel, htri, Nat.add_mul, Nat.add_mul, one_mul,
      hS_ins]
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
    (univ.image fun u : Fin k => (piv u).val).biUnion fun i =>
      (freeY ρ).image fun j => idxSum i j
  let Sol : Finset (BitString (2 * a)) :=
    univ.filter fun z : BitString (2 * a) =>
      ∀ (u : Fin k) (j : freeY ρ), ∑ i : freeX ρ, toeplitzSub ρ z i j * w u i = 0
  let proj (z : BitString (2 * a)) : {s : Fin (2 * a) // s ∉ Ssum} → Bool := fun s => z s.val
  have hinj : Set.InjOn proj Sol := by
    intro z₁ hz₁ z₂ hz₂ hproj
    have h1 := (mem_filter.1 hz₁).2
    have h2 := (mem_filter.1 hz₂).2
    have hall : ∀ (s : ℕ) (hs : s < 2 * a), z₁ ⟨s, hs⟩ = z₂ ⟨s, hs⟩ := by
      intro s
      induction s using Nat.strongRecOn with
      | ind s ih =>
        intro hs
        by_cases hmem : (⟨s, hs⟩ : Fin (2 * a)) ∈ Ssum
        · obtain ⟨i₀, hi₀, hsj⟩ := mem_biUnion.1 hmem
          obtain ⟨u, -, rfl⟩ := mem_image.1 hi₀
          obtain ⟨j₀, hj₀, hsum_eq⟩ := mem_image.1 hsj
          have hs_eq : (piv u).val.val + j₀.val = s := Fin.mk.inj hsum_eq
          have heq1 := h1 u ⟨j₀, hj₀⟩
          have heq2 := h2 u ⟨j₀, hj₀⟩
          have hrest :
              ∑ i ∈ univ.erase (piv u), toeplitzSub ρ z₁ i ⟨j₀, hj₀⟩ * w u i =
              ∑ i ∈ univ.erase (piv u), toeplitzSub ρ z₂ i ⟨j₀, hj₀⟩ * w u i := by
            refine sum_congr rfl fun i hi => ?_
            have hine : i ≠ piv u := (mem_erase.1 hi).1
            by_cases hgt : (piv u).val.val < i.val.val
            · rw [hpiv_zero u i hgt, mul_zero, mul_zero]
            · have hlt : i.val.val < (piv u).val.val := by
                have : i.val.val ≠ (piv u).val.val := fun h => hine (Subtype.ext (Fin.ext h))
                omega
              have hlt_s : i.val.val + j₀.val < s := by omega
              have hzeq := ih (i.val.val + j₀.val) hlt_s (by omega)
              simp only [toeplitzSub, idxSum, hzeq]
              rfl
          rw [← add_sum_erase _ _ (mem_univ (piv u))] at heq1 heq2
          rw [hpiv_one u, mul_one] at heq1 heq2
          have htop : toeplitzSub ρ z₁ (piv u) ⟨j₀, hj₀⟩ = toeplitzSub ρ z₂ (piv u) ⟨j₀, hj₀⟩ := by
            have : toeplitzSub ρ z₁ (piv u) ⟨j₀, hj₀⟩ +
                ∑ i ∈ univ.erase (piv u), toeplitzSub ρ z₁ i ⟨j₀, hj₀⟩ * w u i =
                toeplitzSub ρ z₂ (piv u) ⟨j₀, hj₀⟩ +
                ∑ i ∈ univ.erase (piv u), toeplitzSub ρ z₁ i ⟨j₀, hj₀⟩ * w u i := by
              rw [heq1, ← heq2, hrest]
            exact add_right_cancel this
          have hidx : idxSum (piv u).val j₀ = ⟨s, hs⟩ := Fin.ext hs_eq
          simp only [toeplitzSub, hidx] at htop
          cases hz1 : z₁ ⟨s, hs⟩ <;> cases hz2 : z₂ ⟨s, hs⟩ <;> simp_all
        · exact congrFun hproj ⟨⟨s, hs⟩, hmem⟩
    funext ⟨s, hs⟩
    exact hall s hs
  calc #Sol
      = #(Sol.image proj) := (card_image_of_injOn hinj).symm
    _ ≤ #(univ : Finset ({s : Fin (2 * a) // s ∉ Ssum} → Bool)) := card_le_univ _
    _ = 2 ^ (2 * a - #Ssum) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
          Fintype.card_fin, Fintype.card_coe]

private theorem finrank_span_range_le {α : Type*} {t : ℕ} (x : Fin t → (α → ZMod 2)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x)) ≤ t := by
  classical
  refine (finrank_span_le_card (R := ZMod 2) (Set.range x)).trans ?_
  rw [Set.toFinset_range]
  exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])

private theorem card_filter_snd_eq_image_fst {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (x : β) :
    #(S.filter fun p => p.2 = x) = #((S.filter fun p => p.2 = x).image Prod.fst) :=
  (card_image_of_injOn fun _ hp₁ _ hp₂ hfst =>
    Prod.ext hfst
      ((mem_filter.1 (mem_coe.1 hp₁)).2.trans (mem_filter.1 (mem_coe.1 hp₂)).2.symm)).symm

open scoped Classical in
/-- Rank of the `ZMod 2`-span after prepending a vector `v` to a tuple `x`. -/
private theorem finrank_span_cons_eq {α : Type} [Finite α]
    {t : ℕ} (v : α → ZMod 2) (x : Fin t → (α → ZMod 2)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (Fin.cons v x))) =
      if v ∈ Submodule.span (ZMod 2) (Set.range x) then
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x))
      else Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x)) + 1 := by
  have hrange : Submodule.span (ZMod 2) (Set.range (Fin.cons v x)) =
      Submodule.span (ZMod 2) {v} ⊔ Submodule.span (ZMod 2) (Set.range x) := by
    rw [← Submodule.span_union]
    congr 1
    ext y
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ => Fin.cases (fun h => Or.inl h.symm) (fun j h => Or.inr ⟨j, h⟩) i hi,
      fun h => h.elim (fun hy => ⟨0, hy.symm⟩) fun ⟨j, hj⟩ => ⟨j.succ, hj⟩⟩
  rw [hrange]
  split_ifs with hv
  · rw [sup_eq_right.2 (Submodule.span_le.2 (Set.singleton_subset_iff.2 hv))]
  · have hdisj : Submodule.span (ZMod 2) ({v} : Set (α → ZMod 2)) ⊓
        Submodule.span (ZMod 2) (Set.range x) = ⊥ := eq_bot_iff.2 fun w ⟨hwL, hwU⟩ => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hwL
      rcases ZMod.eq_zero_or_one c with rfl | rfl
      · simp
      · exact absurd (by simpa only [one_smul, SetLike.mem_coe] using hwU) hv
    have hLdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v} : Set (α → ZMod 2))) = 1 :=
      finrank_span_singleton fun h => hv (h ▸ Submodule.zero_mem _)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span (ZMod 2) ({v} : Set (α → ZMod 2))) (Submodule.span (ZMod 2) (Set.range x))
    rw [hdisj, finrank_bot, add_zero, hLdim] at hsum
    omega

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
  intro t
  induction t with
  | zero =>
    intro k
    have hspan (x : Fin 0 → (α → ZMod 2)) :
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x)) = 0 := by
      rw [Set.range_eq_empty x, Submodule.span_empty, finrank_bot]
    cases k <;> simp [hspan]
  | succ t ih =>
    intro k
    let eCons := (Fin.consEquiv (fun _ : Fin (t + 1) => α → ZMod 2))
    let P : Finset ((α → ZMod 2) × (Fin t → (α → ZMod 2))) :=
      univ.filter fun p => rk (Fin.cons p.1 p.2) = k
    rw [show #(univ.filter fun x : Fin (t + 1) → (α → ZMod 2) =>
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x)) = k) = #P from
      card_nbij' eCons.symm eCons
        (fun x hx => mem_filter.2 ⟨mem_univ _, by
          change rk (eCons (eCons.symm x)) = k
          rw [eCons.apply_symm_apply]
          exact (mem_filter.1 hx).2⟩)
        (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩)
        (fun x _ => eCons.apply_symm_apply x) (fun p _ => eCons.symm_apply_apply p)]
    let P1 := P.filter fun p => p.1 ∈ Submodule.span (ZMod 2) (Set.range p.2)
    let P2 := P.filter fun p => p.1 ∉ Submodule.span (ZMod 2) (Set.range p.2)
    have hP_split : #P = #P1 + #P2 :=
      (card_filter_add_card_filter_not (s := P)
        (fun p => p.1 ∈ Submodule.span (ZMod 2) (Set.range p.2))).symm
    have hP1 : #P1 ≤ t.choose k * 2 ^ (k * Fintype.card α + k * (t + 1 - k)) := by
      rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ.filter fun x => rk x = k)
        (fun p hp => mem_filter.2 ⟨mem_univ _, by
          have h := (mem_filter.1 (mem_filter.1 hp).1).2
          dsimp only [rk] at h ⊢
          rwa [finrank_span_cons_eq, ite_eq_left (mem_filter.1 hp).2] at h⟩)]
      have hfib (x : Fin t → (α → ZMod 2)) (hx : rk x = k) :
          #(P1.filter fun p => p.2 = x) ≤ 2 ^ k := by
        let U := Submodule.span (ZMod 2) (Set.range x)
        have hsub : (P1.filter fun p => p.2 = x).image Prod.fst ⊆ univ.filter fun v => v ∈ U := by
          intro v hv
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
          have hpx : p.2 = x := (mem_filter.1 hp).2
          have hp1 := (mem_filter.1 (mem_filter.1 hp).1).2
          exact mem_filter.2 ⟨mem_univ _, by rwa [hpx] at hp1⟩
        calc #(P1.filter fun p => p.2 = x)
            = #((P1.filter fun p => p.2 = x).image Prod.fst) := card_filter_snd_eq_image_fst P1 x
          _ ≤ Fintype.card U := (card_le_card hsub).trans_eq
              (by simpa using (Fintype.card_subtype (fun v => v ∈ U)).symm)
          _ = 2 ^ k := by
              rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := U), ZMod.card]
              exact congrArg (2 ^ ·) hx
      have hsum1 : _ ≤ (t.choose k * 2 ^ (k * Fintype.card α + k * (t - k))) * 2 ^ k :=
        ((sum_le_sum fun x hx => hfib x (mem_filter.1 hx).2).trans_eq
          (by rw [sum_const, smul_eq_mul])).trans (Nat.mul_le_mul_right _ (ih k))
      rcases le_or_gt k t with hkt | hkt
      · exact hsum1.trans_eq (by
          rw [mul_assoc, ← pow_add, show t + 1 - k = (t - k) + 1 by omega, Nat.mul_add, mul_one]
          congr 2
          ring)
      · simpa only [Nat.choose_eq_zero_of_lt hkt, zero_mul] using hsum1
    cases k with
    | zero =>
      have hP2 : P2 = ∅ := eq_empty_iff_forall_notMem.2 fun p hp => by
        have h := (mem_filter.1 (mem_filter.1 hp).1).2
        dsimp only [rk] at h
        rw [finrank_span_cons_eq, ite_eq_right (mem_filter.1 hp).2] at h
        omega
      rw [hP_split, hP2, card_empty, add_zero]
      simpa using hP1
    | succ k' =>
      have hP2 : #P2 ≤ t.choose k' * 2 ^ ((k' + 1) * Fintype.card α + (k' + 1) * (t - k')) := by
        rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ.filter fun x => rk x = k')
          (fun p hp => mem_filter.2 ⟨mem_univ _, by
            have h := (mem_filter.1 (mem_filter.1 hp).1).2
            dsimp only [rk] at h ⊢
            rw [finrank_span_cons_eq, ite_eq_right (mem_filter.1 hp).2] at h
            omega⟩)]
        have hsum2 : _ ≤ (t.choose k' * 2 ^ (k' * Fintype.card α + k' * (t - k'))) *
            2 ^ Fintype.card α :=
          ((sum_le_sum fun x _ =>
            ((card_filter_snd_eq_image_fst P2 x).trans_le (card_le_univ _)).trans_eq
              (by rw [Fintype.card_fun, ZMod.card])).trans_eq
            (by rw [sum_const, smul_eq_mul])).trans (Nat.mul_le_mul_right _ (ih k'))
        rw [mul_assoc, ← pow_add] at hsum2
        exact hsum2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
          (by have := Nat.mul_le_mul_right (t - k') (Nat.le_succ k'); linarith)))
      rw [hP_split, Nat.choose_succ_succ, Nat.add_mul, Nat.add_sub_add_right]
      exact (Nat.add_le_add (by simpa only [Nat.add_sub_add_right] using hP1) hP2).trans_eq
        (add_comm _ _)

private theorem sumset_card_ge_half_mul {a t D k : ℕ} {I Jy : Finset (Fin a)}
    (hI : #I = k) (hkt : k ≤ t) (htD : t * D ≤ #Jy)
    (hD : ∀ Δ : ℕ, 1 ≤ Δ → Δ < a → diffMult Jy Δ ≤ D) :
    k * #Jy / 2 ≤ #(I.biUnion fun i => Jy.image fun j => idxSum i j) := by
  have hge := card_sumset_ge (I := I) (Jy := Jy) hD
  rw [hI] at hge
  have hq : k * (k - 1) / 2 * D * 2 ≤ k * #Jy := by
    calc k * (k - 1) / 2 * D * 2 = (k * (k - 1) / 2 * 2) * D := by ring
      _ ≤ (k * k) * D := Nat.mul_le_mul_right D ((Nat.div_mul_le_self _ 2).trans
          (Nat.mul_le_mul_left k (Nat.sub_le k 1)))
      _ = k * (k * D) := by ring
      _ ≤ k * #Jy := Nat.mul_le_mul_left k ((Nat.mul_le_mul_right D hkt).trans htD)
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
  let Fx := freeX ρ
  let Fy := freeY ρ
  obtain ⟨w, piv, hw_mem, hpiv_inj, hw_one, hw_zero⟩ :=
    exists_distinct_max_basis k (Submodule.span (ZMod 2) (Set.range x)) hdim
  let I : Finset (Fin a) := univ.image fun u : Fin k => (piv u).val
  have hI_card : #I = k := by
    rw [card_image_of_injective _ (fun _ _ h => hpiv_inj (Subtype.ext h)), card_univ,
      Fintype.card_fin]
  have hsumset := sumset_card_ge_half_mul hI_card hkt htD hD
  have hsub_z : (univ.filter fun z : BitString (2 * a) =>
      ∀ (u : Fin t) (j : Fy), ∑ i : Fx, toeplitzSub ρ z i j * x u i = 0) ⊆
      (univ.filter fun z : BitString (2 * a) =>
        ∀ (u : Fin k) (j : Fy), ∑ i : Fx, toeplitzSub ρ z i j * w u i = 0) := by
    intro z hz
    refine mem_filter.2 ⟨mem_univ _, fun u j => ?_⟩
    let φ : (Fx → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => ∑ i : Fx, toeplitzSub ρ z i j * v i
        map_add' := fun _ _ => by simp_rw [Pi.add_apply, mul_add, sum_add_distrib]
        map_smul' := fun _ _ => by
          sum_ring [Pi.smul_apply, RingHom.id_apply] }
    have hker : Submodule.span (ZMod 2) (Set.range x) ≤ LinearMap.ker φ :=
      Submodule.span_le.2 fun _ ⟨u', hu'⟩ => hu' ▸ (mem_filter.1 hz).2 u' j
    exact hker (hw_mem u)
  exact ((card_le_card hsub_z).trans (card_z_vanish_le w piv hw_one hw_zero)).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left hsumset (2 * a)))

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
      ∑ x : Fin t → (Fx → ZMod 2),
        #(univ.filter fun z : BitString (2 * a) =>
          ∀ (u : Fin t) (j : Fy), ∑ i : Fx, toeplitzSub ρ z i j * x u i = 0) := by
    have hpow (z : BitString (2 * a)) : (kerCard (toeplitzSub ρ z)) ^ t =
        #(univ.filter fun x : Fin t → (Fx → ZMod 2) =>
          ∀ (u : Fin t) (j : Fy), ∑ i : Fx, toeplitzSub ρ z i j * x u i = 0) := by
      have heq : (univ.filter fun x : Fin t → (Fx → ZMod 2) =>
          ∀ (u : Fin t) (j : Fy), ∑ i : Fx, toeplitzSub ρ z i j * x u i = 0) =
          Fintype.piFinset (fun _ : Fin t => univ.filter fun v : Fx → ZMod 2 =>
            ∀ j : Fy, ∑ i : Fx, toeplitzSub ρ z i j * v i = 0) := by
        ext x
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      rfl
    simp_rw [hpow, Finset.card_filter]
    exact Finset.sum_comm
  have hgroup : (∑ z : BitString (2 * a), (kerCard (toeplitzSub ρ z)) ^ t) =
      ∑ k ∈ range (t + 1),
        ∑ x ∈ univ.filter (fun x : Fin t → (Fx → ZMod 2) =>
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x)) = k),
          #(univ.filter fun z : BitString (2 * a) =>
            ∀ (u : Fin t) (j : Fy), ∑ i : Fx, toeplitzSub ρ z i j * x u i = 0) := by
    rw [hdouble]
    exact (Finset.sum_fiberwise_of_maps_to (g := fun x : Fin t → (Fx → ZMod 2) =>
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x))) (t := range (t + 1))
      (fun x _ => mem_range.2 (Nat.lt_succ_of_le (finrank_span_range_le x))) _).symm
  have hlhs_eq :
      (∑ z : BitString (2 * a), ((kerCard (toeplitzSub ρ z) : ℝ) / (2 : ℝ) ^ #Fx) ^ t) /
        (2 : ℝ) ^ (2 * a) =
      ((∑ z : BitString (2 * a), (kerCard (toeplitzSub ρ z)) ^ t : ℕ) : ℝ) /
        (2 : ℝ) ^ (2 * a + t * #Fx) := by
    simp_rw [div_pow, ← Finset.sum_div, div_div, mul_comm (((2 : ℝ) ^ #Fx) ^ t),
      ← pow_mul, mul_comm #Fx t, ← pow_add]
    push_cast
    rfl
  rw [hlhs_eq, hgroup, Nat.cast_sum, Finset.sum_div]
  refine (sum_le_sum fun k hk => ?_).trans_eq (by
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])
  have hkt : k ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hch_le : t.choose k ≤ 2 ^ t :=
    (single_le_sum (f := t.choose) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (Nat.lt_succ_of_le hkt))).trans (Nat.sum_range_choose t).le
  have hinner :
      (∑ x ∈ univ.filter (fun x : Fin t → (Fx → ZMod 2) =>
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x)) = k),
        #(univ.filter fun z : BitString (2 * a) =>
          ∀ (u : Fin t) (j : Fy), ∑ i : Fx, toeplitzSub ρ z i j * x u i = 0)) ≤
      2 ^ (t + (k * #Fx + k * (t - k)) + (2 * a - k * #Fy / 2)) := by
    calc _ ≤ #(univ.filter fun x : Fin t → (Fx → ZMod 2) =>
            Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x)) = k) *
            2 ^ (2 * a - k * #Fy / 2) := by
          simpa only [sum_const, smul_eq_mul] using
            sum_le_sum fun x hx => card_z_vanish_tuple_le hkt htD hD x (mem_filter.1 hx).2
      _ ≤ (t.choose k * 2 ^ (k * #Fx + k * (t - k))) * 2 ^ (2 * a - k * #Fy / 2) :=
          Nat.mul_le_mul_right _
            (by simpa only [Fintype.card_coe] using card_tuples_finrank_eq_le (α := Fx) t k)
      _ ≤ (2 ^ t * 2 ^ (k * #Fx + k * (t - k))) * 2 ^ (2 * a - k * #Fy / 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch_le)
      _ = 2 ^ (t + (k * #Fx + k * (t - k)) + (2 * a - k * #Fy / 2)) := by rw [← pow_add, ← pow_add]
  have hhalf : k * #Fy / 2 ≤ 2 * a := by
    have hFx_le : #Fx ≤ a := (card_le_univ Fx).trans (by rw [Fintype.card_fin])
    obtain ⟨I, -, hI⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin a))) (n := k)
      (by rw [card_univ, Fintype.card_fin]; dsimp only [Fx] at hFx_le; omega)
    exact (sumset_card_ge_half_mul hI hkt htD hD).trans
      ((card_le_univ _).trans (by rw [Fintype.card_fin]))
  have hexp :
      ((t + (k * #Fx + k * (t - k)) + (2 * a - k * #Fy / 2) : ℕ) : ℝ) -
        ((2 * a + t * #Fx : ℕ) : ℝ) ≤ -((3 * (t : ℝ) * (r : ℝ)) / 8) := by
    have hdiv_nat : k * #Fy ≤ 2 * (k * #Fy / 2) + 1 := by omega
    have h1 : ((t : ℝ) - (k : ℝ)) * (3 * (r : ℝ) / 4) ≤
        ((t : ℝ) - (k : ℝ)) * ((#Fx : ℝ) - (k : ℝ)) :=
      mul_le_mul_of_nonneg_left (by cast_linarith) (by cast_linarith)
    have h2 : (k : ℝ) * (r : ℝ) ≤ (k : ℝ) * (#Fy : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hry) (Nat.cast_nonneg k)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hhalf, Nat.cast_sub hkt]
    cast_nlinarith
  calc ((∑ x ∈ _, _ : ℕ) : ℝ) / (2 : ℝ) ^ (2 * a + t * #Fx)
      ≤ (2 : ℝ) ^ (t + (k * #Fx + k * (t - k)) + (2 * a - k * #Fy / 2)) /
          (2 : ℝ) ^ (2 * a + t * #Fx) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hinner) (by positivity)
    _ = (2 : ℝ) ^ (((t + (k * #Fx + k * (t - k)) + (2 * a - k * #Fy / 2) : ℕ) : ℝ) -
          ((2 * a + t * #Fx : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub two_pos]
    _ ≤ (2 : ℝ) ^ (-((3 * (t : ℝ) * (r : ℝ)) / 8)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp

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
  constructor
  · rintro ⟨l', hl', hxl'⟩
    obtain ⟨l, hlc, hlmap⟩ := List.mem_filterMap.1 hl'
    by_cases hlfree : l.1 ∈ ρ.free
    · simp only [hlfree, ↓reduceDIte, Option.some.injEq] at hlmap
      subst hlmap
      exact ⟨l, hlc, by simpa only [Equiv.apply_symm_apply] using hxl'⟩
    · simp [hlfree] at hlmap
  · rintro ⟨l, hlc, hxl⟩
    have hlfree : l.1 ∈ ρ.free :=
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
  have h1 := card_bad_z_le_kerCard_moment (t := t) (γ := (2 : ℝ) ^ (-((r : ℝ) / 8))) ρ f hf
    (Real.rpow_pos_of_pos two_pos _)
  have h2 := expect_kerCard_pow_le hrx hry hr16 ht ht4 htD hD
  have hγpow : 1 / ((2 : ℝ) ^ (-((r : ℝ) / 8))) ^ (2 * t) =
      (2 : ℝ) ^ ((t : ℝ) * (r : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, one_div, ← Real.rpow_neg two_pos.le]
    congr 1
    push_cast
    ring
  calc (#(univ.filter fun z : BitString (2 * a) =>
          (2 : ℝ) ^ (-((r : ℝ) / 8)) ≤ |trilinearCorr ρ z f|) : ℝ) / (2 : ℝ) ^ (2 * a)
      ≤ (1 / ((2 : ℝ) ^ (-((r : ℝ) / 8))) ^ (2 * t)) *
          (((t : ℝ) + 1) * (2 : ℝ) ^ (-((3 * (t : ℝ) * (r : ℝ)) / 8))) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = ((t : ℝ) + 1) * ((2 : ℝ) ^ ((t : ℝ) * (r : ℝ) / 4) *
          (2 : ℝ) ^ (-((3 * (t : ℝ) * (r : ℝ)) / 8))) := by
        rw [hγpow]
        ring
    _ = ((t : ℝ) + 1) * (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) := by
        rw [← Real.rpow_add two_pos]
        congr 2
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
    have hm2r : 2 * r ≤ #ρ.free := card_free_eq_add_freeX_freeY ρ ▸ by omega
    have hmL : 2 * r ≤ mFree * L :=
      hm2r.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)))
    have ht3 : t ≤ 3 := by omega
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (mFree * L) * (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) := by
      rw [← Real.rpow_natCast (2 : ℝ) (mFree * L), ← Real.rpow_add two_pos]
      exact Real.one_le_rpow one_le_two (by cast_nlinarith [Nat.cast_nonneg (α := ℝ) r])
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, div_self (by positivity), mul_assoc, mul_comm ((t : ℝ) + 1), ← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hpow (by linarith [Nat.cast_nonneg (α := ℝ) t])
  obtain ⟨ht, hr16⟩ := hcond
  let eF : Fin mFree ≃ ρ.free := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let liftInd (K : Finset (BitString mFree)) (w : BitString (2 * a)) : ℝ :=
    if (fun j : Fin mFree => w (eF j).val) ∈ K then 1 else 0
  let γ : ℝ := (2 : ℝ) ^ (-((r : ℝ) / 8))
  let badFor (seq : Fin L → BitString mFree) : Finset (BitString (2 * a)) :=
    univ.filter fun z => γ ≤ |trilinearCorr ρ z (liftInd (widthClosure b (univ.image seq)))|
  let Bad : Finset (BitString (2 * a)) := (univ : Finset (Fin L → BitString mFree)).biUnion badFor
  refine ⟨Bad, ?_, fun z hz H hH => ?_⟩
  · have hcard_seq : (#(univ : Finset (Fin L → BitString mFree)) : ℝ) = (2 : ℝ) ^ (mFree * L) := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hbad_seq (seq : Fin L → BitString mFree) :
        (#(badFor seq) : ℝ) / (2 : ℝ) ^ (2 * a) ≤
          ((t : ℝ) + 1) * (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) :=
      card_bad_z_single_le ht hrx hry hr16 ht4 htD hD _ fun w => by
        dsimp only [liftInd]
        split_ifs <;> norm_num
    calc (#Bad : ℝ) / (2 : ℝ) ^ (2 * a)
        ≤ (∑ seq : Fin L → BitString mFree, (#(badFor seq) : ℝ) / (2 : ℝ) ^ (2 * a)) := by
          rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (by positivity)
      _ ≤ (2 : ℝ) ^ (mFree * L) * ((t : ℝ) + 1) * (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) := by
          simpa only [sum_const, nsmul_eq_mul, hcard_seq, mul_assoc] using
            sum_le_sum (s := (univ : Finset (Fin L → BitString mFree))) fun seq _ => hbad_seq seq
  · have hH'_width : ∀ c ∈ projectRestrictedCNF eF H, c.length ≤ b := fun c' hc' => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      exact (List.length_filterMap_le _ _).trans (CNF.length_le_of_mem_restrictBy hH _ hc)
    obtain ⟨R, A, hR, hA, hdisj, hcov⟩ :=
      exists_pointList_partition (C := 1000) (by norm_num) (projectRestrictedCNF eF H) hH'_width
    have hexp_ind (w : BitString (2 * a)) :
        cnfInd (H.restrictBy ρ) w = ∑ i : Fin R, liftInd (widthClosure b (A i)) w := by
      dsimp only [cnfInd, liftInd]
      rw [← eval_projectRestrictedCNF eF H w]
      by_cases he : (projectRestrictedCNF eF H).eval (fun j => w (eF j).val) = true
      · obtain ⟨i₀, hi₀⟩ := (hcov _).1 he
        rw [ite_eq_left he, Finset.sum_eq_single i₀]
        · exact (ite_eq_left hi₀).symm
        · exact fun i _ hne => ite_eq_right fun hi =>
            Finset.disjoint_left.1 (hdisj i₀ i hne.symm) hi₀ hi
        · exact fun hmem => absurd (mem_univ _) hmem
      · rw [ite_eq_right he]
        exact (Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => he ((hcov _).2 ⟨i, hi⟩)).symm
    have hpiece_le (i : Fin R) : |trilinearCorr ρ z (liftInd (widthClosure b (A i)))| ≤ γ := by
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (hA i).1
      let eA : Fin #(A i) ≃ A i := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
      let seq : Fin L → BitString mFree := fun j =>
        if hj : j.val < #(A i) then (eA ⟨j.val, hj⟩).val else a₀
      have himg_eq : univ.image seq = A i := by
        ext x
        simp only [mem_image, mem_univ, true_and, seq]
        refine ⟨fun ⟨j, hj⟩ => hj ▸ by
          split_ifs with h
          · exact (eA ⟨j.val, h⟩).property
          · exact ha₀,
          fun hx => ⟨⟨(eA.symm ⟨x, hx⟩).val, lt_of_lt_of_le (eA.symm ⟨x, hx⟩).isLt (hA i).2.1⟩,
            by simp only [dite_eq_left (eA.symm ⟨x, hx⟩).isLt, Fin.eta,
              Equiv.apply_symm_apply]⟩⟩
      have hnot : z ∉ badFor seq := fun h => hz (mem_biUnion.2 ⟨seq, mem_univ seq, h⟩)
      simp only [badFor, mem_filter, mem_univ, true_and, not_le, himg_eq] at hnot
      exact hnot.le
    have hR_mul_γ : (R : ℝ) * γ ≤ (2 : ℝ) ^ (-((r : ℝ) / 30)) := by
      have h8000 : ((8 * (1000 : ℕ) : ℝ) ^ (((1000 : ℕ) : ℝ)⁻¹)) ≤
          (2 : ℝ) ^ ((14 : ℝ) / 1000) := by
        refine (Real.rpow_le_rpow (by norm_num) (by norm_num :
          (8 * (1000 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ)) (by positivity)).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        norm_num
      have hR_bound : (R : ℝ) ≤ ((2 : ℝ) ^ ((14 : ℝ) / 1000)) ^ mFree :=
        (Nat.cast_le.2 hR).trans ((sum_choose_mul_two_pow_le (by norm_num)).trans
          (pow_le_pow_left₀ (by positivity) h8000 mFree))
      calc (R : ℝ) * γ
          ≤ (2 : ℝ) ^ ((14 : ℝ) / 1000 * (mFree : ℝ)) * (2 : ℝ) ^ (-((r : ℝ) / 8)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le] at hR_bound
            exact mul_le_mul_of_nonneg_right hR_bound (Real.rpow_pos_of_pos two_pos _).le
        _ ≤ (2 : ℝ) ^ (-((r : ℝ) / 30)) := by
            rw [← Real.rpow_add two_pos]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by cast_linarith)
    have hlin : trilinearCorr ρ z (cnfInd (H.restrictBy ρ)) =
        ∑ i : Fin R, trilinearCorr ρ z (liftInd (widthClosure b (A i))) := by
      sum_ring [trilinearCorr, hexp_ind]
    exact ((hlin ▸ abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hpiece_le i).trans
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))).trans hR_mul_γ

end Cslib.Circuits.Boolean.AC0ShortPointList
