/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lindsey's lemma and quadratic-form bounds over `ZMod p`

Additive characters `Cslib.ForMathlib.Matrix.zmodChar`, Lindsey's lemma over `ZMod p`
(`Cslib.ForMathlib.Matrix.sq_norm_sum_bilinear_zmod_mul_pow_rank_le`), and its consequences for
`quadFormZMod`: balanced-rectangle upper bounds
(`BalancedRectangle.card_mul_pow_blockRank_le_of_subset_quadFormZMod`) and Gauss-sum zero-set
lower bounds (`card_quadFormZMod_true_ge`).

## Main definitions

* `Cslib.ForMathlib.Matrix.zmodChar`: additive character `z ↦ exp (2πi · z.val / p)` on `ZMod p`.
* `Cslib.BranchingPrograms.quadFormZMod`: zero-set Boolean decision problem of `x ⬝ᵥ Q *ᵥ x = 0`.

## Main results

* `Cslib.ForMathlib.Matrix.sum_zmodChar`,
  `Cslib.ForMathlib.Matrix.sq_norm_sum_bilinear_zmod_mul_pow_rank_le`: character orthogonality and
  Lindsey's lemma over `ZMod p`.
* `Cslib.BranchingPrograms.BalancedRectangle.card_mul_pow_blockRank_le_of_subset_quadFormZMod`,
  `Cslib.BranchingPrograms.card_quadFormZMod_true_ge`: rectangle and zero-set bounds for quadratic
  forms over `ZMod p`.
-/

public section

namespace Cslib.ForMathlib.Matrix

open Finset _root_.Matrix

section ZModLindsey

variable {p : ℕ} {α β : Type*}

/-- Additive character `z ↦ exp (2πi · z.val / p)` on `ZMod p` for `p ≠ 0`, defined via Mathlib's
`AddChar.zmodChar` at `Complex.exp (2 * π * I / p)`. -/
noncomputable def zmodChar (p : ℕ) [NeZero p] (z : ZMod p) : ℂ :=
  AddChar.zmodChar p (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).pow_eq_one z

theorem zmodChar_eq_exp (p : ℕ) [NeZero p] (z : ZMod p) :
    zmodChar p z = Complex.exp (2 * Real.pi * Complex.I * (z.val : ℂ) / (p : ℂ)) := by
  rw [zmodChar, AddChar.zmodChar_apply, ← Complex.exp_natCast_mul]
  congr 1
  ring

theorem zmodChar_zero (p : ℕ) [NeZero p] : zmodChar p 0 = 1 := AddChar.map_zero_eq_one _

theorem zmodChar_add [NeZero p] (a b : ZMod p) :
    zmodChar p (a + b) = zmodChar p a * zmodChar p b := AddChar.map_add_eq_mul _ a b

theorem norm_zmodChar (p : ℕ) [NeZero p] (a : ZMod p) : ‖zmodChar p a‖ = 1 := by
  rw [zmodChar, AddChar.zmodChar_apply, norm_pow,
    (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).norm'_eq_one (NeZero.ne p), one_pow]

theorem zmodChar_neg [NeZero p] (a : ZMod p) :
    zmodChar p (-a) = starRingEnd ℂ (zmodChar p a) := by
  rw [zmodChar, AddChar.map_neg_eq_inv, ← zmodChar, Complex.inv_eq_conj (norm_zmodChar p a)]

theorem zmodChar_ne_one [NeZero p] {a : ZMod p} (ha : a ≠ 0) : zmodChar p a ≠ 1 :=
  ((AddChar.zmodChar_primitive_of_primitive_root p
    (Complex.isPrimitiveRoot_exp p (NeZero.ne p))).zmod_char_eq_one_iff p a).not.mpr ha

/-- Single-coordinate character orthogonality on `ZMod p`. -/
theorem sum_zmodChar [NeZero p] (c : ZMod p) :
    ∑ a : ZMod p, zmodChar p (a * c) = if c = 0 then (p : ℂ) else 0 := by
  simpa only [zmodChar, mul_comm _ c, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift c
      (AddChar.zmodChar_primitive_of_primitive_root p
        (Complex.isPrimitiveRoot_exp p (NeZero.ne p)))

private theorem sum_zmodChar_dotProduct [Fact p.Prime] [Fintype α] [DecidableEq α]
    (v : α → ZMod p) :
    ∑ u : α → ZMod p, zmodChar p (u ⬝ᵥ v) = if v = 0 then ((p : ℂ) ^ Fintype.card α) else 0 := by
  split_ifs with hv
  · subst hv
    simp [zmodChar_zero, ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    set S := ∑ u : α → ZMod p, zmodChar p (u ⬝ᵥ v)
    let δ : α → ZMod p := Pi.single i (1 : ZMod p)
    have hshift : zmodChar p (v i) * S = S := calc
      zmodChar p (v i) * S = ∑ u : α → ZMod p, zmodChar p ((u + δ) ⬝ᵥ v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← zmodChar_add, add_dotProduct, show δ ⬝ᵥ v = v i by simp [δ, single_dotProduct],
          add_comm]
      _ = S := Fintype.sum_equiv (Equiv.addRight δ) _ _ fun _ => rfl
    exact (mul_eq_zero.mp (by linear_combination hshift :
      (zmodChar p (v i) - 1) * S = 0)).resolve_left (sub_ne_zero.mpr (zmodChar_ne_one hi))

private theorem card_ker_mul_pow_rank_zmod [Fact p.Prime] [Fintype α] [Fintype β] [DecidableEq β]
    (B : Matrix α β (ZMod p)) :
    #{z : β → ZMod p | B *ᵥ z = 0} * p ^ B.rank = p ^ Fintype.card β := by
  let _ : Fintype (LinearMap.ker B.mulVecLin) := Fintype.ofFinite _
  have hker := LinearMap.card_filter_eq_card_ker B.mulVecLin ⟨0, map_zero _⟩
  rw [LinearMap.card_ker_eq_pow_sub_finrank, finrank_range_mulVecLin, ZMod.card,
    Module.finrank_fintype_fun_eq_card] at hker
  rw [show #{z : β → ZMod p | B *ᵥ z = 0} = p ^ (Fintype.card β - B.rank) from hker,
    ← pow_add, Nat.sub_add_cancel B.rank_le_card_width]

private theorem sum_sq_norm_bilinear_zmod_eq [Fact p.Prime] [Fintype α] [DecidableEq α]
    [Fintype β] (B : Matrix α β (ZMod p)) (V : Finset (β → ZMod p)) (h : (β → ZMod p) → ℂ) :
    ((∑ u : α → ZMod p, ‖∑ v ∈ V, h v * zmodChar p (u ⬝ᵥ B *ᵥ v)‖ ^ 2 : ℝ) : ℂ) =
      ∑ v ∈ V, ∑ v' ∈ V, h v * starRingEnd ℂ (h v') *
        (if B *ᵥ (v - v') = 0 then ((p : ℂ) ^ Fintype.card α) else 0) := by
  classical
  have hterm (u : α → ZMod p) :
      ((‖∑ v ∈ V, h v * zmodChar p (u ⬝ᵥ B *ᵥ v)‖ ^ 2 : ℝ) : ℂ) =
        ∑ v ∈ V, ∑ v' ∈ V, h v * starRingEnd ℂ (h v') * zmodChar p (u ⬝ᵥ B *ᵥ (v - v')) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_sum, map_mul]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
    rw [← zmodChar_neg, mulVec_sub, dotProduct_sub, sub_eq_add_neg, zmodChar_add]
    ring
  calc ((∑ u : α → ZMod p, ‖∑ v ∈ V, h v * zmodChar p (u ⬝ᵥ B *ᵥ v)‖ ^ 2 : ℝ) : ℂ)
      = ∑ u : α → ZMod p, ∑ v ∈ V, ∑ v' ∈ V,
          h v * starRingEnd ℂ (h v') * zmodChar p (u ⬝ᵥ B *ᵥ (v - v')) := by
        rw [Complex.ofReal_sum]
        exact Fintype.sum_congr _ _ hterm
    _ = ∑ v ∈ V, ∑ v' ∈ V, h v * starRingEnd ℂ (h v') *
          ∑ u : α → ZMod p, zmodChar p (u ⬝ᵥ B *ᵥ (v - v')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          rw [sum_zmodChar_dotProduct]

private theorem sum_sq_norm_bilinear_zmod_le [Fact p.Prime] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (B : Matrix α β (ZMod p)) (V : Finset (β → ZMod p)) (h : (β → ZMod p) → ℂ)
    (hh : ∀ v, ‖h v‖ ≤ 1) :
    (∑ u : α → ZMod p, ‖∑ v ∈ V, h v * zmodChar p (u ⬝ᵥ B *ᵥ v)‖ ^ 2) ≤
      (#V : ℝ) * (#{z : β → ZMod p | B *ᵥ z = 0} : ℝ) * (p : ℝ) ^ Fintype.card α := by
  classical
  rw [← Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Complex.norm_real,
    sum_sq_norm_bilinear_zmod_eq B V h]
  calc ‖∑ v ∈ V, ∑ v' ∈ V, h v * starRingEnd ℂ (h v') *
          (if B *ᵥ (v - v') = 0 then ((p : ℂ) ^ Fintype.card α) else 0)‖
      ≤ ∑ v ∈ V, ∑ v' ∈ V, ‖h v * starRingEnd ℂ (h v') *
          (if B *ᵥ (v - v') = 0 then ((p : ℂ) ^ Fintype.card α) else 0)‖ :=
        (norm_sum_le V _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le V _)
    _ ≤ ∑ v ∈ V, ∑ v' ∈ V, (if B *ᵥ v' = B *ᵥ v then (p : ℝ) ^ Fintype.card α else 0) :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun v' _ => by
          have heq : B *ᵥ (v - v') = 0 ↔ B *ᵥ v' = B *ᵥ v := by
            rw [mulVec_sub, sub_eq_zero, eq_comm]
          split_ifs with h1 h2 h2
          · rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow, Complex.norm_natCast]
            exact (mul_le_mul_of_nonneg_right
              ((mul_le_mul (hh v) (hh v') (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
              (by positivity)).trans_eq (one_mul _)
          · exact absurd (heq.mp h1) h2
          · exact absurd (heq.mpr h2) h1
          · rw [mul_zero, norm_zero]
    _ ≤ ∑ _v ∈ V, (#{z : β → ZMod p | B *ᵥ z = 0} : ℝ) * (p : ℝ) ^ Fintype.card α :=
        Finset.sum_le_sum fun v _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hfib : #{z : β → ZMod p | B *ᵥ z = B *ᵥ v} = #{z : β → ZMod p | B *ᵥ z = 0} :=
            AddMonoidHom.card_fiber_eq_of_mem_range B.mulVecLin ⟨v, rfl⟩ ⟨0, map_zero _⟩
          exact_mod_cast (card_le_card fun v' hv' =>
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv').2⟩).trans_eq hfib
    _ = (#V : ℝ) * (#{z : β → ZMod p | B *ᵥ z = 0} : ℝ) * (p : ℝ) ^ Fintype.card α := by
        simp [mul_assoc]

/-- **Lindsey's lemma over `ZMod p`** (`p` prime): for any matrix `B : Matrix α β (ZMod p)`, subsets
`U ⊆ (α → ZMod p)` and `V ⊆ (β → ZMod p)`, and unit-bounded complex weights `g, h`,
`‖∑ u ∈ U, ∑ v ∈ V, g u * h v * e(u ⬝ᵥ B *ᵥ v)‖ ^ 2 * p ^ B.rank ≤`
`|U| * |V| * p ^ |α| * p ^ |β|`. -/
theorem sq_norm_sum_bilinear_zmod_mul_pow_rank_le [Fact p.Prime] [Fintype α] [Fintype β]
    (B : Matrix α β (ZMod p)) (U : Finset (α → ZMod p)) (V : Finset (β → ZMod p))
    (g : (α → ZMod p) → ℂ) (h : (β → ZMod p) → ℂ)
    (hg : ∀ u, ‖g u‖ ≤ 1) (hh : ∀ v, ‖h v‖ ≤ 1) :
    ‖∑ u ∈ U, ∑ v ∈ V, g u * h v * zmodChar p (u ⬝ᵥ B *ᵥ v)‖ ^ 2 * (p : ℝ) ^ B.rank ≤
      (#U : ℝ) * (#V : ℝ) * (p : ℝ) ^ Fintype.card α * (p : ℝ) ^ Fintype.card β := by
  classical
  let H : (α → ZMod p) → ℂ := fun u => ∑ v ∈ V, h v * zmodChar p (u ⬝ᵥ B *ᵥ v)
  have hrew : (∑ u ∈ U, ∑ v ∈ V, g u * h v * zmodChar p (u ⬝ᵥ B *ᵥ v)) = ∑ u ∈ U, g u * H u :=
    Finset.sum_congr rfl fun u _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have htri : ‖∑ u ∈ U, g u * H u‖ ≤ ∑ u ∈ U, ‖H u‖ :=
    (norm_sum_le U _).trans (Finset.sum_le_sum fun u _ => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hg u) (norm_nonneg _)).trans_eq (one_mul _))
  have hcs : (∑ u ∈ U, ‖H u‖) ^ 2 ≤ (#U : ℝ) * ∑ u ∈ U, ‖H u‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun u => ‖H u‖)
  have hstep1 : ‖∑ u ∈ U, g u * H u‖ ^ 2 ≤ (#U : ℝ) * ∑ u : α → ZMod p, ‖H u‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans <| hcs.trans <|
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ => sq_nonneg _)
        (Nat.cast_nonneg _)
  have hker_r :
      (#{z : β → ZMod p | B *ᵥ z = 0} : ℝ) * (p : ℝ) ^ B.rank = (p : ℝ) ^ Fintype.card β := by
    exact_mod_cast card_ker_mul_pow_rank_zmod B
  rw [hrew]
  calc ‖∑ u ∈ U, g u * H u‖ ^ 2 * (p : ℝ) ^ B.rank
      ≤ (#U : ℝ) * (#V : ℝ) * (p : ℝ) ^ Fintype.card α *
          ((#{z : β → ZMod p | B *ᵥ z = 0} : ℝ) * (p : ℝ) ^ B.rank) :=
        (mul_le_mul_of_nonneg_right
          (hstep1.trans (mul_le_mul_of_nonneg_left
            (sum_sq_norm_bilinear_zmod_le B V h hh) (Nat.cast_nonneg _)))
          (by positivity)).trans_eq (by ring)
    _ = (#U : ℝ) * (#V : ℝ) * (p : ℝ) ^ Fintype.card α * (p : ℝ) ^ Fintype.card β := by
        rw [hker_r]

end ZModLindsey

end Cslib.ForMathlib.Matrix

namespace Cslib.BranchingPrograms

open Finset Matrix
open Cslib.ForMathlib.Matrix (zmodChar zmodChar_zero zmodChar_add norm_zmodChar sum_zmodChar
  sq_norm_sum_bilinear_zmod_mul_pow_rank_le)
open scoped BigOperators

/-- Zero-set Boolean decision problem of a quadratic form `x ⬝ᵥ Q *ᵥ x = 0` over `ZMod p`. -/
@[expose]
def quadFormZMod {p m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod p)) (x : Fin m → ZMod p) : Bool :=
  decide (x ⬝ᵥ Q *ᵥ x = 0)

private def threeBlockGlue {α : Type*} {m : ℕ} (A B : Finset (Fin m)) [DecidablePred (· ∈ A)]
    [DecidablePred (· ∈ B)] (u : A → α) (w : B → α) (z : ↥(A ∪ B)ᶜ → α) : Fin m → α := fun i =>
  if hA : i ∈ A then u ⟨i, hA⟩
  else if hB : i ∈ B then w ⟨i, hB⟩
  else z ⟨i, mem_compl.mpr (by simp [hA, hB])⟩

@[local simp]
private theorem threeBlockGlue_left {α : Type*} {m : ℕ} (A B : Finset (Fin m))
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (u : A → α) (w : B → α) (z : ↥(A ∪ B)ᶜ → α) (i : A) :
    threeBlockGlue A B u w z i.val = u i := by simp [threeBlockGlue, i.property]

@[local simp]
private theorem threeBlockGlue_right {α : Type*} {m : ℕ} (A B : Finset (Fin m))
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] (hAB : Disjoint A B)
    (u : A → α) (w : B → α) (z : ↥(A ∪ B)ᶜ → α) (j : B) :
    threeBlockGlue A B u w z j.val = w j := by
  simp [threeBlockGlue, disjoint_right.mp hAB j.property, j.property]

@[local simp]
private theorem threeBlockGlue_compl {α : Type*} {m : ℕ} (A B : Finset (Fin m))
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (u : A → α) (w : B → α) (z : ↥(A ∪ B)ᶜ → α) (k : ↥(A ∪ B)ᶜ) :
    threeBlockGlue A B u w z k.val = z k := by
  have hk := mem_compl.mp k.property
  simp only [mem_union, not_or] at hk
  simp [threeBlockGlue, hk.1, hk.2]

private theorem quadFormZMod_three_block {p m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod p))
    (A B : Finset (Fin m)) [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hAB : Disjoint A B) (z : ↥(A ∪ B)ᶜ → ZMod p) :
    ∃ (qA : (A → ZMod p) → ZMod p) (qB : (B → ZMod p) → ZMod p), ∀ u w,
      threeBlockGlue A B u w z ⬝ᵥ Q *ᵥ threeBlockGlue A B u w z =
        qA u + qB w + u ⬝ᵥ ((Q + Qᵀ).submatrix Subtype.val Subtype.val) *ᵥ w := by
  refine ⟨fun u => (∑ i : A, ∑ i' : A, u i * Q i.val i'.val * u i') +
      ∑ i : A, ∑ k : ↥(A ∪ B)ᶜ, u i * (Q + Qᵀ) i.val k.val * z k,
    fun w => (∑ j : B, ∑ j' : B, w j * Q j.val j'.val * w j') +
      (∑ j : B, ∑ k : ↥(A ∪ B)ᶜ, w j * (Q + Qᵀ) j.val k.val * z k) +
      ∑ k : ↥(A ∪ B)ᶜ, ∑ k' : ↥(A ∪ B)ᶜ, z k * Q k.val k'.val * z k', fun u w => ?_⟩
  have hsplit (f : Fin m → ZMod p) :
      ∑ i : Fin m, f i = (∑ i : A, f i.val) + (∑ j : B, f j.val) + (∑ k : ↥(A ∪ B)ᶜ, f k.val) := by
    rw [Finset.sum_coe_sort A, Finset.sum_coe_sort B, Finset.sum_coe_sort (A ∪ B)ᶜ,
      ← Finset.sum_union hAB, ← Finset.sum_union disjoint_compl_right, union_compl]
  sum_ring [dotProduct, mulVec, hsplit, submatrix_apply, Matrix.add_apply, transpose_apply,
    threeBlockGlue_left, threeBlockGlue_right, threeBlockGlue_compl, hAB]

private def threeBlockSplitEquiv {α : Type*} {m : ℕ} (A B : Finset (Fin m))
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] (hAB : Disjoint A B) :
    (Fin m → α) ≃ (↥(A ∪ B)ᶜ → α) × (A → α) × (B → α) where
  toFun x := (fun k => x k.val, fun i => x i.val, fun j => x j.val)
  invFun t := threeBlockGlue A B t.2.1 t.2.2 t.1
  left_inv x := funext fun i => by
    dsimp only [threeBlockGlue]
    split_ifs <;> rfl
  right_inv := fun ⟨z, u, w⟩ =>
    Prod.ext (funext fun k => by simp)
      (Prod.ext (funext fun i => by simp) (funext fun j => by simp [hAB]))

private theorem sum_threeBlockSplit {α β : Type*} [Fintype α] [AddCommMonoid β] {m : ℕ}
    (A B : Finset (Fin m)) [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hAB : Disjoint A B) (f : (Fin m → α) → β) :
    ∑ x : Fin m → α, f x =
      ∑ z : ↥(A ∪ B)ᶜ → α, ∑ u : A → α, ∑ w : B → α, f (threeBlockGlue A B u w z) := by
  rw [← Equiv.sum_comp (threeBlockSplitEquiv A B hAB).symm f, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

private theorem card_compl_union_add {m : ℕ} {A B : Finset (Fin m)} (hAB : Disjoint A B) :
    #(A ∪ B)ᶜ + (#A + #B) = m := by
  have h1 := card_compl_add_card (A ∪ B)
  rwa [card_union_of_disjoint hAB, Fintype.card_fin] at h1

private theorem card_erase_zero_zmod_real {p : ℕ} [Fact p.Prime] :
    (((univ : Finset (ZMod p)).erase 0).card : ℝ) = (p : ℝ) - 1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
    Nat.cast_sub (Fact.out : p.Prime).one_le]
  simp

private theorem sq_norm_sum_zmodChar_quadForm_glue_le {p m : ℕ} [Fact p.Prime]
    (Q : Matrix (Fin m) (Fin m) (ZMod p)) (A B : Finset (Fin m)) [DecidablePred (· ∈ A)]
    [DecidablePred (· ∈ B)] (hAB : Disjoint A B) (z : ↥(A ∪ B)ᶜ → ZMod p)
    (U : Finset (A → ZMod p)) (V : Finset (B → ZMod p)) {a : ZMod p} (ha : a ≠ 0) :
    ‖∑ u ∈ U, ∑ w ∈ V,
      zmodChar p (a * (threeBlockGlue A B u w z ⬝ᵥ Q *ᵥ threeBlockGlue A B u w z))‖ ^ 2 *
        (p : ℝ) ^ ((Q + Qᵀ).submatrix (Subtype.val : A → Fin m) (Subtype.val : B → Fin m)).rank ≤
      (#U : ℝ) * (#V : ℝ) * (p : ℝ) ^ (#A + #B) := by
  classical
  set M : Matrix A B (ZMod p) := (Q + Qᵀ).submatrix Subtype.val Subtype.val
  obtain ⟨qA, qB, hq⟩ := quadFormZMod_three_block Q A B hAB z
  have hfactor :
      (∑ u ∈ U, ∑ w ∈ V,
        zmodChar p (a * (threeBlockGlue A B u w z ⬝ᵥ Q *ᵥ threeBlockGlue A B u w z))) =
      ∑ u ∈ U, ∑ w ∈ V,
        zmodChar p (a * qA u) * zmodChar p (a * qB w) *
          zmodChar p (u ⬝ᵥ (a • M) *ᵥ w) :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by
      rw [hq u w, mul_add, mul_add, zmodChar_add, zmodChar_add, smul_mulVec,
        dotProduct_smul, smul_eq_mul]
  rw [hfactor]
  have hL := sq_norm_sum_bilinear_zmod_mul_pow_rank_le (a • M) U V
    (fun u => zmodChar p (a * qA u)) (fun w => zmodChar p (a * qB w))
    (fun _ => (norm_zmodChar p _).le) (fun _ => (norm_zmodChar p _).le)
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero ha),
    Fintype.card_coe, Fintype.card_coe] at hL
  rw [pow_add]
  linarith

private theorem card_prod_mul_pow_le_of_erase_zero_char_bound {p : ℕ} [Fact p.Prime]
    {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (f : ZMod p → ℂ)
    (htotal : (p : ℂ) * (a : ℂ) * (b : ℂ) = (a : ℂ) * (b : ℂ) + ∑ x ∈ univ.erase 0, f x)
    (hbound : ∀ x ∈ univ.erase (0 : ZMod p), ‖f x‖ ^ 2 * r ≤ a * b * c) :
    a * b * r ≤ 4 * c := by
  classical
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have := (Fact.out : p.Prime).two_le
    cast_linarith
  have hdiff : ((p : ℝ) - 1) * a * b ≤ ∑ x ∈ (univ : Finset (ZMod p)).erase 0, ‖f x‖ := by
    have h1 : ((((p : ℝ) - 1) * a * b : ℝ) : ℂ) = ∑ x ∈ univ.erase 0, f x := by
      push_cast
      linear_combination htotal
    rw [← Real.norm_of_nonneg (by positivity : 0 ≤ ((p : ℝ) - 1) * a * b), ← Complex.norm_real, h1]
    exact norm_sum_le _ _
  have hcs : (∑ x ∈ (univ : Finset (ZMod p)).erase 0, ‖f x‖) ^ 2 ≤
      ((p : ℝ) - 1) * ∑ x ∈ (univ : Finset (ZMod p)).erase 0, ‖f x‖ ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_erase_zero_zmod_real] using
      Finset.sum_mul_sq_le_sq_mul_sq ((univ : Finset (ZMod p)).erase 0)
        (fun _ => (1 : ℝ)) (fun x => ‖f x‖)
  have hsq : (((p : ℝ) - 1) * a * b) ^ 2 * r ≤ ((p : ℝ) - 1) ^ 2 * (a * b * c) :=
    (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hdiff 2).trans hcs) hr).trans <|
      by
        rw [mul_assoc, Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) hp_sub_pos.le).trans_eq <| by
          rw [Finset.sum_const, nsmul_eq_mul, card_erase_zero_zmod_real]
          ring
  have hcancel : (a * b) ^ 2 * r ≤ a * b * c :=
    le_of_mul_le_mul_left (by linarith [hsq]) (pow_pos hp_sub_pos 2)
  by_cases hab : a * b = 0
  · rw [hab, zero_mul]
    linarith
  · have := le_of_mul_le_mul_left (by linarith [hcancel] : a * b * (a * b * r) ≤ a * b * c)
      (lt_of_le_of_ne (by positivity) (Ne.symm hab))
    linarith

private theorem card_prod_mul_pow_rank_le_quadFormZMod {p m : ℕ} [Fact p.Prime]
    (Q : Matrix (Fin m) (Fin m) (ZMod p)) (A B : Finset (Fin m)) [DecidablePred (· ∈ A)]
    [DecidablePred (· ∈ B)] (hAB : Disjoint A B) (z : ↥(A ∪ B)ᶜ → ZMod p)
    (U : Finset (A → ZMod p)) (V : Finset (B → ZMod p))
    (hzero : ∀ u ∈ U, ∀ w ∈ V,
      threeBlockGlue A B u w z ⬝ᵥ Q *ᵥ threeBlockGlue A B u w z = 0) :
    (#U * #V) * p ^ ((Q + Qᵀ).submatrix (Subtype.val : A → Fin m)
      (Subtype.val : B → Fin m)).rank ≤ 4 * p ^ (#A + #B) := by
  classical
  let f (a : ZMod p) : ℂ := ∑ u ∈ U, ∑ w ∈ V,
    zmodChar p (a * (threeBlockGlue A B u w z ⬝ᵥ Q *ᵥ threeBlockGlue A B u w z))
  have hchar_total : ((p : ℂ) * ((#U : ℝ) : ℂ) * ((#V : ℝ) : ℂ)) =
      (((#U : ℝ) : ℂ) * ((#V : ℝ) : ℂ)) + ∑ a ∈ (univ : Finset (ZMod p)).erase 0, f a := by
    have hsum_all : ∑ a : ZMod p, f a = (p : ℂ) * (#U : ℂ) * (#V : ℂ) := by
      have h1 : ∑ a : ZMod p, f a = ∑ _a : ZMod p, ∑ _u ∈ U, ∑ _w ∈ V, (1 : ℂ) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun u hu =>
          Finset.sum_congr rfl fun w hw => by rw [hzero u hu w hw, mul_zero, zmodChar_zero]
      rw [h1]
      simp [ZMod.card]
      ring
    simp only [Complex.ofReal_natCast]
    rw [← hsum_all, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    congr 1
    simp [f, zmodChar_zero]
  exact_mod_cast card_prod_mul_pow_le_of_erase_zero_char_bound
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (by positivity) f hchar_total
    (fun a ha => sq_norm_sum_zmodChar_quadForm_glue_le Q A B hAB z U V (mem_erase.mp ha).1)

/-- **Balanced rectangle bound for quadratic forms over `ZMod p`**: if a balanced `s`-rectangle
`R : BalancedRectangle m (ZMod p) s` (`p` prime) is contained in `{x | quadFormZMod Q x = true}`,
then `R.toSet.ncard * p ^ ((Q + Qᵀ).blockRank R.left R.right) ≤ 4 * p ^ m`. -/
theorem BalancedRectangle.card_mul_pow_blockRank_le_of_subset_quadFormZMod
    {p m s : ℕ} [Fact p.Prime] (Q : Matrix (Fin m) (Fin m) (ZMod p))
    (R : BalancedRectangle m (ZMod p) s)
    (hsub : R.toSet ⊆ {x | quadFormZMod Q x = true}) :
    R.toSet.ncard *
      p ^ ((Q + Qᵀ).blockRank (↑R.left : Set (Fin m)) (↑R.right : Set (Fin m))) ≤ 4 * p ^ m := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  set A := R.left
  set B := R.right
  set C : Finset (Fin m) := (A ∪ B)ᶜ
  set M : Matrix A B (ZMod p) := (Q + Qᵀ).submatrix Subtype.val Subtype.val
  have hrank : M.rank = (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)) :=
    ((Q + Qᵀ).blockRank_eq_rank (↑A : Set (Fin m)) (↑B : Set (Fin m))).symm
  let Uz (z : C → ZMod p) : Finset (A → ZMod p) :=
    univ.filter fun u => R.predLeft (threeBlockGlue A B u 0 z)
  let Vz (z : C → ZMod p) : Finset (B → ZMod p) :=
    univ.filter fun w => R.predRight (threeBlockGlue A B 0 w z)
  have hmem_iff (z : C → ZMod p) (u : A → ZMod p) (w : B → ZMod p) :
      threeBlockGlue A B u w z ∈ R.toSet ↔ u ∈ Uz z ∧ w ∈ Vz z := by
    simp only [BalancedRectangle.toSet, Set.mem_ofPred_eq, Uz, Vz, mem_filter, mem_univ, true_and]
    refine and_congr (R.indepLeft _ _ fun i hi => ?_) (R.indepRight _ _ fun i hi => ?_)
    · by_cases hA : i ∈ A <;> simp [threeBlockGlue, hA, show i ∉ B from hi]
    · simp [threeBlockGlue, show i ∉ A from hi]
  have hcard_R : R.toSet.toFinset.card = ∑ z : C → ZMod p, (Uz z).card * (Vz z).card := by
    rw [show R.toSet.toFinset.card = ∑ x : Fin m → ZMod p, if x ∈ R.toSet then 1 else 0 by
      simp only [Finset.sum_boole, Nat.cast_id, ← Set.mem_toFinset, Finset.filter_mem_eq_inter,
        Finset.univ_inter],
      sum_threeBlockSplit A B R.disjoint]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hmem_iff, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  have hslice (z : C → ZMod p) : (Uz z).card * (Vz z).card * p ^ M.rank ≤ 4 * p ^ (#A + #B) :=
    card_prod_mul_pow_rank_le_quadFormZMod Q A B R.disjoint z (Uz z) (Vz z) fun u hu w hw => by
      have hq := hsub ((hmem_iff z u w).mpr ⟨hu, hw⟩)
      simp only [Set.mem_ofPred_eq, quadFormZMod, decide_eq_true_eq] at hq
      exact hq
  rw [← hrank, hcard_R, Finset.sum_mul]
  calc ∑ z : C → ZMod p, (Uz z).card * (Vz z).card * p ^ M.rank
      ≤ ∑ _z : C → ZMod p, 4 * p ^ (#A + #B) := Finset.sum_le_sum fun z _ => hslice z
    _ = 4 * p ^ (#C + (#A + #B)) := by
        simp [Fintype.card_pi, ZMod.card, pow_add]
        ring
    _ = 4 * p ^ m := by rw [card_compl_union_add R.disjoint]

private theorem norm_gaussSum_quadFormZMod_le {p m : ℕ} [Fact p.Prime]
    (Q : Matrix (Fin m) (Fin m) (ZMod p)) (A B : Finset (Fin m)) (hAB : Disjoint A B)
    (hM_rank : 4 ≤ ((Q + Qᵀ).submatrix (Subtype.val : A → Fin m) (Subtype.val : B → Fin m)).rank)
    {a : ZMod p} (ha : a ≠ 0) :
    ‖∑ x : Fin m → ZMod p, zmodChar p (a * (x ⬝ᵥ Q *ᵥ x))‖ ≤ (p : ℝ) ^ (m - 2) := by
  classical
  set C : Finset (Fin m) := (A ∪ B)ᶜ
  set M : Matrix A B (ZMod p) := (Q + Qᵀ).submatrix Subtype.val Subtype.val
  have hcardC : #C + (#A + #B) = m := card_compl_union_add hAB
  have hAB_ge4 : 4 ≤ #A + #B := by
    have hA_ge : M.rank ≤ #A := by simpa using M.rank_le_card_height
    omega
  have hslice_le (z : C → ZMod p) :
      ‖∑ u : A → ZMod p, ∑ w : B → ZMod p,
        zmodChar p (a * (threeBlockGlue A B u w z ⬝ᵥ Q *ᵥ threeBlockGlue A B u w z))‖ ≤
        (p : ℝ) ^ (#A + #B - 2) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
    have hpow_eq : ((p : ℝ) ^ (#A + #B - 2)) ^ 2 * (p : ℝ) ^ 4 =
        (p : ℝ) ^ #A * (p : ℝ) ^ #B * (p : ℝ) ^ (#A + #B) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    have hsq_bound := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp1 hM_rank)
      (sq_nonneg _)).trans <| by
        simpa [Fintype.card_pi, ZMod.card, ← hpow_eq] using
          sq_norm_sum_zmodChar_quadForm_glue_le Q A B hAB z univ univ ha
    have hpos4 : (0 : ℝ) < (p : ℝ) ^ 4 := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos 4
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (le_of_mul_le_mul_right hsq_bound hpos4)
  rw [sum_threeBlockSplit A B hAB]
  calc ‖∑ z : C → ZMod p, ∑ u : A → ZMod p, ∑ w : B → ZMod p,
          zmodChar p (a * (threeBlockGlue A B u w z ⬝ᵥ Q *ᵥ threeBlockGlue A B u w z))‖
      ≤ ∑ z : C → ZMod p, (p : ℝ) ^ (#A + #B - 2) :=
        (norm_sum_le univ _).trans (Finset.sum_le_sum fun z _ => hslice_le z)
    _ = (p : ℝ) ^ (#C + (#A + #B - 2)) := by simp [Fintype.card_pi, ZMod.card, pow_add]
    _ = (p : ℝ) ^ (m - 2) := by
        congr 1
        omega

/-- Lower bound on the zero-set size of a quadratic form over `ZMod p` (`p` prime): if `Q + Qᵀ` has
a disjoint block `(A, B)` of rank at least `4`, then
`p ^ (m - 1) ≤ 2 * #{x | quadFormZMod Q x = true}`. -/
theorem card_quadFormZMod_true_ge {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (Q : Matrix (Fin m) (Fin m) (ZMod p)) (A B : Finset (Fin m)) (hAB : Disjoint A B)
    (hrank : 4 ≤ (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m))) :
    p ^ (m - 1) ≤ 2 * #{x : Fin m → ZMod p | quadFormZMod Q x = true} := by
  classical
  set M : Matrix A B (ZMod p) := (Q + Qᵀ).submatrix Subtype.val Subtype.val
  have hM_rank : 4 ≤ M.rank :=
    ((Q + Qᵀ).blockRank_eq_rank (↑A : Set (Fin m)) (↑B : Set (Fin m))).symm ▸ hrank
  have hm_ge4 : 4 ≤ m :=
    hM_rank.trans ((by simpa using M.rank_le_card_height : M.rank ≤ #A).trans
      (by simpa using card_le_univ A))
  set errSum : ℂ := ∑ a ∈ (univ : Finset (ZMod p)).erase 0,
    ∑ x : Fin m → ZMod p, zmodChar p (a * (x ⬝ᵥ Q *ᵥ x))
  have hchar_count :
      ((p : ℂ) * (#{x : Fin m → ZMod p | quadFormZMod Q x = true} : ℂ)) =
        (p : ℂ) ^ m + errSum := by
    have h1 : ∑ x : Fin m → ZMod p, ∑ a : ZMod p, zmodChar p (a * (x ⬝ᵥ Q *ᵥ x)) =
        (p : ℂ) * (#{x : Fin m → ZMod p | quadFormZMod Q x = true} : ℂ) := by
      simp_rw [sum_zmodChar]
      simp only [quadFormZMod, decide_eq_true_eq, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_comm]
    rw [← h1, Finset.sum_comm, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    congr 1
    simp [zmodChar_zero, Fintype.card_pi, ZMod.card]
  have herr : ‖errSum‖ ≤ ((p : ℝ) - 1) * (p : ℝ) ^ (m - 2) :=
    (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun a ha =>
        norm_gaussSum_quadFormZMod_le Q A B hAB hM_rank (mem_erase.mp ha).1).trans_eq <| by
          rw [Finset.sum_const, nsmul_eq_mul, card_erase_zero_zmod_real]
  have hre : ((p : ℝ) * (#{x : Fin m → ZMod p | quadFormZMod Q x = true} : ℝ)) =
      (p : ℝ) ^ m + errSum.re := by
    have hpow_re : (((p : ℂ) ^ m).re) = (p : ℝ) ^ m := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa [hpow_re] using congrArg Complex.re hchar_count
  have hre_ge : -(((p : ℝ) - 1) * (p : ℝ) ^ (m - 2)) ≤ errSum.re := by
    linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans herr)]
  have hpow_m : (p : ℝ) ^ m = (p : ℝ) ^ 2 * (p : ℝ) ^ (m - 2) := by
    conv_lhs => rw [show m = 2 + (m - 2) by omega, pow_add]
  have hpow_m1 : (p : ℝ) * (p : ℝ) ^ (m - 1) = (p : ℝ) ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hfinal_r : (p : ℝ) ^ (m - 1) ≤
      2 * (#{x : Fin m → ZMod p | quadFormZMod Q x = true} : ℝ) := by
    have hp2 := (Fact.out : p.Prime).two_le
    have hscale : (p : ℝ) ^ 2 * (p : ℝ) ^ (m - 2) ≤
        2 * ((p : ℝ) ^ 2 - (p : ℝ) + 1) * (p : ℝ) ^ (m - 2) :=
      mul_le_mul_of_nonneg_right (by cast_nlinarith) (by positivity)
    exact le_of_mul_le_mul_left (by nlinarith [hre, hre_ge, hpow_m, hpow_m1, hscale])
      (by cast_linarith : (0 : ℝ) < (p : ℝ))
  exact_mod_cast hfinal_r

end Cslib.BranchingPrograms
