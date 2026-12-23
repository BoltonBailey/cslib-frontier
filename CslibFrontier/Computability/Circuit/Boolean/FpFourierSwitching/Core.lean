/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.Product
import CslibFrontier.Tactic.SumRing

/-!
# Fourier restriction identities and `p`-ary decision trees on `𝔽_p^n`

Building on the shared `ι → ZMod r` Fourier spectrum in
`CslibFrontier.Foundations.Analysis.Fourier.Product` (`zmodPiChar`, `fourierCoeff`, `freqSupp`,
`levelL1`, `fourierTail`, `fourierL1`), this module defines `p`-ary decision trees `FpTree p n`
and proves the Fourier restriction identities and decision-tree `L₁` bounds needed for the
Fourier-analytic switching lemma over `𝔽_p` [Tal2017], [LinialMansourNisan1993], [ODonnell2014].

## Main definitions

* `Cslib.Circuits.Boolean.FpFourierSwitching.FpTree`: `p`-ary decision tree with complex leaves.

## Main results

* `Cslib.Circuits.Boolean.FpFourierSwitching.avg_fpFourierTail_restrictFp`: exact `L₂` Fourier
  tail transfer under random restrictions.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpFourierCoeff_eval_eq_zero_of_depth_lt`: `p`-ary
  decision trees of depth `< k` have zero Fourier weight at degree `≥ k`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpFourierLevelL1_eval_le_choose`: Tal-style level-`k`
  `L₁` Fourier bound `C(d, k) (p - 1)^k` for `p`-ary decision trees of depth `d`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fp_fourier_switching_levelL1_of_pointwise`:
  Tal-style parametric level-`k` `L₁` Fourier switching reduction.

## References

* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [A. Tal, *Tight bounds on the Fourier spectrum of `AC⁰`*][Tal2017]
-/

public section

namespace Cslib.Circuits.Boolean.FpFourierSwitching

open Finset AddChar ComplexConjugate Cslib.Fourier

variable {p n : ℕ}

/-- `p`-ary decision tree over `Fin n → ZMod p` with complex leaves. -/
inductive FpTree (p n : ℕ) where
  | leaf (v : ℂ)
  | branch (i : Fin n) (c : ZMod p → FpTree p n)

/-- Evaluate `t : FpTree p n` on `x`. -/
@[expose] def FpTree.eval : FpTree p n → (Fin n → ZMod p) → ℂ
  | .leaf v, _ => v
  | .branch i c, x => (c (x i)).eval x

/-- Query depth of `t : FpTree p n`. -/
@[expose] def FpTree.depth [NeZero p] : FpTree p n → ℕ
  | .leaf _ => 0
  | .branch _ c => 1 + univ.sup fun a => (c a).depth

/-- Specialize coordinate `i` to value `a` throughout `t : FpTree p n`, eliminating queries to
coordinate `i` without increasing query depth. -/
@[expose] def FpTree.subst (i : Fin n) (a : ZMod p) : FpTree p n → FpTree p n
  | .leaf v => .leaf v
  | .branch j c => if j = i then (c a).subst i a else .branch j fun b => (c b).subst i a

/-- **Expected squared Fourier coefficient of a restriction**: averaging over the fixed
coordinates `z` kills cross-terms by character orthogonality. -/
theorem avg_fpFourierCoeff_piecewise_sq [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (J : Finset (Fin n)) (β : Fin n → ZMod p) :
    ((p : ℝ) ^ n)⁻¹ *
        ∑ z, ‖fourierCoeff (fun x => f (J.piecewise x z)) (zmodPiChar β)‖ ^ 2 =
      ∑ α : Fin n → ZMod p with J.piecewise α (0 : Fin n → ZMod p) = β,
        ‖fourierCoeff f (zmodPiChar α)‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', fourierCoeff_piecewise, map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]
  have hterm (α₁ α₂ z : Fin n → ZMod p) :
      fourierCoeff f (zmodPiChar α₁) * zmodPiChar (Jᶜ.piecewise α₁ 0) z *
        (conj (fourierCoeff f (zmodPiChar α₂)) * conj (zmodPiChar (Jᶜ.piecewise α₂ 0) z)) =
      fourierCoeff f (zmodPiChar α₁) * conj (fourierCoeff f (zmodPiChar α₂)) *
        zmodPiChar (Jᶜ.piecewise α₁ 0 - Jᶜ.piecewise α₂ 0) z := by
    rw [zmodPiChar_sub_left]
    ring
  refine sum_congr rfl fun α₁ hα₁ => ?_
  rw [sum_comm, mul_sum, sum_eq_single_of_mem α₁ hα₁]
  · simp_rw [hterm, sub_self, ← mul_sum, sum_zmodPiChar, ite_true,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
    field_simp [NeZero.ne p]
  · intro α₂ hα₂ hne
    have hdiff : Jᶜ.piecewise α₁ 0 - Jᶜ.piecewise α₂ 0 ≠ 0 :=
      sub_ne_zero.2 fun h => hne (funext fun i => by
        by_cases hi : i ∈ J
        · simpa [hi] using congrFun ((mem_filter.1 hα₂).2.trans (mem_filter.1 hα₁).2.symm) i
        · simpa [hi] using congrFun h.symm i)
    simp_rw [hterm, ← mul_sum, sum_zmodPiChar, ite_eq_right hdiff, mul_zero]

/-- **Restriction `L₂` Fourier tail transfer**: averaging the degree-`≥ s` Fourier tail of
`f|_{J, z}` over uniform `z : Fin n → ZMod p` equals the Fourier weight of `f` on frequencies
meeting `J` in at least `s` coordinates. -/
theorem avg_fpFourierTail_restrictFp [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (J : Finset (Fin n)) (s : ℕ) :
    ((p : ℝ) ^ n)⁻¹ * ∑ z, fourierTail (fun x => f (J.piecewise x z)) s =
      ∑ α with s ≤ #(freqSupp α ∩ J), ‖fourierCoeff f (zmodPiChar α)‖ ^ 2 := by
  simp only [fourierTail_eq_sum]
  rw [sum_comm, mul_sum]
  simp_rw [avg_fpFourierCoeff_piecewise_sq]
  trans ∑ β with s ≤ #(freqSupp β), ∑ α,
      if J.piecewise α 0 = β then ‖fourierCoeff f (zmodPiChar α)‖ ^ 2 else 0
  · exact sum_congr rfl fun _ _ => sum_filter _ _
  · rw [sum_comm, sum_filter]
    simp [sum_ite_eq, freqSupp_piecewise_zero]

/-- Averaging a restricted Fourier coefficient over `z` recovers `f̂(β)` when `supp β ⊆ J` and `0`
otherwise. -/
theorem avg_fpFourierCoeff_piecewise [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (J : Finset (Fin n)) (β : Fin n → ZMod p) :
    ((p : ℂ) ^ n)⁻¹ * ∑ z, fourierCoeff (fun x => f (J.piecewise x z)) (zmodPiChar β) =
      if freqSupp β ⊆ J then fourierCoeff f (zmodPiChar β) else 0 := by
  simp_rw [fourierCoeff_piecewise]
  rw [sum_comm, mul_sum]
  split_ifs with hβ
  · have hβ0 : ∀ i ∉ J, β i = 0 := fun i hi => by_contra fun h => hi (hβ (mem_freqSupp.2 h))
    rw [sum_eq_single_of_mem β]
    · rw [← mul_sum, sum_zmodPiChar,
        ite_eq_left (funext fun i => by by_cases hi : i ∈ J <;> simp [hi, hβ0]),
        Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
      field_simp [NeZero.ne p]
    · exact mem_filter.2 ⟨mem_univ _, funext fun i => by by_cases hi : i ∈ J <;> simp [hi, hβ0]⟩
    · intro α hα hne
      rw [← mul_sum, sum_zmodPiChar, ite_eq_right fun h0 => hne (funext fun i => by
        by_cases hi : i ∈ J
        · simpa [hi] using congrFun (mem_filter.1 hα).2 i
        · simpa [hi, hβ0 i hi] using congrFun h0 i), mul_zero, mul_zero]
  · exact sum_eq_zero fun α hα => (hβ fun i hi => by_contra fun hiJ =>
      (mem_freqSupp.1 hi) (by simpa [hiJ] using (congrFun (mem_filter.1 hα).2 i).symm)).elim

/-! ### `p`-ary decision trees and Fourier degree / `L₁` bounds -/

theorem FpTree.depth_subst_le [NeZero p] (t : FpTree p n) (i : Fin n) (a : ZMod p) :
    (t.subst i a).depth ≤ t.depth :=
  match t with
  | .leaf _ => le_rfl
  | .branch j c => by
    simp only [FpTree.subst]
    split_ifs with hji
    · exact (depth_subst_le (c a) i a).trans
        ((le_sup (f := fun b => (c b).depth) (mem_univ a)).trans (Nat.le_add_left _ _))
    · exact Nat.add_le_add_left (Finset.sup_mono_fun fun b _ => depth_subst_le (c b) i a) 1

theorem FpTree.eval_subst (t : FpTree p n) (i : Fin n) (a : ZMod p) (x : Fin n → ZMod p) :
    (t.subst i a).eval x = t.eval (Function.update x i a) :=
  match t with
  | .leaf _ => rfl
  | .branch j c => by
    simp only [FpTree.subst]
    split_ifs with hji
    · subst hji
      simp [FpTree.eval, eval_subst (c a)]
    · simp [FpTree.eval, Function.update_of_ne hji, eval_subst]

/-- Exact recurrence for Fourier coefficients of a `p`-ary branching node using coordinate
specialization. -/
theorem fpFourierCoeff_branch [NeZero p] (i : Fin n) (c : ZMod p → FpTree p n)
    (β : Fin n → ZMod p) :
    fourierCoeff (FpTree.branch i c).eval (zmodPiChar β) =
      (p : ℂ)⁻¹ * ∑ a : ZMod p, ZMod.stdAddChar (-(a * β i)) *
        fourierCoeff ((c a).subst i a).eval (zmodPiChar (Function.update β i 0)) := by
  let F : (Fin n → ZMod p) → ℂ := fun x => (FpTree.branch i c).eval x * conj (zmodPiChar β x)
  have h1 : ∑ a : ZMod p, ∑ y : Fin n → ZMod p, F (Function.update y i a) = (p : ℂ) * ∑ x, F x := by
    rw [← Fintype.sum_prod_type', Fintype.sum_equiv (Function.Involutive.toPerm
      (fun q : ZMod p × (Fin n → ZMod p) => (q.2 i, Function.update q.2 i q.1))
      fun ⟨_, _⟩ => by ext <;> simp)
      (fun q => F (Function.update q.2 i q.1)) (fun q => F q.2) fun _ => rfl, Fintype.sum_prod_type]
    simp [ZMod.card]
  have hχ (a : ZMod p) (y : Fin n → ZMod p) :
      conj (zmodPiChar β (Function.update y i a)) =
        ZMod.stdAddChar (-(a * β i)) * conj (zmodPiChar (Function.update β i 0) y) := by
    rw [← zmodPiChar_neg_left, ← zmodPiChar_neg_left, zmodPiChar_apply, zmodPiChar_apply,
      ← AddChar.map_add_eq_mul]
    congr 1
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
    simp only [Pi.neg_apply, Function.update_self, neg_zero, zero_mul, zero_add, neg_mul,
      mul_comm (β i) a]
    exact congrArg _ (sum_congr rfl fun j hj => by simp [Function.update_of_ne (mem_erase.1 hj).1])
  simp_rw [show ∀ a y, F (Function.update y i a) =
      ZMod.stdAddChar (-(a * β i)) *
        (((c a).subst i a).eval y * conj (zmodPiChar (Function.update β i 0) y)) from
    fun a y => by
      dsimp only [F, FpTree.eval]
      rw [Function.update_self, ← FpTree.eval_subst, hχ, mul_left_comm], ← mul_sum] at h1
  dsimp only [F] at h1
  rw [fourierCoeff_eq_inv_mul_sum,
    ← inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (NeZero.ne p)) (∑ x, _), ← h1]
  sum_ring [fourierCoeff_eq_inv_mul_sum]

/-- Substituting a branch value strictly decreases the depth of a branching `FpTree`. -/
theorem FpTree.depth_subst_lt_branch [NeZero p] (i : Fin n) (c : ZMod p → FpTree p n)
    (a : ZMod p) : ((c a).subst i a).depth < (FpTree.branch i c).depth := by
  have := FpTree.depth_subst_le (c a) i a
  have := le_sup (f := fun b => (c b).depth) (mem_univ a)
  simp only [FpTree.depth]
  omega

/-- **Low Fourier degree of `p`-ary decision trees**: a `p`-ary decision tree of depth `< |supp β|`
has zero Fourier coefficient at `β`. -/
theorem fpFourierCoeff_eval_eq_zero_of_depth_lt [NeZero p] :
    ∀ (t : FpTree p n) {β : Fin n → ZMod p}, t.depth < #(freqSupp β) →
      fourierCoeff t.eval (zmodPiChar β) = 0
  | .leaf v, β, hlt => by
    simp [FpTree.eval, fourierCoeff_const,
      show β ≠ 0 from fun h => by simp [h, FpTree.depth] at hlt]
  | .branch i c, β, hlt => by
    rw [fpFourierCoeff_branch]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_)
    have hcard : #(freqSupp β) - 1 ≤ #(freqSupp (Function.update β i 0)) :=
      (Finset.ext fun j => by by_cases hji : j = i <;> simp [hji] :
        freqSupp (Function.update β i 0) = (freqSupp β).erase i) ▸ card_sub_one_le_card_erase
    have := FpTree.depth_subst_lt_branch i c a
    exact fpFourierCoeff_eval_eq_zero_of_depth_lt _ (by omega)
termination_by t => t.depth
decreasing_by exact FpTree.depth_subst_lt_branch i c a

/-- Number of frequency vectors `α : Fin n → ZMod p` with `|supp α| = k` and `supp α ⊆ J`. -/
theorem card_freqSupp_eq_subset (p n k : ℕ) [NeZero p] (J : Finset (Fin n)) :
    #(univ.filter fun α : Fin n → ZMod p => #(freqSupp α) = k ∧ freqSupp α ⊆ J) =
      (#J).choose k * (p - 1) ^ k := by
  rw [show (univ.filter fun α : Fin n → ZMod p => #(freqSupp α) = k ∧ freqSupp α ⊆ J) =
      (J.powersetCard k).biUnion fun S => univ.filter fun α : Fin n → ZMod p => freqSupp α = S from
      Finset.ext fun _ => by simp [mem_powersetCard, and_comm],
    card_biUnion fun _ _ _ _ hST => disjoint_left.2 fun _ hS hT =>
      hST ((mem_filter.1 hS).2.symm.trans (mem_filter.1 hT).2),
    sum_congr rfl fun S hS => by rw [card_filter_freqSupp_eq (r := p) S, (mem_powersetCard.1 hS).2],
    sum_const, card_powersetCard, smul_eq_mul]

/-- Parametric level-`k` `L₁` Fourier switching reduction from pointwise restriction bounds. -/
theorem fp_fourier_switching_levelL1_of_pointwise {k : ℕ} [NeZero p]
    (f : (Fin n → ZMod p) → ℂ) (μ : Finset (Fin n) → ℝ) (hμ : ∀ J, 0 ≤ μ J)
    (bad : Finset (Fin n) → Finset (Fin n → ZMod p)) {γ δ : ℝ}
    (shB : ℝ) (badB : Finset (Fin n) → ℝ)
    (h_hit : ∀ α : Fin n → ZMod p, #(freqSupp α) = k → γ ≤ ∑ J with freqSupp α ⊆ J, μ J)
    (hpt : ∀ J z, levelL1 (f <| J.piecewise · z) k ≤
      shB + if z ∈ bad J then badB J else 0)
    (h_sw : ∑ J, μ J * (shB + (((p : ℝ) ^ n)⁻¹ * (#(bad J) : ℝ)) * badB J) ≤ δ) :
    γ * levelL1 f k ≤ δ := by
  have hp : (0 : ℝ) < (p : ℝ) ^ n :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))) _
  calc γ * levelL1 f k
      ≤ ∑ α with #(freqSupp α) = k,
          (∑ J with freqSupp α ⊆ J, μ J) * ‖fourierCoeff f (zmodPiChar α)‖ := by
        rw [levelL1_eq_sum, mul_sum]
        exact sum_le_sum fun α hα =>
          mul_le_mul_of_nonneg_right (h_hit α (mem_filter.1 hα).2) (norm_nonneg _)
    _ = ∑ J, μ J * ∑ α with #(freqSupp α) = k,
          if freqSupp α ⊆ J then ‖fourierCoeff f (zmodPiChar α)‖ else 0 := by
        trans ∑ α with #(freqSupp α) = k,
            ∑ J, if freqSupp α ⊆ J then μ J * ‖fourierCoeff f (zmodPiChar α)‖ else 0
        · exact sum_congr rfl fun _ _ => by simp_rw [sum_filter, sum_mul, ite_mul, zero_mul]
        · rw [sum_comm]
          simp_rw [mul_sum, mul_ite, mul_zero]
    _ ≤ ∑ J, μ J * (((p : ℝ) ^ n)⁻¹ * ∑ z, levelL1 (f <| J.piecewise · z) k) := by
        refine sum_le_sum fun J _ => mul_le_mul_of_nonneg_left ?_ (hμ J)
        simp_rw [levelL1_eq_sum]
        rw [sum_comm, mul_sum]
        refine sum_le_sum fun α _ => ?_
        split_ifs with hα
        · rw [← (avg_fpFourierCoeff_piecewise f J α).trans (ite_eq_left hα),
            norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        · positivity
    _ ≤ δ := (sum_le_sum fun J _ => mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (sum_le_sum fun z _ => hpt J z) (inv_nonneg.2 hp.le)).trans_eq (by
          simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, ZMod.card,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, sum_ite, filter_mem_eq_inter,
            univ_inter, mul_add]
          field_simp [hp.ne']
          ring)) (hμ J)).trans h_sw

/-- **Level-`k` `L₁` Fourier bound for `p`-ary decision trees**: generalizing Tal's Boolean
`C(d, k)` bound, any `p`-ary decision tree of depth `d` with `‖t.eval x‖ ≤ 1` satisfies
`L_{1,k}[t] ≤ C(d, k) (p - 1)^k`. -/
theorem fpFourierLevelL1_eval_le_choose [NeZero p] :
    ∀ (t : FpTree p n), (∀ x, ‖t.eval x‖ ≤ 1) → ∀ k : ℕ,
      levelL1 t.eval k ≤ (t.depth.choose k : ℝ) * ((p : ℝ) - 1) ^ k
  | .leaf v, hv, 0 => by simpa [FpTree.eval, FpTree.depth, levelL1_const] using hv 0
  | .leaf _, _, _ + 1 => by simp [FpTree.eval, FpTree.depth, levelL1_const]
  | .branch i c, hv, k => by
    have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 :=
      sub_nonneg.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p))
    let d := univ.sup fun a : ZMod p => (c a).depth
    let g (γ : Fin n → ZMod p) : ℝ :=
      (p : ℝ)⁻¹ * ∑ a, ‖fourierCoeff ((c a).subst i a).eval (zmodPiChar γ)‖
    have havg (m : ℕ) : ∑ γ with #(freqSupp γ) = m, g γ ≤
        (d.choose m : ℝ) * ((p : ℝ) - 1) ^ m :=
      (show ∑ γ with #(freqSupp γ) = m, g γ = (p : ℝ)⁻¹ * ∑ a, levelL1 ((c a).subst i a).eval m by
        dsimp only [g]
        sum_ring [levelL1_eq_sum]).trans_le <|
      (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
        (fpFourierLevelL1_eval_le_choose ((c a).subst i a) (fun x => by
          simpa [FpTree.eval, FpTree.eval_subst] using hv (Function.update x i a)) m).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.choose_le_choose m
          ((FpTree.depth_subst_le (c a) i a).trans
            (le_sup (f := fun b => (c b).depth) (mem_univ a))))) (by positivity)))
        (by positivity)).trans_eq (by
          rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul,
            inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (NeZero.ne p))])
    refine (levelL1_eq_sum (FpTree.branch i c).eval k ▸
      sum_le_sum (g := fun β => g (Function.update β i 0)) fun β _ => by
        rw [fpFourierCoeff_branch, norm_mul, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun a _ => by
          rw [norm_mul, show ‖(ZMod.stdAddChar (-(a * β i)) : ℂ)‖ = 1 from Circle.norm_coe _,
            one_mul])) (by positivity)).trans ?_
    rw [← sum_filter_add_sum_filter_not _ (fun β => β i = 0)]
    have h0 : ∑ β ∈ (univ.filter fun β => #(freqSupp β) = k).filter (· i = 0),
        g (Function.update β i 0) ≤ (d.choose k : ℝ) * ((p : ℝ) - 1) ^ k :=
      ((sum_congr rfl fun β hβ => by rw [← (mem_filter.1 hβ).2, Function.update_eq_self]).trans_le
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)).trans
        (havg k)
    cases k with
    | zero =>
      refine (add_le_add h0 (sum_eq_zero fun β hβ => ?_).le).trans (by simp [FpTree.depth])
      have ⟨hk, hne⟩ := mem_filter.1 hβ
      exact (notMem_empty i (card_eq_zero.1 (mem_filter.1 hk).2 ▸ mem_freqSupp.2 hne)).elim
    | succ k' =>
      rw [FpTree.depth, add_comm 1, Nat.choose_succ_succ, add_comm (d.choose k'), Nat.cast_add,
        add_mul, show (d.choose k' : ℝ) * ((p : ℝ) - 1) ^ (k' + 1) =
          ((p : ℝ) - 1) * ((d.choose k' : ℝ) * ((p : ℝ) - 1) ^ k') by ring]
      refine add_le_add h0 ?_
      rw [← sum_image (f := fun q : ZMod p × (Fin n → ZMod p) => g q.2)
        (g := fun β => (β i, Function.update β i 0)) fun _ _ _ _ h => by
          simpa using congrArg (fun q : ZMod p × (Fin n → ZMod p) => Function.update q.2 i q.1) h]
      refine ((sum_le_sum_of_subset_of_nonneg
        (t := (univ.erase 0) ×ˢ (univ.filter fun γ => #(freqSupp γ) = k'))
        (fun _ hq => by
          rcases mem_image.1 hq with ⟨β, hβ, rfl⟩
          have ⟨hk, hne⟩ := mem_filter.1 hβ
          simp [hne, show freqSupp (Function.update β i 0) = (freqSupp β).erase i from
            Finset.ext fun j => by by_cases hji : j = i <;> simp [hji],
            card_erase_of_mem (mem_freqSupp.2 hne), (mem_filter.1 hk).2])
        fun _ _ _ => by positivity).trans_eq ?_).trans (mul_le_mul_of_nonneg_left (havg k') hp1)
      simp only [sum_product, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
        nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne p)), Nat.cast_one]
termination_by t => t.depth
decreasing_by exact FpTree.depth_subst_lt_branch i c a

/-- **Total `L₁` Fourier bound for `p`-ary decision trees**: `L₁[t] ≤ p ^ t.depth`. -/
theorem fpFourierL1_eval_le_pow [NeZero p] (t : FpTree p n) (hv : ∀ x, ‖t.eval x‖ ≤ 1) :
    fourierL1 t.eval ≤ (p : ℝ) ^ t.depth := by
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 :=
    sub_nonneg.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p))
  rw [← sum_levelL1, Fintype.card_fin]
  refine (sum_le_sum fun k _ => fpFourierLevelL1_eval_le_choose t hv k).trans ?_
  rw [show (p : ℝ) ^ t.depth =
      ∑ k ∈ range (t.depth + 1), (t.depth.choose k : ℝ) * ((p : ℝ) - 1) ^ k
    from by simpa [mul_comm] using add_pow ((p : ℝ) - 1) (1 : ℝ) t.depth]
  rcases le_or_gt n t.depth with hnd | hdn
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hnd))
      fun _ _ _ => by positivity
  · exact (sum_subset (range_mono (Nat.succ_le_succ hdn.le)) fun k _ hk => by
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (by simpa [mem_range] using hk)),
        Nat.cast_zero, zero_mul]).ge

end Cslib.Circuits.Boolean.FpFourierSwitching
