/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared linear-algebra and slicing helpers for affine-subspace MCA and tensor codes

Provides reusable helpers shared across the dimension-independent affine-subspace MCA, list-decoding
puncturing induction, and 2D tensor-code soundness theorems:

* `card_proper_submodule_le`: every proper subspace of `F^m` has cardinality at most `|F|^(m - 1)`.
* `card_affine_roots_le_one`: nontrivial affine equation `a + t * b = 0` has at most one root.
* `affineEval_mem_of_mem`, `affineEvalSubmodule`, `mem_affineEvalSubmodule`,
  `mem_affineEvalSubmodule_empty_iff`, `isAffineCorrAgree_of_evalSubspace_top`: linear-algebraic
  invariants of `affineEval` and its codeword-direction submodule outside an error set `E`.
* `lt_of_cubic_gap`, `sq_gap_of_cubic_gap`, `curveMcaBound_line_nonneg`: elementary cubic-gap
  consequences shared across Theorems 5 and 6.
* `puncturing_params_mono`: monotonicity of the cubic gap, Johnson list-size bound, and affine-line
  MCA bound under puncturing at `k ≤ e` coordinates.
* `mem_tensorCode_of_many_cols_mem`: tensor-code extension lemma from `> n₂ - d₂` valid columns.
* `card_prod_eq_sum_slice`: fiber-sum cardinality identity for finite subsets of a product.

## Main results

* `Cslib.Code.LinearCodeIOPP.card_proper_submodule_le`: cardinality upper bound for proper
  subspaces of `Fin m → F`.
* `Cslib.Code.LinearCodeIOPP.card_affine_roots_le_one`: root bound for nontrivial affine equations.
* `Cslib.Code.LinearCodeIOPP.affineEvalSubmodule`: submodule of directions whose homogeneous
  `affineEval` matches some codeword outside an error set `E`.
* `Cslib.Code.LinearCodeIOPP.isAffineCorrAgree_of_evalSubspace_top`: upgrading a full direction
  submodule to affine correlated agreement.
* `Cslib.Code.LinearCodeIOPP.puncturing_params_mono`: puncturing invariance and monotonicity of
  `curveMcaBound` and `johnsonListBound`.
* `Cslib.Code.LinearCodeIOPP.mem_tensorCode_of_many_cols_mem`: tensor-code column extension lemma.
* `Cslib.Code.LinearCodeIOPP.card_prod_eq_sum_slice`: product-subset fiber-slicing identity.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- A proper `F`-submodule `W < (Fin m → F)` over a finite field `F` has cardinality at most
`|F| ^ (m - 1)`. -/
theorem card_proper_submodule_le {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) (W : Submodule F (Fin m → F)) (hW : W ≠ ⊤)
    (S : Finset (Fin m → F)) (hSW : ∀ x ∈ S, x ∈ W) :
    S.card ≤ (Fintype.card F) ^ (m - 1) := by
  classical
  have hlt : Module.finrank F W < m := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.2 hW)
  calc S.card ≤ (W : Set (Fin m → F)).toFinset.card :=
        Finset.card_le_card fun x hx => Set.mem_toFinset.2 (hSW x hx)
    _ = Fintype.card W := Set.toFinset_card _
    _ = (Fintype.card F) ^ Module.finrank F W := Module.card_eq_pow_finrank
    _ ≤ (Fintype.card F) ^ (m - 1) := Nat.pow_le_pow_right Fintype.card_pos (by omega)

/-- Over a field `F`, if `(a, b) ≠ (0, 0)`, then `{t : F | a + t * b = 0}` has size at most `1`. -/
theorem card_affine_roots_le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b : F} (hne : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ.filter (fun t : F => a + t * b = 0)).card ≤ 1 := by
  refine Finset.card_le_one.2 fun t₁ ht₁ t₂ ht₂ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
  rcases eq_or_ne b 0 with rfl | hb
  · simp_all
  · exact mul_right_cancel₀ hb (by linear_combination ht₁ - ht₂)

/-- Every affine combination of codewords of `C` lies in `C`. -/
theorem affineEval_mem_of_mem {F ι : Type*} [Field F] {C : Submodule F (ι → F)} {m : ℕ}
    {v₀ : ι → F} {v : Fin m → ι → F} (hv₀ : v₀ ∈ C) (hv : ∀ j, v j ∈ C) (x : Fin m → F) :
    affineEval v₀ v x ∈ C := by
  convert C.add_mem hv₀ (C.sum_mem (t := Finset.univ) fun j _ => C.smul_mem (x j) (hv j))
  ext i
  simp [affineEval]

/-- Submodule of directions `y : Fin m → F` whose homogeneous evaluation `affineEval 0 u y`
agrees with some codeword of `C` outside an exception coordinate set `E`. -/
def affineEvalSubmodule {F ι : Type*} [Field F] {m : ℕ}
    (C : Submodule F (ι → F)) (u : Fin m → ι → F) (E : Finset ι) :
    Submodule F (Fin m → F) where
  carrier := {y | ∃ w ∈ C, ∀ i, i ∉ E → affineEval 0 u y i = w i}
  zero_mem' := ⟨0, C.zero_mem, fun i _ => by simp [affineEval]⟩
  add_mem' := fun ⟨w₁, hw₁, h₁⟩ ⟨w₂, hw₂, h₂⟩ =>
    ⟨w₁ + w₂, C.add_mem hw₁ hw₂, fun i hi => by
      have e₁ := h₁ i hi
      have e₂ := h₂ i hi
      simp only [affineEval, Pi.add_apply, Pi.zero_apply, zero_add] at e₁ e₂ ⊢
      simp [add_mul, Finset.sum_add_distrib, e₁, e₂]⟩
  smul_mem' := fun a _ ⟨w, hw, h⟩ =>
    ⟨a • w, C.smul_mem a hw, fun i hi => by
      have e := h i hi
      simp only [affineEval, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add] at e ⊢
      simp [mul_assoc, ← Finset.mul_sum, e]⟩

/-- Membership characterization for `affineEvalSubmodule`. -/
theorem mem_affineEvalSubmodule {F ι : Type*} [Field F] {m : ℕ}
    {C : Submodule F (ι → F)} {u : Fin m → ι → F} {E : Finset ι} {y : Fin m → F} :
    y ∈ affineEvalSubmodule C u E ↔ ∃ w ∈ C, ∀ i, i ∉ E → affineEval 0 u y i = w i :=
  Iff.rfl

/-- When `E = ∅`, `y ∈ affineEvalSubmodule C u ∅` iff `affineEval 0 u y ∈ C`. -/
theorem mem_affineEvalSubmodule_empty_iff {F ι : Type*} [Field F] {m : ℕ}
    {C : Submodule F (ι → F)} {u : Fin m → ι → F} {y : Fin m → F} :
    y ∈ affineEvalSubmodule C u ∅ ↔ affineEval 0 u y ∈ C :=
  ⟨fun ⟨_, hw, heq⟩ => (funext fun i => heq i (Finset.notMem_empty i)) ▸ hw,
    fun hy => ⟨_, hy, fun _ _ => rfl⟩⟩

/-- If `affineEvalSubmodule C u E = ⊤` and `vstar ∈ C` agrees with `affineEval u₀ u xstar` outside
`E`, then `(u₀, u)` admits affine correlated agreement with codewords `(v₀, v)` agreeing with
`(u₀, u)` outside `E` (hence with joint disagreement at most `E.card`). -/
theorem isAffineCorrAgree_of_evalSubspace_top {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {m : ℕ} {u₀ : ι → F} {u : Fin m → ι → F}
    {E : Finset ι} {xstar : Fin m → F} {vstar : ι → F}
    (hvstar : vstar ∈ C) (hagree : ∀ i, i ∉ E → affineEval u₀ u xstar i = vstar i)
    (htop : affineEvalSubmodule C u E = ⊤) :
    ∃ v₀ v, IsAffineCorrAgree C E.card u₀ u v₀ v ∧
      ∀ i, i ∉ E → v₀ i = u₀ i ∧ ∀ j, v j i = u j i := by
  classical
  have hmem (y : Fin m → F) : ∃ w ∈ C, ∀ i, i ∉ E → affineEval 0 u y i = w i :=
    mem_affineEvalSubmodule.1 (htop.symm ▸ Submodule.mem_top)
  choose v hvC hveq using fun j : Fin m => hmem (Pi.single j 1)
  have hveq' (j : Fin m) (i : ι) (hi : i ∉ E) : v j i = u j i := by
    simpa [affineEval, Pi.single_apply, eq_comm] using hveq j i hi
  obtain ⟨wx, hwxC, hwxeq⟩ := hmem xstar
  have hv₀ (i : ι) (hi : i ∉ E) : (vstar - wx) i = u₀ i := by
    have h1 := hagree i hi
    have h2 := hwxeq i hi
    simp only [affineEval, Pi.zero_apply, zero_add] at h1 h2
    simp only [Pi.sub_apply]
    linear_combination h2 - h1
  refine ⟨vstar - wx, v, ⟨C.sub_mem hvstar hwxC, hvC, Finset.card_le_card fun i hi => ?_⟩,
    fun i hi => ⟨hv₀ i hi, fun j => hveq' j i hi⟩⟩
  by_contra hiE
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv₀ i hiE, hveq' _ i hiE, ne_eq,
    not_true_eq_false, exists_false, or_self] at hi

/-- Strict cubic proximity gap `(1 - e/n)^3 > 1 - d/n` implies `e < d`. -/
theorem lt_of_cubic_gap {n d e : ℕ} (hn : 0 < n) (he : e ≤ n)
    (hη : 0 < (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n)) : e < d := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h0 : 0 ≤ 1 - (e : ℝ) / n := sub_nonneg.2 ((div_le_one hn_pos).2 (Nat.cast_le.2 he))
  have h1 : 1 - (e : ℝ) / n ≤ 1 := sub_le_self _ (by positivity)
  have hlt : (e : ℝ) / n < (d : ℝ) / n := by
    nlinarith [mul_nonneg h0 (sub_nonneg.2 (pow_le_one₀ h0 h1 (n := 2)))]
  exact_mod_cast (div_lt_div_iff_of_pos_right hn_pos).1 hlt

/-- Strict cubic proximity gap `(1 - e/n)^3 > 1 - d/n` implies the quadratic Johnson gap
`(1 - e/n)^2 > 1 - d/n`. -/
theorem sq_gap_of_cubic_gap {n d e : ℕ} (hn : 0 < n)
    (hη : 0 < (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n)) :
    0 < (1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) := by
  nlinarith [mul_nonneg (sq_nonneg (1 - (e : ℝ) / n))
    (div_nonneg (Nat.cast_nonneg e) (Nat.cast_pos.2 hn).le)]

/-- Nonnegativity of the affine-line MCA bound `curveMcaBound n d 1 1 (n - e)`. -/
theorem curveMcaBound_line_nonneg {n d e : ℕ} (hn : 0 < n) (he : e ≤ n)
    (hη : 0 < (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n)) :
    0 ≤ curveMcaBound n d 1 1 (n - e) := by
  rw [curveMcaBound, unitWeight_gap_eq hn he]
  positivity

private lemma puncture_ratio_eq {n a k : ℕ} (hn : 0 < n) (hkn : k < n) (hka : k ≤ a) :
    1 - ((a - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) =
      (1 - (a : ℝ) / (n : ℝ)) / (((n - k : ℕ) : ℝ) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnk0 : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Nat.cast_sub hkn.le] at hnk0 ⊢
  rw [Nat.cast_sub hka]
  field_simp
  ring

private lemma puncture_pow_gap_mono {x y s : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hs_pos : 0 < s) (hs_le1 : s ≤ 1) (hy_nn : 0 ≤ y) (hgap : 0 < x ^ p - y) :
    x ^ p - y ≤ (x / s) ^ p - y / s := by
  have hs0 : 0 < s ^ p := pow_pos hs_pos p
  rw [div_pow, ← mul_le_mul_iff_left₀ hs0, sub_mul (x ^ p / s ^ p), div_mul_cancel₀ _ hs0.ne',
    show y / s * s ^ p = y * s ^ (p - 1) by
      conv_lhs =>
        rw [← Nat.sub_add_cancel hp, pow_succ', ← mul_assoc, div_mul_cancel₀ _ hs_pos.ne']]
  nlinarith [mul_le_of_le_one_right hgap.le (pow_le_one₀ hs_pos.le hs_le1 (n := p)),
    mul_le_of_le_one_right hy_nn (pow_le_one₀ hs_pos.le hs_le1 (n := p - 1))]

/-- Monotonicity of the cubic gap, Johnson list bound, and line MCA bound under puncturing at a
subset `E` of size `k ≤ e` (so `n' = n - k`, `d' = d - k`, `e' = e - k`). -/
theorem puncturing_params_mono {n d e k : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (he : e ≤ n) (hke : k ≤ e) (hkn : k < n)
    (hη : 0 < (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n)) :
    let n' := n - k
    let d' := d - k
    let e' := e - k
    0 < n' ∧ 0 < d' ∧ d' ≤ n' ∧ e' ≤ n' ∧
    (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n) ≤
      (1 - (e' : ℝ) / n') ^ 3 - (1 - (d' : ℝ) / n') ∧
    curveMcaBound n' d' 1 1 (n' - e') ≤ curveMcaBound n d 1 1 (n - e) ∧
    johnsonListBound n' d' e' ≤ johnsonListBound n d e := by
  intro n' d' e'
  have hed : e < d := lt_of_cubic_gap hn he hη
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set s := (n' : ℝ) / (n : ℝ)
  have hs_pos : 0 < s := div_pos (Nat.cast_pos.2 (by omega)) hn_pos
  have hs_le1 : s ≤ 1 := (div_le_one hn_pos).2 (Nat.cast_le.2 (Nat.sub_le n k))
  have h1md : 0 ≤ 1 - (d : ℝ) / n := sub_nonneg.2 ((div_le_one hn_pos).2 (Nat.cast_le.2 hdn))
  have hre : 1 - (e' : ℝ) / n' = (1 - (e : ℝ) / n) / s := puncture_ratio_eq hn hkn hke
  have hrd : 1 - (d' : ℝ) / n' = (1 - (d : ℝ) / n) / s := puncture_ratio_eq hn hkn (by omega)
  have hη_mono : (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n) ≤
      (1 - (e' : ℝ) / n') ^ 3 - (1 - (d' : ℝ) / n') :=
    hre ▸ hrd ▸ puncture_pow_gap_mono (by omega) hs_pos hs_le1 h1md hη
  have hη₂_pos : 0 < (1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) := sq_gap_of_cubic_gap hn hη
  have hη₂_mono : (1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) ≤
      (1 - (e' : ℝ) / n') ^ 2 - (1 - (d' : ℝ) / n') :=
    hre ▸ hrd ▸ puncture_pow_gap_mono (by omega) hs_pos hs_le1 h1md hη₂_pos
  have hδ_mono : (d' : ℝ) / n' ≤ (d : ℝ) / n := by
    have : 1 - (d : ℝ) / n ≤ (1 - (d : ℝ) / n) / s :=
      (le_div_iff₀ hs_pos).2 (mul_le_of_le_one_right h1md hs_le1)
    linarith
  refine ⟨by omega, by omega, by omega, by omega, hη_mono, ?_, ?_⟩
  · simp only [curveMcaBound, unitWeight_gap_eq (by omega : 0 < n') (by omega : e' ≤ n'),
      unitWeight_gap_eq hn he, show 1 * n' - (n' - e') + 1 = e' + 1 by omega,
      show 1 * n - (n - e) + 1 = e + 1 by omega]
    gcongr
    omega
  · unfold johnsonListBound
    gcongr

/-- Tensor-code extension lemma: if every row of `U` lies in `C₂` (with `d₂ ≤ minDist C₂`) and
strictly more than `n₂ - d₂` columns of `U` lie in `C₁`, then `U ∈ tensorCode C₁ C₂`. -/
theorem mem_tensorCode_of_many_cols_mem {F ι₁ ι₂ : Type*} [Field F]
    [Fintype ι₂] [DecidableEq F]
    {C₁ : Submodule F (ι₁ → F)} {C₂ : Submodule F (ι₂ → F)} {d₂ : ℕ}
    (hmin₂ : (d₂ : ℕ∞) ≤ minDist (C₂ : Set (ι₂ → F)))
    (U : ι₁ → ι₂ → F) (hrows : ∀ i₁, U i₁ ∈ C₂)
    (K : Finset ι₂) (hK : Fintype.card ι₂ - d₂ < K.card)
    (hcols : ∀ k ∈ K, (fun i₁ => U i₁ k) ∈ C₁) :
    U ∈ tensorCode C₁ C₂ := by
  classical
  let res : C₂ →ₗ[F] ({k // k ∈ K} → F) :=
    { toFun := fun c k => c.val k.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker res = ⊥ := (Submodule.eq_bot_iff _).2 fun c hc => Subtype.ext <| by
    by_contra hne
    have hd := le_hammingDist_zero_of_le_minDist hmin₂ c.property hne
    have hle : hammingDist c.val 0 ≤ Kᶜ.card := Finset.card_le_card fun i hi =>
      Finset.mem_compl.2 fun hiK => (Finset.mem_filter.1 hi).2 (congr_fun hc ⟨i, hiK⟩)
    rw [Finset.card_compl] at hle
    have := Finset.card_le_univ K
    omega
  obtain ⟨extMap, hext⟩ := res.exists_leftInverse_of_injective hker
  refine ⟨hrows, fun j => ?_⟩
  convert C₁.sum_mem (t := Finset.univ) fun (k : {k // k ∈ K}) _ =>
    C₁.smul_mem ((extMap (Pi.single k 1)).val j) (hcols k.val k.property) using 1
  ext i₁
  have hrec : (extMap (res ⟨U i₁, hrows i₁⟩)).val j = U i₁ j :=
    congrArg (fun c : C₂ => c.val j) (LinearMap.congr_fun hext ⟨U i₁, hrows i₁⟩)
  have hdec : res ⟨U i₁, hrows i₁⟩ = ∑ k : {k // k ∈ K}, U i₁ k.val • Pi.single k (1 : F) := by
    ext k
    simp [res, Pi.single_apply]
  rw [← hrec, hdec, map_sum]
  simp [mul_comm]

/-- Fiber-slicing cardinality identity for a `Finset` in a finite product `α × β`. -/
theorem card_prod_eq_sum_slice {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Acc : Finset (α × β)) :
    Acc.card = ∑ a : α, (Finset.univ.filter (fun b : β => (a, b) ∈ Acc)).card :=
  card_eq_sum_equiv_slice (Equiv.refl _) Acc

end Cslib.Code.LinearCodeIOPP
