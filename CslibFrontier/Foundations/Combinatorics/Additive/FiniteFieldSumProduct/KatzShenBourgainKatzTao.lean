/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Combinatorics.Additive.FiniteFieldSumProduct.Petridis
import CslibFrontier.Foundations.Combinatorics.Additive.FiniteFieldSumProduct.SarkozyGaraev
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Action.Pointwise.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-Free Katz–Shen (2008) `ZMod p` and Bourgain–Katz–Tao (2004) Sum–Product Estimates

Strictly zero-`Real` (`assert_not_exists Real`), purely combinatorial and algebraic formalization
eliminating logarithmic loss via a `4 / 5` reverse-dyadic geometric pigeonhole, Katz–Shen slope
bounds, and fiber-weighted ratio-set energy:

* Prime-field Katz–Shen sum–product and difference–product bounds (`katz_shen_sum_product`,
  `katz_shen_diff_product`), explicit `14 / 13` growth (`katz_shen_pow_fourteen_le`), and seamless
  all-scale `15 / 14` growth across `#A ^ 8 ≤ p ^ 7` (`sum_product_pow_fifteen_le`).
* Log-free `25 / 24` Bourgain–Katz–Tao subfield-avoiding sum–product dichotomy over any field `F`
  with finite exceptional subfield `K` (`bourgain_katz_tao_finiteField_sum_product`).

## Main results

* `Cslib.Combinatorics.Additive.katz_shen_sum_product`,
  `Cslib.Combinatorics.Additive.katz_shen_diff_product`,
  `Cslib.Combinatorics.Additive.katz_shen_pow_fourteen_le`,
  `Cslib.Combinatorics.Additive.sum_product_pow_fifteen_le`,
  `Cslib.Combinatorics.Additive.bourgain_katz_tao_finiteField_sum_product`.

## References

* J. Bourgain, N. H. Katz, and T. Tao, *A sum-product estimate in finite fields, and applications*,
  Geom. Funct. Anal. (2004).
* N. H. Katz and C.-Y. Shen, *A slight improvement to Garaev's sum product estimate*, Proc. Amer.
  Math. Soc. (2008).
* I. Z. Ruzsa, *An application of graph theory to additive number theory* (1989); *An analog of
  Freiman's theorem in groups*, Astérisque (1999).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped BigOperators Pointwise

universe u

private lemma pow_rescale_le {a a₀ b c c₀ d d₀ k L : ℕ} (hd : 0 < d)
    (ha : d * a ≤ d₀ * a₀) (hb : L * a₀ ^ k ≤ c₀ * b) (hc : d₀ ^ k * c₀ ≤ c * d ^ k) :
    L * a ^ k ≤ c * b := by
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hd k)
  calc (L * a ^ k) * d ^ k = L * (d * a) ^ k := by
        rw [mul_pow]
        ring
    _ ≤ L * (d₀ * a₀) ^ k := Nat.mul_le_mul_left L (Nat.pow_le_pow_left ha k)
    _ = d₀ ^ k * (L * a₀ ^ k) := by
        rw [mul_pow]
        ring
    _ ≤ d₀ ^ k * (c₀ * b) := Nat.mul_le_mul_left _ hb
    _ = (d₀ ^ k * c₀) * b := by ring
    _ ≤ (c * d ^ k) * b := Nat.mul_le_mul_right b hc
    _ = (c * b) * d ^ k := by ring

private lemma card_add_smul_finset₀ {F : Type u} [Field F] [DecidableEq F]
    {u : F} (hu : u ≠ 0) (A : Finset F) :
    #(u • A + u • A) = #(A + A) := by
  rw [← smul_add, card_smul_finset₀ hu]

private lemma card_sub_smul_finset₀ {F : Type u} [Field F] [DecidableEq F]
    {u : F} (hu : u ≠ 0) (A : Finset F) :
    #(u • A - u • A) = #(A - A) := by
  rw [sub_eq_add_neg, ← smul_finset_neg, ← smul_add, ← sub_eq_add_neg, card_smul_finset₀ hu]

private lemma geom_sum_four_five (J : ℕ) :
    ∑ j ∈ range J, 4 ^ j * 5 ^ (J - 1 - j) < 5 ^ J := by
  have h := geom_sum₂_mul (4 : ℤ) 5 J
  have h4 : (0 : ℤ) < 4 ^ J := by positivity
  have hlt : (∑ j ∈ range J, (4 : ℤ) ^ j * 5 ^ (J - 1 - j)) < 5 ^ J := by linarith
  exact_mod_cast hlt

private lemma exists_smul_inter_sum_ge {F : Type u} [Field F] [DecidableEq F]
    {A : Finset F} (hA : A.Nonempty) (h0 : (0 : F) ∉ A) {M : ℕ} (hPM : #(A * A) ≤ M) :
    ∃ a₀ ∈ A, a₀ ≠ 0 ∧
      let A₁ := a₀⁻¹ • A
      #A₁ ^ 3 ≤ M * ∑ a ∈ A₁, #(a • A₁ ∩ A₁) := by
  have hE : mulEnergy A A = ∑ a₀ ∈ A, ∑ a ∈ A, #(a • A ∩ a₀ • A) := by
    rw [mulEnergy, card_filter, sum_product, sum_product]
    refine sum_congr rfl fun a₀ ha₀ => sum_congr rfl fun a ha => ?_
    rw [← card_filter]
    refine card_bij (fun p _ => a₀ * p.1) (fun p hp =>
      mem_inter.2 ⟨mem_smul_finset.2 ⟨p.2, (mem_product.1 (mem_filter.1 hp).1).2,
          (mem_filter.1 hp).2.symm⟩,
        mem_smul_finset.2 ⟨p.1, (mem_product.1 (mem_filter.1 hp).1).1, rfl⟩⟩)
      (fun p₁ hp₁ p₂ hp₂ h => Prod.ext (mul_left_cancel₀ (fun h' => h0 (h' ▸ ha₀)) h)
        (mul_left_cancel₀ (fun h' => h0 (h' ▸ ha))
          ((mem_filter.1 hp₁).2.symm.trans (h.trans (mem_filter.1 hp₂).2))))
      fun x hx => by
        obtain ⟨b, hb, hbx⟩ := mem_smul_finset.1 (mem_inter.1 hx).1
        obtain ⟨b₀, hb₀, hb₀x⟩ := mem_smul_finset.1 (mem_inter.1 hx).2
        exact ⟨(b₀, b), mem_filter.2 ⟨mem_product.2 ⟨hb₀, hb⟩, hb₀x.trans hbx.symm⟩, hb₀x⟩
  obtain ⟨a₀, ha₀, hmax⟩ := exists_max_image A (fun a₀ => ∑ a ∈ A, #(a • A ∩ a₀ • A)) hA
  have ha₀_ne : a₀ ≠ 0 := fun h => h0 (h ▸ ha₀)
  have hinv_ne : a₀⁻¹ ≠ 0 := inv_ne_zero ha₀_ne
  have hsum_a₀ : #A ^ 3 ≤ M * ∑ a ∈ A, #(a • A ∩ a₀ • A) := Nat.le_of_mul_le_mul_right
    (((show #A ^ 3 * #A = #A ^ 2 * #A ^ 2 by ring) ▸
        (hE ▸ le_card_mul_mul_mulEnergy A A).trans (Nat.mul_le_mul_right _ hPM)).trans <|
      (Nat.mul_le_mul_left M ((sum_le_sum fun x hx => hmax x hx).trans_eq (sum_const _))).trans_eq
        ((mul_left_comm M #A _).trans (mul_comm #A _))) hA.card_pos
  refine ⟨a₀, ha₀, ha₀_ne, ?_⟩
  intro A₁
  rw [card_smul_finset₀ hinv_ne]
  refine hsum_a₀.trans_eq <| congrArg (M * ·) (Eq.symm ?_)
  rw [show ∑ a ∈ A₁, #(a • A₁ ∩ A₁) = ∑ a ∈ a₀⁻¹ • A, #(a • A₁ ∩ A₁) from rfl,
    smul_finset_def, sum_image (fun _ _ _ _ h => mul_left_cancel₀ hinv_ne (by simpa using h))]
  refine sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul, show (a₀⁻¹ * a) • A₁ ∩ A₁ = (a₀⁻¹ * a₀⁻¹) • (a • A ∩ a₀ • A) by
      rw [smul_finset_inter₀ (mul_ne_zero hinv_ne hinv_ne), smul_smul, smul_smul, smul_smul,
        mul_assoc a₀⁻¹ a₀⁻¹ a₀, inv_mul_cancel₀ ha₀_ne, mul_one, mul_right_comm],
    card_smul_finset₀ (mul_ne_zero hinv_ne hinv_ne)]

/-- Generic `4 / 5` reverse-dyadic pigeonhole selection on a bounded `ℕ`-valued weight `N`. -/
private lemma exists_dyadic_bucket_of_sum_ge {α : Type*}
    {S : Finset α} (hS : S.Nonempty) (N : α → ℕ) (hN_le : ∀ a ∈ S, N a ≤ #S)
    {M : ℕ} (hsum : #S ^ 3 ≤ M * ∑ a ∈ S, N a) :
    ∃ (B : Finset α) (j N₀ : ℕ),
      B ⊆ S ∧ B.Nonempty ∧
      (∀ x ∈ B, N₀ ≤ N x) ∧
      2 ^ j * #S ^ 2 ≤ 2 * M * N₀ ∧
      #S ^ 3 ≤ 1000 * #B ^ 3 * 2 ^ (4 * j) ∧
      #S ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4 := by
  classical
  have hS2 : 0 < #S ^ 2 := pow_pos hS.card_pos 2
  let J : ℕ := 2 * M + 1
  let Bkt (j : ℕ) :=
    S.filter fun a => 2 ^ j * #S ^ 2 ≤ 2 * M * N a ∧ 2 * M * N a < 2 ^ (j + 1) * #S ^ 2
  have hcover_bkt : S.filter (fun a => #S ^ 2 ≤ 2 * M * N a) ⊆ (range J).biUnion Bkt :=
    fun a ha =>
      let ⟨haS, hge1⟩ := mem_filter.1 ha
      let q := 2 * M * N a / #S ^ 2
      mem_biUnion.2 ⟨Nat.log 2 q, mem_range.2 <| (Nat.log_le_self 2 q).trans_lt <|
          (Nat.div_le_of_le_mul <| Nat.mul_comm (N a) (2 * M) ▸ Nat.mul_le_mul_right (2 * M)
            ((hN_le a haS).trans (Nat.le_self_pow two_ne_zero #S))).trans_lt (Nat.lt_succ_self _),
        mem_filter.2 ⟨haS,
          (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (Nat.div_pos hge1 hS2).ne')).trans
            (Nat.div_mul_le_self _ _),
          (Nat.div_lt_iff_lt_mul hS2).1 (Nat.lt_pow_succ_log_self (by decide) q)⟩⟩
  have hsum_bkt : #S ≤ ∑ j ∈ range J, #(Bkt j) * 2 ^ (j + 1) := by
    have hsplit := sum_filter_add_sum_filter_not S (fun a => #S ^ 2 ≤ 2 * M * N a) (2 * M * N ·)
    have hsmall : ∑ a ∈ S.filter (fun a => ¬ #S ^ 2 ≤ 2 * M * N a), (2 * M * N a) ≤ #S ^ 3 :=
      ((sum_le_sum fun _ ha => (Nat.lt_of_not_ge (mem_filter.1 ha).2).le).trans_eq (sum_const _))
        |>.trans ((Nat.mul_le_mul_right _ (card_le_card (filter_subset _ S))).trans_eq (by ring))
    have h2 : 2 * #S ^ 3 ≤ ∑ a ∈ S, 2 * M * N a :=
      (Nat.mul_le_mul_left 2 hsum).trans_eq (by simp [mul_sum, mul_assoc])
    exact Nat.le_of_mul_le_mul_right ((show #S * #S ^ 2 = #S ^ 3 by ring) ▸
      ((show #S ^ 3 ≤ ∑ a ∈ S.filter (fun a => #S ^ 2 ≤ 2 * M * N a), (2 * M * N a) by omega).trans
        (sum_le_sum_of_subset hcover_bkt)).trans <|
        ((sum_biUnion_le_of_nonneg _ _ fun _ _ => Nat.zero_le _).trans
          (sum_le_sum fun j _ => sum_le_sum fun a (ha : a ∈ Bkt j) =>
            (mem_filter.1 ha).2.2.le)).trans_eq (by simp [sum_mul, mul_assoc])) hS2
  have hex_j : ∃ j ∈ range J, #S * 2 ^ j ≤ 10 * 5 ^ j * #(Bkt j) := by
    by_contra! hall
    refine (Nat.mul_lt_mul_of_pos_left (geom_sum_four_five J) hS.card_pos).not_ge <|
      (((Nat.mul_le_mul_right (5 ^ J) hsum_bkt).trans_eq (sum_mul _ _ _)).trans_lt ?_).le
    rw [mul_sum]
    refine sum_lt_sum_of_nonempty ⟨0, mem_range.2 (by omega)⟩ fun j hj => ?_
    have h5 : 5 ^ J = 5 * 5 ^ j * 5 ^ (J - 1 - j) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (mem_range.1 hj)),
        ← pow_succ', Nat.sub_add_cancel (Nat.succ_pos _)]
    rw [h5, pow_succ, show 4 ^ j = 2 ^ j * 2 ^ j from mul_pow 2 2 j]
    linarith [Nat.mul_lt_mul_of_pos_right (hall j hj) (by positivity : 0 < 2 ^ j * 5 ^ (J - 1 - j))]
  obtain ⟨j, _, hj_bound⟩ := hex_j
  let B : Finset α := Bkt j
  have hB_ne : B.Nonempty := card_pos.1 <| Nat.pos_of_ne_zero fun h0' =>
    (show 0 < #S * 2 ^ j by positivity).not_ge (by simpa [B, h0'] using hj_bound)
  have h52 : (5 ^ j) ^ 3 ≤ 2 ^ (4 * j) * (2 ^ j) ^ 3 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, show 4 * j + j * 3 = 7 * j by omega, mul_comm j 3,
      pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) j
  have hcube : #S ^ 3 ≤ 1000 * #B ^ 3 * 2 ^ (4 * j) := Nat.le_of_mul_le_mul_right
    (((mul_pow #S (2 ^ j) 3 ▸ Nat.pow_le_pow_left hj_bound 3).trans_eq (by ring)).trans <|
      (Nat.mul_le_mul_left (1000 * #B ^ 3) h52).trans_eq (by ring)) (by positivity)
  obtain ⟨xmin, hxminB, hminN⟩ := exists_min_image B N hB_ne
  have h2j_N₀ : 2 ^ j * #S ^ 2 ≤ 2 * M * N xmin := (mem_filter.1 hxminB).2.1
  exact ⟨B, j, N xmin, filter_subset _ S, hB_ne, hminN, h2j_N₀, hcube,
    ((show #S ^ 11 = #S ^ 3 * (#S ^ 2) ^ 4 by ring) ▸ Nat.mul_le_mul_right _ hcube).trans <|
      (show 1000 * #B ^ 3 * 2 ^ (4 * j) * (#S ^ 2) ^ 4 = 1000 * #B ^ 3 * (2 ^ j * #S ^ 2) ^ 4 by
        rw [mul_pow, ← pow_mul 2 j 4, mul_comm j 4]
        ring) ▸ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2j_N₀ 4)).trans_eq (by ring)⟩

/-- Core reverse-dyadic `4 / 5` pigeonhole step (log-free Katz–Shen / Bourgain–Katz–Tao). -/
private lemma exists_dyadic_bucket {F : Type u} [Field F] [DecidableEq F]
    {A : Finset F} (hA : A.Nonempty) (h0 : (0 : F) ∉ A) {M : ℕ} (hPM : #(A * A) ≤ M) :
    ∃ (a₀ : F) (B : Finset F) (j N₀ : ℕ),
      a₀ ∈ A ∧ a₀ ≠ 0 ∧
      let A₁ := a₀⁻¹ • A
      B ⊆ A₁ ∧ B.Nonempty ∧
      (∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁)) ∧
      2 ^ j * #A₁ ^ 2 ≤ 2 * M * N₀ ∧
      #A₁ ^ 3 ≤ 1000 * #B ^ 3 * 2 ^ (4 * j) ∧
      #A₁ ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4 := by
  obtain ⟨a₀, ha₀, ha₀_ne, hsum_A₁⟩ := exists_smul_inter_sum_ge hA h0 hPM
  let A₁ : Finset F := a₀⁻¹ • A
  have hA₁_ne : A₁.Nonempty := card_pos.1
    (by rw [card_smul_finset₀ (inv_ne_zero ha₀_ne)]; exact hA.card_pos)
  obtain ⟨B, j, N₀, hBA, hBne, hN₀, h2j, hcube, h11⟩ :=
    exists_dyadic_bucket_of_sum_ge hA₁_ne (fun a => #(a • A₁ ∩ A₁))
      (fun _ _ => card_le_card inter_subset_right) hsum_A₁
  exact ⟨a₀, B, j, N₀, ha₀, ha₀_ne, hBA, hBne, hN₀, h2j, hcube, h11⟩

/-- Step 3a: intersection-to-linear-combination injection (from either `A + A` or `A - A`). -/
private lemma mul_card_sub_smul_le_sq {F : Type u} [Field F] [DecidableEq F]
    {A₁ : Finset F} {M : ℕ} (hM : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M)
    {x : F} (hx0 : x ≠ 0) :
    #(x • A₁ ∩ A₁) * #(A₁ - x • A₁) ≤ M ^ 2 := by
  classical
  have hex : ∀ w ∈ A₁ - x • A₁, ∃ p : F × F, p.1 ∈ A₁ ∧ p.2 ∈ A₁ ∧ p.1 - x * p.2 = w :=
    fun w hw => by
      obtain ⟨u, hu, _, hy, hEq⟩ := mem_sub.1 hw
      obtain ⟨v, hv, rfl⟩ := mem_smul_finset.1 hy
      exact ⟨(u, v), hu, hv, hEq⟩
  let pOf : F → F × F := fun w => if hw : w ∈ A₁ - x • A₁ then (hex w hw).choose else (0, 0)
  have hpOf {w} (hw : w ∈ A₁ - x • A₁) :
      (pOf w).1 ∈ A₁ ∧ (pOf w).2 ∈ A₁ ∧ (pOf w).1 - x * (pOf w).2 = w := by
    simpa only [pOf, hw, ↓reduceDIte] using (hex w hw).choose_spec
  have hcore (σ : F) (hσ : σ ≠ 0) (hS : #(A₁ + σ • A₁) ≤ M) :
      #(x • A₁ ∩ A₁) * #(A₁ - x • A₁) ≤ M ^ 2 := by
    have hcard : #((x • A₁ ∩ A₁) ×ˢ (A₁ - x • A₁)) ≤ #((A₁ + σ • A₁) ×ˢ (x • (A₁ + σ • A₁))) := by
      refine card_le_card_of_injOn
        (fun p : F × F => (p.1 + σ * (pOf p.2).1, p.1 + σ * (x * (pOf p.2).2)))
        (fun p hp => by
          obtain ⟨hs, hw⟩ := mem_product.1 hp
          obtain ⟨t, htA₁, hxt⟩ := mem_smul_finset.1 (mem_inter.1 hs).1
          have hpu := hpOf hw
          refine mem_product.2 ⟨add_mem_add (mem_inter.1 hs).2
            (mem_smul_finset.2 ⟨_, hpu.1, rfl⟩), ?_⟩
          rw [smul_add, smul_comm x σ A₁]
          exact add_mem_add (hxt ▸ mem_smul_finset.2 ⟨t, htA₁, rfl⟩)
            (mem_smul_finset.2 ⟨x * (pOf p.2).2, mem_smul_finset.2 ⟨_, hpu.2.1, rfl⟩, rfl⟩))
        fun p₁ hp₁ p₂ hp₂ heq => by
          have h1 : p₁.1 + σ * (pOf p₁.2).1 = p₂.1 + σ * (pOf p₂.2).1 := congrArg Prod.fst heq
          have h2 : p₁.1 + σ * (x * (pOf p₁.2).2) = p₂.1 + σ * (x * (pOf p₂.2).2) :=
            congrArg Prod.snd heq
          have hw : p₁.2 = p₂.2 := mul_left_cancel₀ hσ <| by
            linear_combination h1 - h2 - σ * (hpOf (mem_product.1 hp₁).2).2.2 +
              σ * (hpOf (mem_product.1 hp₂).2).2.2
          refine Prod.ext ?_ hw
          rw [hw] at h1
          linear_combination h1
    rw [card_product, card_product, card_smul_finset₀ hx0] at hcard
    exact hcard.trans ((Nat.mul_le_mul hS hS).trans_eq (sq M).symm)
  exact hM.elim (fun h => hcore 1 one_ne_zero (by simpa using h))
    (fun h => hcore (-1) (neg_ne_zero.2 one_ne_zero)
      (by simpa [neg_smul_finset, ← sub_eq_add_neg] using h))

/-- Step 3b: Katz–Shen slope bound for every ratio `ξ = (a - b) / (c - d)` of `B`. -/
private lemma katz_shen_slope_bound {F : Type u} [Field F] [DecidableEq F]
    {A₁ B : Finset F} (hBA : B ⊆ A₁) (h0 : (0 : F) ∉ A₁) {M N₀ : ℕ}
    (hM : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M) (hN₀ : ∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁))
    {a b c d : F} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) (hcd : c ≠ d) :
    #A₁ ^ 3 * N₀ ^ 4 * #(B + ((a - b) / (c - d)) • B) ≤ 27 * M ^ 8 := by
  have hlin (x : F) (hx : x ∈ B) : N₀ * #(A₁ - x • A₁) ≤ M ^ 2 :=
    (Nat.mul_le_mul_right _ (hN₀ x hx)).trans (mul_card_sub_smul_le_sq hM fun h => h0 (h ▸ hBA hx))
  obtain ⟨Z₁, hZ₁A, hZ₁card, hZ₁bd⟩ :=
    petridis_katz_shen_subset_add A₁ (-(c • A₁)) (-(a • A₁)) 1 3
  obtain ⟨Z₂, hZ₂A, hZ₂card, hZ₂bd⟩ :=
    petridis_katz_shen_subset_add A₁ (-(d • A₁)) (-(b • A₁)) 1 3
  let Z : Finset F := Z₁ ∩ Z₂
  have hZ_card : #A₁ ≤ 3 * #Z := by
    have : #(Z₁ ∪ Z₂) + #Z = #Z₁ + #Z₂ := card_union_add_card_inter Z₁ Z₂
    have := card_le_card (union_subset hZ₁A hZ₂A)
    omega
  have hsub_Z (W U V : Finset F) (hW : Z ⊆ W) : #((U + V) - Z) ≤ #(W + -U + -V) := by
    rw [← card_neg, neg_sub, sub_eq_add_neg, neg_add, ← add_assoc]
    exact card_le_card (add_subset_add_right (add_subset_add_right hW))
  have hslope_le : #(B + ((a - b) / (c - d)) • B) ≤ #((c • A₁ + a • A₁) - (d • A₁ + b • A₁)) := by
    have hcd0 : c - d ≠ 0 := sub_ne_zero.2 hcd
    rw [← card_smul_finset₀ hcd0 (B + ((a - b) / (c - d)) • B)]
    refine card_le_card fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := mem_smul_finset.1 hz
    obtain ⟨x, hxB, _, hy', rfl⟩ := mem_add.1 hw
    obtain ⟨y, hyB, rfl⟩ := mem_smul_finset.1 hy'
    change (c - d) * (x + (a - b) / (c - d) * y) ∈ _
    rw [show (c - d) * (x + (a - b) / (c - d) * y) = (c * x + a * y) - (d * x + b * y) by
      linear_combination y * mul_div_cancel₀ (a - b) hcd0]
    exact sub_mem_sub
      (add_mem_add (mem_smul_finset.2 ⟨x, hBA hxB, rfl⟩) (mem_smul_finset.2 ⟨y, hBA hyB, rfl⟩))
      (add_mem_add (mem_smul_finset.2 ⟨x, hBA hxB, rfl⟩) (mem_smul_finset.2 ⟨y, hBA hyB, rfl⟩))
  have hZbd {W : Finset F} {x y : F} (hWA : W ⊆ A₁)
      (hW : 1 * #A₁ * #(W + -(x • A₁) + -(y • A₁)) ≤ 3 * #(A₁ + -(x • A₁)) * #(W + -(y • A₁))) :
      #A₁ * #(W + -(x • A₁) + -(y • A₁)) ≤ 3 * #(A₁ - x • A₁) * #(A₁ - y • A₁) := by
    simpa [sub_eq_add_neg] using
      hW.trans (Nat.mul_le_mul_left _ (card_le_card (add_subset_add_right hWA)))
  have htri : #((c • A₁ + a • A₁) - (d • A₁ + b • A₁)) * #Z ≤
      #(Z₁ + -(c • A₁) + -(a • A₁)) * #(Z₂ + -(d • A₁) + -(b • A₁)) :=
    (ruzsa_triangle_inequality_sub_sub_sub (c • A₁ + a • A₁) Z (d • A₁ + b • A₁)).trans
      (Nat.mul_le_mul (hsub_Z Z₁ (c • A₁) (a • A₁) inter_subset_left)
        (hsub_Z Z₂ (d • A₁) (b • A₁) inter_subset_right))
  have hZ₁bd' := hZbd hZ₁A hZ₁bd
  have hZ₂bd' := hZbd hZ₂A hZ₂bd
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul (hlin c hc) (hlin a ha))
    (Nat.mul_le_mul (hlin d hd) (hlin b hb))
  calc #A₁ ^ 3 * N₀ ^ 4 * #(B + ((a - b) / (c - d)) • B)
      = #A₁ * #A₁ ^ 2 * N₀ ^ 4 * #(B + ((a - b) / (c - d)) • B) := by ring
    _ ≤ (3 * #Z) * #A₁ ^ 2 * N₀ ^ 4 * #((c • A₁ + a • A₁) - (d • A₁ + b • A₁)) := by gcongr
    _ = 3 * (#((c • A₁ + a • A₁) - (d • A₁ + b • A₁)) * #Z) * #A₁ ^ 2 * N₀ ^ 4 := by ring
    _ ≤ 3 * (#(Z₁ + -(c • A₁) + -(a • A₁)) * #(Z₂ + -(d • A₁) + -(b • A₁))) *
          #A₁ ^ 2 * N₀ ^ 4 := by gcongr
    _ = 3 * (#A₁ * #(Z₁ + -(c • A₁) + -(a • A₁))) * (#A₁ * #(Z₂ + -(d • A₁) + -(b • A₁))) *
          N₀ ^ 4 := by ring
    _ ≤ 3 * (3 * #(A₁ - c • A₁) * #(A₁ - a • A₁)) * (3 * #(A₁ - d • A₁) * #(A₁ - b • A₁)) *
          N₀ ^ 4 := by gcongr
    _ = 27 * (N₀ * #(A₁ - c • A₁) * (N₀ * #(A₁ - a • A₁)) *
          (N₀ * #(A₁ - d • A₁) * (N₀ * #(A₁ - b • A₁)))) := by ring
    _ ≤ 27 * (M ^ 2 * M ^ 2 * (M ^ 2 * M ^ 2)) := Nat.mul_le_mul_left 27 h4
    _ = 27 * M ^ 8 := by ring

/-- The ratio set `R(B) = {(a - b) / (c - d) | a, b, c, d ∈ B, c ≠ d}` as a `Finset F`. -/
private def ratioSet {F : Type u} [Field F] [DecidableEq F] (B : Finset F) : Finset F :=
  (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun t => t.2.1 ≠ t.2.2).image
    fun t => (t.1.1 - t.1.2) / (t.2.1 - t.2.2)

private lemma mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F} {ξ : F} :
    ξ ∈ ratioSet B ↔ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, c ≠ d ∧ (a - b) / (c - d) = ξ := by
  simp only [ratioSet, mem_image, mem_filter, mem_product]
  exact ⟨fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hcd⟩, hEq⟩ =>
      ⟨a, ha, b, hb, c, hc, d, hd, hcd, hEq⟩,
    fun ⟨a, ha, b, hb, c, hc, d, hd, hcd, hEq⟩ =>
      ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hcd⟩, hEq⟩⟩

private lemma zero_mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F}
    (hB2 : 2 ≤ #B) : (0 : F) ∈ ratioSet B := by
  obtain ⟨c, hc, d, hd, hcd⟩ := one_lt_card.1 (by omega : 1 < #B)
  exact mem_ratioSet.2 ⟨c, hc, c, hc, c, hc, d, hd, hcd, by simp⟩

private lemma one_mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F}
    (hB2 : 2 ≤ #B) : (1 : F) ∈ ratioSet B := by
  obtain ⟨c, hc, d, hd, hcd⟩ := one_lt_card.1 (by omega : 1 < #B)
  exact mem_ratioSet.2 ⟨c, hc, d, hd, c, hc, d, hd, hcd, div_self (sub_ne_zero.2 hcd)⟩

private lemma neg_mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F} {ξ : F}
    (hξ : ξ ∈ ratioSet B) : -ξ ∈ ratioSet B := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, rfl⟩ := mem_ratioSet.1 hξ
  exact mem_ratioSet.2 ⟨b, hb, a, ha, c, hc, d, hd, hcd, by rw [← neg_div, neg_sub]⟩

private lemma inv_mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F} {ξ : F}
    (hξ : ξ ∈ ratioSet B) (hξ0 : ξ ≠ 0) : ξ⁻¹ ∈ ratioSet B := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, rfl⟩ := mem_ratioSet.1 hξ
  exact mem_ratioSet.2 ⟨c, hc, d, hd, a, ha, b, hb, fun h => hξ0 (by simp [h]),
    (inv_div (a - b) (c - d)).symm⟩

/-- Cauchy–Schwarz lower bound on the additive energy of `B + ξ • B`. -/
private lemma additiveEnergy_smul_le {F : Type u} [Field F] [DecidableEq F]
    (B : Finset F) (ξ : F) :
    #B ^ 4 ≤ #(B + ξ • B) *
      #{t ∈ (B ×ˢ B) ×ˢ (B ×ˢ B) | t.1.1 + ξ * t.1.2 = t.2.1 + ξ * t.2.2} := by
  let r : F → ℕ := fun s => #{p ∈ B ×ˢ B | p.1 + ξ * p.2 = s}
  have hsum_r : ∑ s ∈ B + ξ • B, r s = #B ^ 2 := by
    have hfib := card_eq_sum_card_fiberwise (s := B ×ˢ B) (t := B + ξ • B)
      (f := fun p : F × F => p.1 + ξ * p.2) fun p hp =>
        add_mem_add (mem_product.1 hp).1 (mem_smul_finset.2 ⟨p.2, (mem_product.1 hp).2, rfl⟩)
    rw [card_product, ← sq] at hfib
    exact hfib.symm
  have hE_eq : ∑ s ∈ B + ξ • B, r s ^ 2 =
      #{t ∈ (B ×ˢ B) ×ˢ (B ×ˢ B) | t.1.1 + ξ * t.1.2 = t.2.1 + ξ * t.2.2} := by
    rw [card_eq_sum_card_fiberwise
      (s := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun t => t.1.1 + ξ * t.1.2 = t.2.1 + ξ * t.2.2)
      (t := B + ξ • B) (f := fun t => t.1.1 + ξ * t.1.2) fun t ht =>
        let h1 := (mem_product.1 (mem_filter.1 ht).1).1
        add_mem_add (mem_product.1 h1).1 (mem_smul_finset.2 ⟨t.1.2, (mem_product.1 h1).2, rfl⟩)]
    refine sum_congr rfl fun s _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext t
    simp only [mem_filter, mem_product]
    exact ⟨fun ⟨⟨h1, hs1⟩, ⟨h2, hs2⟩⟩ => ⟨⟨⟨h1, h2⟩, hs1.trans hs2.symm⟩, hs1⟩,
      fun ⟨⟨⟨h1, h2⟩, heq⟩, hs⟩ => ⟨⟨h1, hs⟩, ⟨h2, heq.symm.trans hs⟩⟩⟩
  have hcs := sum_mul_sq_le_sq_mul_sq (B + ξ • B) (fun _ => (1 : ℕ)) r
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hsum_r, hE_eq] at hcs
  simpa [show (#B ^ 2) ^ 2 = #B ^ 4 by ring] using hcs

/-- Step 4: Fiber-weighted energy pigeonhole over `ratioSet B` (safe at `ξ = 0`!). -/
private lemma exists_mem_ratioSet_card_add_smul_ge {F : Type u} [Field F] [DecidableEq F]
    {B : Finset F} (hB2 : 2 ≤ #B) :
    ∃ ξ₀ ∈ ratioSet B,
      #(ratioSet B) * #B ^ 2 ≤ (#(ratioSet B) + #B ^ 2) * #(B + ξ₀ • B) := by
  let R := ratioSet B
  let E : F → ℕ := fun ξ =>
    #{t ∈ (B ×ˢ B) ×ˢ (B ×ˢ B) | t.1.1 + ξ * t.1.2 = t.2.1 + ξ * t.2.2}
  have hsum_E : ∑ ξ ∈ R, E ξ ≤ #R * #B ^ 2 + #B ^ 4 := by
    have hswap : ∑ ξ ∈ R, E ξ = ∑ t ∈ (B ×ˢ B) ×ˢ (B ×ˢ B),
        #{ξ ∈ R | t.1.1 + ξ * t.1.2 = t.2.1 + ξ * t.2.2} := by
      simp only [E, card_filter]
      exact sum_comm
    rw [hswap, ← sum_filter_add_sum_filter_not ((B ×ˢ B) ×ˢ (B ×ˢ B)) (fun t => t.1 = t.2)]
    have hdiag : ∑ t ∈ ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun t => t.1 = t.2,
        #{ξ ∈ R | t.1.1 + ξ * t.1.2 = t.2.1 + ξ * t.2.2} ≤ #R * #B ^ 2 := by
      have hD_eq : (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun t => t.1 = t.2) =
          (B ×ˢ B).image fun p => (p, p) := ext fun t => by
        simp only [mem_filter, mem_product, mem_image]
        exact ⟨fun ⟨⟨h1, _⟩, heq⟩ => ⟨t.1, h1, Prod.ext rfl heq⟩,
          fun ⟨p, hp, h⟩ => h ▸ ⟨⟨hp, hp⟩, rfl⟩⟩
      exact (sum_le_sum fun _ _ => card_le_card (filter_subset _ _)).trans_eq <| by
        rw [sum_const, smul_eq_mul, hD_eq,
          card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_product, sq, mul_comm]
    have hoff : ∑ t ∈ ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun t => ¬ t.1 = t.2,
        #{ξ ∈ R | t.1.1 + ξ * t.1.2 = t.2.1 + ξ * t.2.2} ≤ #B ^ 4 := by
      have hpt : ∀ t ∈ ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun t => ¬ t.1 = t.2,
          #{ξ ∈ R | t.1.1 + ξ * t.1.2 = t.2.1 + ξ * t.2.2} ≤ 1 := fun t ht =>
        card_le_one.2 fun ξ₁ hξ₁ ξ₂ hξ₂ => by
          have h1 := (mem_filter.1 hξ₁).2
          have h2 := (mem_filter.1 hξ₂).2
          have hy : t.1.2 ≠ t.2.2 := fun hy =>
            (mem_filter.1 ht).2 (Prod.ext (add_right_cancel (hy ▸ h1)) hy)
          exact mul_right_cancel₀ (sub_ne_zero.2 hy) (by linear_combination h1 - h2)
      exact (sum_le_sum hpt).trans <| by
        simp only [sum_const, smul_eq_mul, mul_one]
        exact (card_le_card (filter_subset _ _)).trans_eq (by
          simp only [card_product]
          ring)
    exact Nat.add_le_add hdiag hoff
  obtain ⟨ξ₀, hξ₀R, hminE⟩ := exists_min_image R E ⟨0, zero_mem_ratioSet hB2⟩
  have hRE : #R * E ξ₀ ≤ (#R + #B ^ 2) * #B ^ 2 :=
    ((by simp : #R * E ξ₀ = ∑ _ξ ∈ R, E ξ₀).trans_le (sum_le_sum fun ξ hξ => hminE ξ hξ) |>.trans
      hsum_E).trans_eq (by ring)
  have hE_cs := additiveEnergy_smul_le B ξ₀
  have hE_pos : 0 < E ξ₀ := Nat.pos_of_mul_pos_left ((by positivity : 0 < #B ^ 4).trans_le hE_cs)
  refine ⟨ξ₀, hξ₀R, Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < #B ^ 2 * E ξ₀)⟩
  have := Nat.mul_le_mul hRE hE_cs
  linarith

private lemma card_pow_seven_of_dyadic {F : Type u} [Field F] [DecidableEq F]
    {A₁ B : Finset F} (hBne : B.Nonempty) (hA₁ : 0 < #A₁) {M N₀ : ℕ}
    (hN₀ : ∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁))
    (h11 : #A₁ ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) :
    #A₁ ^ 7 ≤ 16000 * M ^ 4 * #B ^ 3 := by
  obtain ⟨x, hxB⟩ := hBne
  have hN₀_le : N₀ ≤ #A₁ := (hN₀ x hxB).trans (card_le_card inter_subset_right)
  exact Nat.le_of_mul_le_mul_right
    (calc #A₁ ^ 7 * #A₁ ^ 4 = #A₁ ^ 11 := by ring
      _ ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4 := h11
      _ ≤ 16000 * M ^ 4 * #B ^ 3 * #A₁ ^ 4 := by gcongr) (pow_pos hA₁ 4)

private lemma card_pow_of_dyadic_card_one {F : Type u} [Field F] [DecidableEq F]
    {A₁ B : Finset F} (hB1 : #B = 1) (hA₁ : 0 < #A₁) {M N₀ k C : ℕ} (hAM : #A₁ ≤ M)
    (hN₀ : ∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁))
    (h11 : #A₁ ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) (hC : 16000 ≤ C) :
    #A₁ ^ (7 + k) ≤ C * M ^ (6 + k) := by
  have h7 : #A₁ ^ 7 ≤ 16000 * M ^ 4 := by
    simpa [hB1] using card_pow_seven_of_dyadic (card_pos.1 (by omega)) hA₁ hN₀ h11
  have hM1 : 1 ≤ M := hA₁.trans_le hAM
  calc #A₁ ^ (7 + k) = #A₁ ^ 7 * #A₁ ^ k := pow_add _ _ _
    _ ≤ (16000 * M ^ 4) * M ^ k := Nat.mul_le_mul h7 (Nat.pow_le_pow_left hAM k)
    _ ≤ (C * M ^ 4 * M ^ k) * M ^ 2 :=
        (by gcongr : 16000 * M ^ 4 * M ^ k ≤ C * M ^ 4 * M ^ k).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
    _ = C * M ^ (6 + k) := by
        rw [show 6 + k = 4 + k + 2 by omega, pow_add, pow_add]
        ring

private lemma card_pow_fourteen_of_slope {F : Type u} [Field F] [DecidableEq F]
    {A₁ B : Finset F} (hBA : B ⊆ A₁) (h0 : (0 : F) ∉ A₁) {M N₀ C : ℕ}
    (hM : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M) (hN₀ : ∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁))
    (hN₀_pos : 0 < N₀) (h11 : #A₁ ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4)
    {ξ : F} (hξ : ξ ∈ ratioSet B) (hB3 : #B ^ 3 ≤ C * M * #(B + ξ • B)) :
    #A₁ ^ 14 ≤ 432000 * C * M ^ 13 := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, rfl⟩ := mem_ratioSet.1 hξ
  have hslope := katz_shen_slope_bound hBA h0 hM hN₀ ha hb hc hd hcd
  exact Nat.le_of_mul_le_mul_right
    (calc #A₁ ^ 14 * N₀ ^ 4 = #A₁ ^ 11 * (#A₁ ^ 3 * N₀ ^ 4) := by ring
      _ ≤ (16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) * (#A₁ ^ 3 * N₀ ^ 4) := Nat.mul_le_mul_right _ h11
      _ ≤ (16000 * M ^ 4 * (C * M * #(B + ((a - b) / (c - d)) • B)) * N₀ ^ 4) *
            (#A₁ ^ 3 * N₀ ^ 4) := by gcongr
      _ = 16000 * C * M ^ 5 * (#A₁ ^ 3 * N₀ ^ 4 * #(B + ((a - b) / (c - d)) • B)) * N₀ ^ 4 := by
            ring
      _ ≤ 16000 * C * M ^ 5 * (27 * M ^ 8) * N₀ ^ 4 := by gcongr
      _ = (432000 * C * M ^ 13) * N₀ ^ 4 := by ring) (pow_pos hN₀_pos 4)

private lemma card_pow_twentyfive_of_two_slopes {F : Type u} [Field F] [DecidableEq F]
    {A₁ B : Finset F} (hBA : B ⊆ A₁) (h0 : (0 : F) ∉ A₁) {M j N₀ : ℕ}
    (hM : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M) (hN₀ : ∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁))
    (hN₀_pos : 0 < N₀) (h2j_N₀ : 2 ^ j * #A₁ ^ 2 ≤ 2 * M * N₀)
    (hcube : #A₁ ^ 3 ≤ 1000 * #B ^ 3 * 2 ^ (4 * j))
    {ξ₁ ξ₂ : F} (hξ₁ : ξ₁ ∈ ratioSet B) (hξ₂ : ξ₂ ∈ ratioSet B)
    (hB3 : #B ^ 3 ≤ 8 * #(B + ξ₁ • B) * #(B + ξ₂ • B)) :
    #A₁ ^ 25 ≤ 1492992000 * M ^ 24 := by
  have hs {ξ} (hξ : ξ ∈ ratioSet B) : #A₁ ^ 3 * N₀ ^ 4 * #(B + ξ • B) ≤ 27 * M ^ 8 :=
    let ⟨a, ha, b, hb, c, hc, d, hd, hcd, hq⟩ := mem_ratioSet.1 hξ
    hq ▸ katz_shen_slope_bound hBA h0 hM hN₀ ha hb hc hd hcd
  have h1 := hs hξ₁
  have h2 := hs hξ₂
  have h248 : 2 ^ (4 * j) ≤ 2 ^ (8 * j) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2j8 := Nat.pow_le_pow_left h2j_N₀ 8
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hN₀_pos 8)
  calc #A₁ ^ 25 * N₀ ^ 8
      = #A₁ ^ 3 * (#A₁ ^ 2) ^ 8 * (#A₁ ^ 3 * N₀ ^ 4) * (#A₁ ^ 3 * N₀ ^ 4) := by ring
    _ ≤ (1000 * (8 * #(B + ξ₁ • B) * #(B + ξ₂ • B)) * 2 ^ (8 * j)) * (#A₁ ^ 2) ^ 8 *
          (#A₁ ^ 3 * N₀ ^ 4) * (#A₁ ^ 3 * N₀ ^ 4) := by
        have : #A₁ ^ 3 ≤ 1000 * (8 * #(B + ξ₁ • B) * #(B + ξ₂ • B)) * 2 ^ (8 * j) :=
          hcube.trans (by gcongr)
        gcongr
    _ = 8000 * (2 ^ j * #A₁ ^ 2) ^ 8 * (#A₁ ^ 3 * N₀ ^ 4 * #(B + ξ₁ • B)) *
          (#A₁ ^ 3 * N₀ ^ 4 * #(B + ξ₂ • B)) := by
        rw [mul_pow, ← pow_mul 2 j 8, mul_comm j 8]
        ring
    _ ≤ 8000 * (2 * M * N₀) ^ 8 * (27 * M ^ 8) * (27 * M ^ 8) := by gcongr
    _ = (1492992000 * M ^ 24) * N₀ ^ 8 := by ring

private lemma card_cube_le_of_add_notMem_ratioSet {F : Type u} [Field F] [DecidableEq F]
    {B : Finset F} {ξ₁ ξ₂ : F} (hsum_out : ξ₁ + ξ₂ ∉ ratioSet B) :
    #B ^ 3 ≤ 8 * #(B + ξ₁ • B) * #(B + ξ₂ • B) := by
  obtain ⟨B', hB'B, hB'card, hB'bd⟩ := petridis_katz_shen_subset_add B (ξ₁ • B) (ξ₂ • B) 1 2
  have hinj : #B' ^ 2 ≤ #(B' + ξ₁ • B + ξ₂ • B) := by
    rw [sq, ← card_product]
    refine card_le_card_of_injOn (fun q : F × F => q.1 + (ξ₁ + ξ₂) * q.2) (fun q hq => by
      obtain ⟨hq1, hq2⟩ := mem_product.1 hq
      dsimp only
      rw [show q.1 + (ξ₁ + ξ₂) * q.2 = q.1 + ξ₁ * q.2 + ξ₂ * q.2 by ring]
      exact add_mem_add (add_mem_add hq1 (mem_smul_finset.2 ⟨q.2, hB'B hq2, rfl⟩))
        (mem_smul_finset.2 ⟨q.2, hB'B hq2, rfl⟩)) fun q₁ hq₁ q₂ hq₂ heq => ?_
    dsimp only at heq
    have hy : q₁.2 = q₂.2 := by_contra fun hne => hsum_out <|
      mem_ratioSet.2 ⟨q₁.1, hB'B (mem_product.1 hq₁).1, q₂.1, hB'B (mem_product.1 hq₂).1,
        q₂.2, hB'B (mem_product.1 hq₂).2, q₁.2, hB'B (mem_product.1 hq₁).2, Ne.symm hne,
        (div_eq_iff (sub_ne_zero.2 (Ne.symm hne))).2 (by linear_combination heq)⟩
    refine Prod.ext ?_ hy
    rw [hy] at heq
    linear_combination heq
  rw [one_mul] at hB'bd
  have hB'bd' : #B * #(B' + ξ₁ • B + ξ₂ • B) ≤ 2 * #(B + ξ₁ • B) * #(B + ξ₂ • B) :=
    hB'bd.trans (Nat.mul_le_mul_left _ (card_le_card (add_subset_add_right hB'B)))
  calc #B ^ 3 = #B ^ 2 * #B := by ring
    _ ≤ (2 * #B') ^ 2 * #B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    _ = 4 * (#B' ^ 2 * #B) := by ring
    _ ≤ 4 * (#(B' + ξ₁ • B + ξ₂ • B) * #B) := by gcongr
    _ = 4 * (#B * #(B' + ξ₁ • B + ξ₂ • B)) := by ring
    _ ≤ 4 * (2 * #(B + ξ₁ • B) * #(B + ξ₂ • B)) := Nat.mul_le_mul_left 4 hB'bd'
    _ = 8 * #(B + ξ₁ • B) * #(B + ξ₂ • B) := by ring

private lemma card_cube_le_of_mul_notMem_ratioSet {F : Type u} [Field F] [DecidableEq F]
    {B : Finset F} {ξ₁ ξ₂ : F} (hξ₁0 : ξ₁ ≠ 0) (hprod_out : ξ₁ * ξ₂ ∉ ratioSet B) :
    #B ^ 3 ≤ #(B + (-ξ₁) • B) * #(B + (-ξ₂) • B) := by
  have htri := ruzsa_triangle_inequality_add_sub_add (ξ₂ • B) B (-(ξ₁⁻¹ • B))
  have hinj : #B ^ 2 ≤ #(ξ₂ • B + -(ξ₁⁻¹ • B)) := by
    rw [sq, ← card_product]
    refine card_le_card_of_injOn (fun q : F × F => ξ₂ * q.2 + -(ξ₁⁻¹ * q.1)) (fun q hq =>
        add_mem_add (mem_smul_finset.2 ⟨q.2, (mem_product.1 hq).2, rfl⟩)
          (neg_mem_neg (mem_smul_finset.2 ⟨q.1, (mem_product.1 hq).1, rfl⟩)))
      fun q₁ hq₁ q₂ hq₂ heq => ?_
    dsimp only at heq
    have hy : q₁.2 = q₂.2 := by_contra fun hne => hprod_out <|
      mem_ratioSet.2 ⟨q₁.1, (mem_product.1 hq₁).1, q₂.1, (mem_product.1 hq₂).1,
        q₁.2, (mem_product.1 hq₁).2, q₂.2, (mem_product.1 hq₂).2, hne,
        (div_eq_iff (sub_ne_zero.2 hne)).2 (by
          linear_combination -(q₁.1 - q₂.1) * mul_inv_cancel₀ hξ₁0 - congrArg (ξ₁ * ·) heq)⟩
    exact Prod.ext
      (mul_left_cancel₀ (inv_ne_zero hξ₁0) (neg_injective (add_left_cancel (hy ▸ heq)))) hy
  have hterm1 : #(B + -(ξ₁⁻¹ • B)) = #(B + (-ξ₁) • B) := by
    rw [← card_smul_finset₀ (neg_ne_zero.2 hξ₁0), smul_add, smul_finset_neg, smul_smul, neg_mul,
      mul_inv_cancel₀ hξ₁0, neg_smul_finset (a := (1 : F)), one_smul, neg_neg, add_comm]
  rw [hterm1, sub_eq_add_neg B, ← neg_smul_finset (a := ξ₂)] at htri
  exact ((show #B ^ 3 = #B * #B ^ 2 by ring) ▸ Nat.mul_le_mul_left #B hinj).trans
    (htri.trans_eq (mul_comm _ _))

private lemma pos_of_dyadic_h11 {a M b N₀ : ℕ} (ha : 0 < a)
    (h11 : a ^ 11 ≤ 16000 * M ^ 4 * b ^ 3 * N₀ ^ 4) : 0 < N₀ :=
  Nat.pos_of_ne_zero fun h => by
    rw [h, zero_pow (by decide), mul_zero] at h11
    have : 0 < a ^ 11 := pow_pos ha 11
    omega

/-- Shared all-field Step 4 consequence from `exists_mem_ratioSet_card_add_smul_ge`. -/
private lemma katz_shen_ratioSet_energy_branch {F : Type u} [Field F] [DecidableEq F]
    {A₁ B : Finset F} (hBA : B ⊆ A₁) (hB2 : 2 ≤ #B) (h0 : (0 : F) ∉ A₁) {M N₀ : ℕ}
    (hM_add : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M) (hAM : #A₁ ≤ M)
    (hN₀ : ∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁))
    (h11 : #A₁ ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) :
    #A₁ ^ 14 ≤ 864000 * M ^ 13 ∨ #(ratioSet B) * #A₁ ^ 11 ≤ 864000 * M ^ 12 := by
  have hA_pos : 0 < #A₁ := (show 0 < #B by omega).trans_le (card_le_card hBA)
  have hN₀_pos : 0 < N₀ := pos_of_dyadic_h11 hA_pos h11
  obtain ⟨ξ₀, hξ₀R, hξ₀bd⟩ := exists_mem_ratioSet_card_add_smul_ge hB2
  set R := ratioSet B
  by_cases hcmp : #B ^ 2 ≤ #R
  · left
    have hB2_le : #B ^ 2 ≤ 2 * #(B + ξ₀ • B) := Nat.le_of_mul_le_mul_left
      (by
        have := hξ₀bd.trans (Nat.mul_le_mul_right _ (by omega : #R + #B ^ 2 ≤ 2 * #R))
        linarith) (card_pos.2 ⟨_, hξ₀R⟩)
    have hB3_le : #B ^ 3 ≤ 2 * M * #(B + ξ₀ • B) :=
      calc #B ^ 3 = #B * #B ^ 2 := by ring
        _ ≤ M * (2 * #(B + ξ₀ • B)) := Nat.mul_le_mul ((card_le_card hBA).trans hAM) hB2_le
        _ = 2 * M * #(B + ξ₀ • B) := by ring
    exact card_pow_fourteen_of_slope hBA h0 hM_add hN₀ hN₀_pos h11 hξ₀R hB3_le
  · right
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, rfl⟩ := mem_ratioSet.1 hξ₀R
    have hslope := katz_shen_slope_bound hBA h0 hM_add hN₀ ha hb hc hd hcd
    have hR_le : #R ≤ 2 * #(B + ((a - b) / (c - d)) • B) := Nat.le_of_mul_le_mul_right
      (by
        have := hξ₀bd.trans (Nat.mul_le_mul_right _ (by omega : #R + #B ^ 2 ≤ 2 * #B ^ 2))
        linarith) (by positivity : 0 < #B ^ 2)
    have hB_le_A : #B ≤ #A₁ := card_le_card hBA
    calc #R * #A₁ ^ 11
        ≤ (2 * #(B + ((a - b) / (c - d)) • B)) * (16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) :=
          Nat.mul_le_mul hR_le h11
      _ ≤ (2 * #(B + ((a - b) / (c - d)) • B)) * (16000 * M ^ 4 * #A₁ ^ 3 * N₀ ^ 4) := by gcongr
      _ = 32000 * M ^ 4 * (#A₁ ^ 3 * N₀ ^ 4 * #(B + ((a - b) / (c - d)) • B)) := by ring
      _ ≤ 32000 * M ^ 4 * (27 * M ^ 8) := Nat.mul_le_mul_left _ hslope
      _ = 864000 * M ^ 12 := by ring

/-- Unified zero-free `ZMod p` Katz–Shen disjunction for both `A + A` (`isSub = false`) and
`A - A` (`isSub = true`). -/
private lemma katz_shen_zmod_ne_zero_core {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (h0 : (0 : ZMod p) ∉ A) (isSub : Bool) :
    let M := max (if isSub then #(A - A) else #(A + A)) (#(A * A))
    #A ^ 14 ≤ 3456000 * M ^ 13 ∨ p * #A ^ 11 ≤ 864000 * M ^ 12 := by
  intro M
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact Or.inl (by simp)
  have hAM : #A ≤ M := by
    cases isSub
    · exact (A.card_le_card_add_left hAne).trans (le_max_left _ _)
    · exact (A.card_le_card_sub_left hAne).trans (le_max_left _ _)
  obtain ⟨a₀, B, _, N₀, _, ha₀_ne, hBA, hBne, hN₀, _, _, h11⟩ :=
    exists_dyadic_bucket hAne h0 (le_max_right _ _ : #(A * A) ≤ M)
  let A₁ : Finset (ZMod p) := a₀⁻¹ • A
  have hinv : a₀⁻¹ ≠ 0 := inv_ne_zero ha₀_ne
  have hA₁_card : #A₁ = #A := card_smul_finset₀ hinv A
  have hA₁_0 : (0 : ZMod p) ∉ A₁ := (zero_mem_smul_finset_iff hinv).not.2 h0
  have hA₁_op : #(if isSub then A₁ - A₁ else A₁ + A₁) ≤ M := by
    cases isSub
    · exact (card_add_smul_finset₀ hinv A).trans_le (le_max_left _ _)
    · exact (card_sub_smul_finset₀ hinv A).trans_le (le_max_left _ _)
  have hM_cond : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M := by
    cases isSub
    · exact Or.inl hA₁_op
    · exact Or.inr hA₁_op
  rw [← hA₁_card]
  by_cases hB1 : #B = 1
  · exact Or.inl <| card_pow_of_dyadic_card_one (k := 7) hB1 (hA₁_card ▸ hAne.card_pos)
      (hA₁_card ▸ hAM) hN₀ h11 (by decide)
  · have hB2 : 2 ≤ #B := Nat.lt_of_le_of_ne hBne.card_pos (Ne.symm hB1)
    by_cases hRuniv : ratioSet B = univ
    · exact (katz_shen_ratioSet_energy_branch hBA hB2 hA₁_0 hM_cond (hA₁_card ▸ hAM) hN₀ h11).elim
        (fun hL => Or.inl (hL.trans (Nat.mul_le_mul_right _ (by decide))))
        (fun hR => Or.inr (by rwa [hRuniv, card_univ, ZMod.card] at hR))
    · left
      have hex_out : ∃ k : ℕ, (k : ZMod p) ∉ ratioSet B := by
        obtain ⟨z, hz⟩ : ∃ z : ZMod p, z ∉ ratioSet B := by_contra fun hall =>
          hRuniv (eq_univ_iff_forall.2 fun x => not_not.1 (not_exists.1 hall x))
        exact ⟨z.val, by simpa [ZMod.natCast_zmod_val] using hz⟩
      classical
      let k := Nat.find hex_out
      have hk_out : (k : ZMod p) ∉ ratioSet B := Nat.find_spec hex_out
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 =>
        hk_out (by simpa [hk0] using zero_mem_ratioSet hB2)
      let ξ₀ : ZMod p := ((k - 1 : ℕ) : ZMod p)
      have hξ₀_in : ξ₀ ∈ ratioSet B := not_not.1 (Nat.find_min hex_out (show k - 1 < k by omega))
      have hξ₀_next : ξ₀ + 1 ∉ ratioSet B := by
        rwa [show ξ₀ + 1 = (k : ZMod p) by
          rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, Nat.sub_add_cancel hk_pos]]
      have hN₀_pos : 0 < N₀ := pos_of_dyadic_h11 (hA₁_card ▸ hAne.card_pos) h11
      cases isSub
      · have hB3 := card_cube_le_of_add_notMem_ratioSet (ξ₁ := (1 : ZMod p)) (ξ₂ := ξ₀)
          (by rwa [add_comm])
        rw [one_smul] at hB3
        have hBB : #(B + B) ≤ M := (card_le_card (add_subset_add hBA hBA)).trans hA₁_op
        exact card_pow_fourteen_of_slope hBA hA₁_0 hM_cond hN₀ hN₀_pos h11 hξ₀_in
          (hB3.trans (by gcongr))
      · have hB3 := card_cube_le_of_add_notMem_ratioSet (B := B) (ξ₁ := -1) (ξ₂ := -ξ₀) fun h =>
          hξ₀_next (by simpa [add_comm] using neg_mem_ratioSet h)
        have hBB : #(B + (-1 : ZMod p) • B) ≤ M := by
          rw [neg_smul_finset, one_smul, ← sub_eq_add_neg]
          exact (card_le_card (sub_subset_sub hBA hBA)).trans hA₁_op
        exact card_pow_fourteen_of_slope hBA hA₁_0 hM_cond hN₀ hN₀_pos h11
          (neg_mem_ratioSet hξ₀_in) (hB3.trans (by gcongr))

private lemma katz_shen_zmod_all_core {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (isSub : Bool) :
    let M := max (if isSub then #(A - A) else #(A + A)) (#(A * A))
    (#A ^ 14 ≤ 6000000 * M ^ 13 ∨ p * #A ^ 11 ≤ 1500000 * M ^ 12) ∧
      min (#A ^ 14) (p * #A ^ 12) ≤ 6000000 * M ^ 13 := by
  intro M
  have hAM : #A ≤ M := A.eq_empty_or_nonempty.elim (fun h => by simp [h]) fun hAne => by
    cases isSub
    · exact (A.card_le_card_add_left hAne).trans (le_max_left _ _)
    · exact (A.card_le_card_sub_left hAne).trans (le_max_left _ _)
  have hdisj : #A ^ 14 ≤ 6000000 * M ^ 13 ∨ p * #A ^ 11 ≤ 1500000 * M ^ 12 := by
    by_cases hsmall : #A ≤ 28
    · left
      calc #A ^ 14 = #A * #A ^ 13 := by ring
        _ ≤ 28 * M ^ 13 := Nat.mul_le_mul hsmall (Nat.pow_le_pow_left hAM 13)
        _ ≤ 6000000 * M ^ 13 := Nat.mul_le_mul_right _ (by decide)
    · let A₀ := A.erase 0
      have hsub : A₀ ⊆ A := erase_subset 0 A
      have hM₀ : max (if isSub then #(A₀ - A₀) else #(A₀ + A₀)) (#(A₀ * A₀)) ≤ M := by
        refine max_le ?_ ((card_le_card (mul_subset_mul hsub hsub)).trans (le_max_right _ _))
        cases isSub
        · exact (card_le_card (add_subset_add hsub hsub)).trans (le_max_left _ _)
        · exact (card_le_card (sub_subset_sub hsub hsub)).trans (le_max_left _ _)
      have hpred : #A - 1 ≤ #A₀ := pred_card_le_card_erase
      have h2829 : 28 * #A ≤ 29 * #A₀ := by omega
      rcases katz_shen_zmod_ne_zero_core A₀ (notMem_erase 0 A) isSub with h1 | h2
      · left
        simpa [one_mul] using pow_rescale_le (L := 1) (by decide : 0 < 28) h2829
          (by simpa [one_mul] using h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 13)))
          (by decide : 29 ^ 14 * 3456000 ≤ 6000000 * 28 ^ 14)
      · right
        exact pow_rescale_le (by decide : 0 < 28) h2829
          (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 12)))
          (by decide : 29 ^ 11 * 864000 ≤ 1500000 * 28 ^ 11)
  refine ⟨hdisj, hdisj.elim (fun h1 => (min_le_left _ _).trans h1) fun h2 =>
    (min_le_right _ _).trans ?_⟩
  calc p * #A ^ 12 = (p * #A ^ 11) * #A := by ring
    _ ≤ (1500000 * M ^ 12) * M := Nat.mul_le_mul h2 hAM
    _ = 1500000 * M ^ 13 := by ring
    _ ≤ 6000000 * M ^ 13 := Nat.mul_le_mul_right _ (by decide)

/-- **Unrestricted log-free Katz–Shen sum–product theorem in `ZMod p`**. -/
theorem katz_shen_sum_product {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    (#A ^ 14 ≤ 6000000 * max (#(A + A)) (#(A * A)) ^ 13 ∨
      p * #A ^ 11 ≤ 1500000 * max (#(A + A)) (#(A * A)) ^ 12) ∧
      min (#A ^ 14) (p * #A ^ 12) ≤ 6000000 * max (#(A + A)) (#(A * A)) ^ 13 := by
  simpa using katz_shen_zmod_all_core A false

/-- **Difference-product Katz–Shen theorem in `ZMod p`**. -/
theorem katz_shen_diff_product {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    (#A ^ 14 ≤ 6000000 * max (#(A - A)) (#(A * A)) ^ 13 ∨
      p * #A ^ 11 ≤ 1500000 * max (#(A - A)) (#(A * A)) ^ 12) ∧
      min (#A ^ 14) (p * #A ^ 12) ≤ 6000000 * max (#(A - A)) (#(A * A)) ^ 13 := by
  simpa using katz_shen_zmod_all_core A true

private lemma garaev_sum_product_zmod_max {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    let M := max (#(A + A)) (#(A * A))
    p * #A ≤ 3 * M ^ 2 ∨ #A ^ 4 ≤ 9 * p * M ^ 2 := by
  intro M
  have hgar := garaev_sum_product_all (ZMod p) A
  rw [ZMod.card] at hgar
  have hSP : #(A + A) * #(A * A) ≤ M ^ 2 :=
    (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)).trans_eq (sq M).symm
  exact hgar.imp
    (fun h1 => h1.trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 3 hSP))
    (fun h2 => h2.trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left (9 * p) hSP))

/-- **Explicit `14 / 13` sum–product growth in `ZMod p`** in the Katz–Shen small-set regime
`#A ^ 25 ≤ p ^ 13` and the Garaev large-set regime `p ^ 13 ≤ #A ^ 24 ∧ #A ^ 15 ≤ p ^ 13`
(leaving the narrow intermediate gap `p ^ (13 / 25) < #A < p ^ (13 / 24)` uncovered at exponent
`14 / 13`; see `sum_product_pow_fifteen_le` for seamless all-scale coverage up to `#A ^ 8 ≤ p ^ 7`
at exponent `15 / 14`). -/
theorem katz_shen_pow_fourteen_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (hreg : #A ^ 25 ≤ p ^ 13 ∨ (p ^ 13 ≤ #A ^ 24 ∧ #A ^ 15 ≤ p ^ 13)) :
    #A ^ 14 ≤ 6000000 * max (#(A + A)) (#(A * A)) ^ 13 := by
  set M := max (#(A + A)) (#(A * A))
  have hpow_elim : ∀ {k a b c : ℕ}, k ≠ 0 → a + 13 * b = 14 * k →
      #A ^ a ≤ p ^ 13 → p * #A ^ b ≤ c * M ^ k → c ^ 13 ≤ 6000000 ^ k →
      #A ^ 14 ≤ 6000000 * M ^ 13 := fun {k a b c} hk hab ha hpb hc =>
    le_of_pow_le_pow_left₀ hk (Nat.zero_le _) <|
      calc (#A ^ 14) ^ k = #A ^ a * (#A ^ b) ^ 13 := by
            rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm b 13, hab]
        _ ≤ p ^ 13 * (#A ^ b) ^ 13 := Nat.mul_le_mul_right _ ha
        _ = (p * #A ^ b) ^ 13 := (mul_pow _ _ _).symm
        _ ≤ (c * M ^ k) ^ 13 := Nat.pow_le_pow_left hpb 13
        _ = c ^ 13 * M ^ (13 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 13]
        _ ≤ 6000000 ^ k * M ^ (13 * k) := Nat.mul_le_mul_right _ hc
        _ = (6000000 * M ^ 13) ^ k := by rw [mul_pow, ← pow_mul]
  rcases hreg with hsmall | ⟨hmid1, hmid2⟩
  · exact (katz_shen_sum_product A).1.elim id fun h2 =>
      hpow_elim (k := 12) (a := 25) (b := 11) (by decide) (by decide) hsmall h2 (by decide)
  · rcases garaev_sum_product_zmod_max A with h1 | h2
    · exact hpow_elim (k := 2) (a := 15) (b := 1) (by decide) (by decide) hmid2
        (by simpa [pow_one] using h1) (by decide)
    · rcases Nat.eq_zero_or_pos #A with hA0 | hApos
      · simp [hA0]
      have hpow2 : (#A ^ 14) ^ 2 * #A ^ 24 ≤ (6000000 * M ^ 13) ^ 2 * #A ^ 24 :=
        calc (#A ^ 14) ^ 2 * #A ^ 24 = (#A ^ 4) ^ 13 := by ring
          _ ≤ (9 * p * M ^ 2) ^ 13 := Nat.pow_le_pow_left h2 13
          _ = 9 ^ 13 * p ^ 13 * M ^ 26 := by ring
          _ ≤ 9 ^ 13 * #A ^ 24 * M ^ 26 := by gcongr
          _ ≤ (6000000 ^ 2 * #A ^ 24 * M ^ 26) := by
              have : 9 ^ 13 ≤ 6000000 ^ 2 := by decide
              gcongr
          _ = (6000000 * M ^ 13) ^ 2 * #A ^ 24 := by ring
      exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _)
        (Nat.le_of_mul_le_mul_right hpow2 (by positivity))

/-- **Seamless unified `15 / 14` sum–product theorem across `#A ^ 8 ≤ p ^ 7`**. -/
theorem sum_product_pow_fifteen_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (hA : #A ^ 8 ≤ p ^ 7) :
    #A ^ 15 ≤ 13500000 * max (#(A + A)) (#(A * A)) ^ 14 := by
  have hp : p.Prime := Fact.out
  set M := max (#(A + A)) (#(A * A))
  have hAM : #A ≤ M := A.eq_empty_or_nonempty.elim (fun h => by simp [h]) fun hAne =>
    (A.card_le_card_add_left hAne).trans (le_max_left _ _)
  rcases (katz_shen_sum_product A).1 with h1 | h2
  · calc #A ^ 15 = #A ^ 14 * #A := by ring
      _ ≤ (6000000 * M ^ 13) * M := Nat.mul_le_mul h1 hAM
      _ = 6000000 * M ^ 14 := by ring
      _ ≤ 13500000 * M ^ 14 := Nat.mul_le_mul_right _ (by decide)
  · rcases garaev_sum_product_zmod_max A with h1 | h2'
    · calc #A ^ 15 = #A ^ 8 * #A ^ 7 := by ring
        _ ≤ p ^ 7 * #A ^ 7 := Nat.mul_le_mul_right _ hA
        _ = (p * #A) ^ 7 := by ring
        _ ≤ (3 * M ^ 2) ^ 7 := Nat.pow_le_pow_left h1 7
        _ = 2187 * M ^ 14 := by ring
        _ ≤ 13500000 * M ^ 14 := Nat.mul_le_mul_right _ (by decide)
    · exact Nat.le_of_mul_le_mul_right
        (calc #A ^ 15 * p = #A ^ 4 * (p * #A ^ 11) := by ring
          _ ≤ (9 * p * M ^ 2) * (1500000 * M ^ 12) := Nat.mul_le_mul h2' h2
          _ = (13500000 * M ^ 14) * p := by ring) hp.pos

private lemma bourgain_katz_tao_finiteField_sum_product_ne_zero (F : Type u) [Field F]
    [DecidableEq F] (A₀ : Finset F) (h0 : (0 : F) ∉ A₀) (hA₀ne : A₀.Nonempty) :
    let M₀ := max (#(A₀ + A₀)) (#(A₀ * A₀))
    #A₀ ^ 25 ≤ 1492992000 * M₀ ^ 24 ∨
      ∃ (K : Subfield F) (B₀ : Finset F) (u v : F),
        (K : Set F).Finite ∧
        u ≠ 0 ∧ B₀ ⊆ A₀ ∧ (∀ x ∈ B₀, ∃ y : F, y ∈ K ∧ x = u * y + v) ∧
        (K : Set F).ncard * #A₀ ^ 11 ≤ 864000 * M₀ ^ 12 ∧
        #A₀ ^ 7 ≤ 16000 * M₀ ^ 4 * #B₀ ^ 3 := by
  intro M₀
  have hA₀M₀ : #A₀ ≤ M₀ := (A₀.card_le_card_add_left hA₀ne).trans (le_max_left _ _)
  obtain ⟨a₀, B, j, N₀, _, ha₀_ne, hBA, hBne, hN₀, h2j_N₀, hcube, h11⟩ :=
    exists_dyadic_bucket hA₀ne h0 (le_max_right _ _ : #(A₀ * A₀) ≤ M₀)
  let A₁ : Finset F := a₀⁻¹ • A₀
  have hinv : a₀⁻¹ ≠ 0 := inv_ne_zero ha₀_ne
  have hA₁_card : #A₁ = #A₀ := card_smul_finset₀ hinv A₀
  have hA₁_0 : (0 : F) ∉ A₁ := (zero_mem_smul_finset_iff hinv).not.2 h0
  have hM_cond : #(A₁ + A₁) ≤ M₀ ∨ #(A₁ - A₁) ≤ M₀ :=
    Or.inl ((card_add_smul_finset₀ hinv A₀).trans_le (le_max_left _ _))
  have hN₀_pos : 0 < N₀ := pos_of_dyadic_h11 (hA₁_card ▸ hA₀ne.card_pos) h11
  by_cases hB1 : #B = 1
  · exact Or.inl <| hA₁_card ▸ card_pow_of_dyadic_card_one (k := 18) hB1
      (hA₁_card ▸ hA₀ne.card_pos) (hA₁_card ▸ hA₀M₀) hN₀ h11 (by decide)
  have hB2 : 2 ≤ #B := Nat.lt_of_le_of_ne hBne.card_pos (Ne.symm hB1)
  by_cases hadd : ∃ ξ₁ ∈ ratioSet B, ∃ ξ₂ ∈ ratioSet B, ξ₁ + ξ₂ ∉ ratioSet B
  · obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hsum_out⟩ := hadd
    exact Or.inl <| hA₁_card ▸ card_pow_twentyfive_of_two_slopes hBA hA₁_0 hM_cond hN₀ hN₀_pos
      h2j_N₀ hcube hξ₁ hξ₂ (card_cube_le_of_add_notMem_ratioSet hsum_out)
  by_cases hmul : ∃ ξ₁ ∈ ratioSet B, ∃ ξ₂ ∈ ratioSet B, ξ₁ * ξ₂ ∉ ratioSet B
  · obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hprod_out⟩ := hmul
    have hξ₁0 : ξ₁ ≠ 0 := fun h => hprod_out (by simpa [h] using zero_mem_ratioSet hB2)
    exact Or.inl <| hA₁_card ▸ card_pow_twentyfive_of_two_slopes hBA hA₁_0 hM_cond hN₀ hN₀_pos
      h2j_N₀ hcube (neg_mem_ratioSet hξ₁) (neg_mem_ratioSet hξ₂) <|
      (card_cube_le_of_mul_notMem_ratioSet hξ₁0 hprod_out).trans
        ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans_eq (mul_assoc _ _ _).symm)
  push Not at hadd hmul
  let K : Subfield F :=
    { carrier := (ratioSet B : Set F), zero_mem' := zero_mem_ratioSet hB2,
      one_mem' := one_mem_ratioSet hB2, add_mem' := fun hx hy => hadd _ hx _ hy,
      neg_mem' := neg_mem_ratioSet, mul_mem' := fun hx hy => hmul _ hx _ hy,
      inv_mem' := fun {x} hx => if hx0 : x = 0 then by simpa [hx0] using zero_mem_ratioSet hB2
        else inv_mem_ratioSet hx hx0 }
  rcases katz_shen_ratioSet_energy_branch hBA hB2 hA₁_0 hM_cond (hA₁_card ▸ hA₀M₀) hN₀ h11 with
      hL | hR
  · exact Or.inl <| hA₁_card ▸ ((pow_add #A₁ 14 11).symm ▸
        Nat.mul_le_mul hL (Nat.pow_le_pow_left (hA₁_card ▸ hA₀M₀) 11)).trans <|
      (show 864000 * M₀ ^ 13 * M₀ ^ 11 = 864000 * M₀ ^ 24 by ring) ▸
        Nat.mul_le_mul_right _ (by decide)
  · obtain ⟨c₀, hc₀B, d₀, hd₀B, hcd₀⟩ := one_lt_card.1 (by omega : 1 < #B)
    exact Or.inr ⟨K, a₀ • B, a₀ * (c₀ - d₀), a₀ * d₀, (ratioSet B).finite_toSet,
      mul_ne_zero ha₀_ne (sub_ne_zero.2 hcd₀),
      (smul_finset_subset_smul_finset hBA).trans_eq (by simp [smul_smul, mul_inv_cancel₀ ha₀_ne]),
      fun z hz => by
        obtain ⟨x, hxB, rfl⟩ := mem_smul_finset.1 hz
        exact ⟨(x - d₀) / (c₀ - d₀),
          mem_ratioSet.2 ⟨x, hxB, d₀, hd₀B, c₀, hc₀B, d₀, hd₀B, hcd₀, rfl⟩, by
            linear_combination -a₀ * mul_div_cancel₀ (x - d₀) (sub_ne_zero.2 hcd₀)⟩,
      (show (K : Set F).ncard = #(ratioSet B) from Set.ncard_coe_finset _).symm ▸ hA₁_card ▸ hR,
      card_smul_finset₀ ha₀_ne B ▸ hA₁_card ▸
        card_pow_seven_of_dyadic hBne (hA₁_card ▸ hA₀ne.card_pos) hN₀ h11⟩

/-- **Quantitative `25 / 24` Bourgain–Katz–Tao (2004) sum–product dichotomy** in exact `ℕ` over any
field `F` (specializing directly to every finite field `F`, with `(K : Set F).Finite` certifying
finiteness of the exceptional subfield `K`). This log-free explicit-constant `25 / 24` bound is an
original Katz–Shen (2008)-style ratio-set / `4 / 5` reverse-dyadic proof rather than
Bourgain–Katz–Tao (2004)'s unspecified `1 + ε`. -/
theorem bourgain_katz_tao_finiteField_sum_product (F : Type u) [Field F] [DecidableEq F]
    (A : Finset F) :
    let M := max (#(A + A)) (#(A * A))
    #A ^ 25 ≤ 3000000000 * M ^ 24 ∨
      ∃ (K : Subfield F) (B : Finset F) (u v : F),
        (K : Set F).Finite ∧
        u ≠ 0 ∧ B ⊆ A ∧ (∀ x ∈ B, ∃ y : F, y ∈ K ∧ x = u * y + v) ∧
        (K : Set F).ncard * #A ^ 11 ≤ 1500000 * M ^ 12 ∧
        #A ^ 7 ≤ 20000 * M ^ 4 * #B ^ 3 := by
  intro M
  have hAM : #A ≤ M := A.eq_empty_or_nonempty.elim (fun h => by simp [h]) fun hAne =>
    (A.card_le_card_add_left hAne).trans (le_max_left _ _)
  by_cases hsmall : #A ≤ 36
  · exact Or.inl <| (pow_succ' #A 24 ▸ Nat.mul_le_mul hsmall (Nat.pow_le_pow_left hAM 24)).trans
      (Nat.mul_le_mul_right _ (by decide))
  · let A₀ : Finset F := A.erase 0
    have hsub : A₀ ⊆ A := erase_subset 0 A
    have hM₀ : max (#(A₀ + A₀)) (#(A₀ * A₀)) ≤ M :=
      max_le ((card_le_card (add_subset_add hsub hsub)).trans (le_max_left _ _))
        ((card_le_card (mul_subset_mul hsub hsub)).trans (le_max_right _ _))
    have hA₀_ge : #A - 1 ≤ #A₀ := pred_card_le_card_erase
    have h3637 : 36 * #A ≤ 37 * #A₀ := by omega
    rcases bourgain_katz_tao_finiteField_sum_product_ne_zero F A₀ (notMem_erase 0 A)
        (card_pos.1 (by omega)) with hL | ⟨K, B₀, u, v, hKfin, hu0, hB₀A₀, hline, hK, h7⟩
    · exact Or.inl <| by
        simpa [one_mul] using pow_rescale_le (L := 1) (by decide : 0 < 36) h3637
          (by simpa [one_mul] using hL.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 24)))
          (by decide : 37 ^ 25 * 1492992000 ≤ 3000000000 * 36 ^ 25)
    · refine Or.inr ⟨K, B₀, u, v, hKfin, hu0, hB₀A₀.trans hsub, hline,
        pow_rescale_le (by decide : 0 < 36) h3637
          (hK.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 12)))
          (by decide : 37 ^ 11 * 864000 ≤ 1500000 * 36 ^ 11), ?_⟩
      simpa [one_mul, mul_assoc] using pow_rescale_le (L := 1) (by decide : 0 < 36) h3637
        (by simpa [one_mul, mul_assoc] using
          h7.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 4))))
        (by decide : 37 ^ 7 * 16000 ≤ 20000 * 36 ^ 7)

end Cslib.Combinatorics.Additive
