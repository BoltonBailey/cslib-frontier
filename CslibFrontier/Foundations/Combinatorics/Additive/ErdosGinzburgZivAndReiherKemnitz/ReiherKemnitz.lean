/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Combinatorics.Additive.ErdosGinzburgZivAndReiherKemnitz.ZeroSumCore
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Reiher's Resolution of Kemnitz's Conjecture, Asymmetric Rank-2 EGZ, and Short Zero-Sums

Self-contained, zero-`Real` / zero-`Complex` formalization of C. Reiher's (2007) Chevalley–Warning
congruences, Kemnitz's conjecture (`4 * n - 3`), asymmetric rank-2 EGZ (`2 * m + 2 * n - 3`), and
short zero-sums (`3 * n - 2`) with unit-exact lower bounds.

## Main definitions

* `Cslib.Combinatorics.Additive.zeroSumSubsetsOfCard`: `Finset` of `k`-element zero-sum index
  subsets of a finite sequence.

## Main results

* `Cslib.Combinatorics.Additive.reiher_chevalley_congruence_zero`
* `Cslib.Combinatorics.Additive.reiher_chevalley_congruence_pred`
* `Cslib.Combinatorics.Additive.reiher_kemnitz`
* `Cslib.Combinatorics.Additive.reiher_kemnitz_asymmetric`
* `Cslib.Combinatorics.Additive.exists_no_asymmetric_kemnitz_zero_sum`
* `Cslib.Combinatorics.Additive.exists_no_kemnitz_zero_sum`
* `Cslib.Combinatorics.Additive.short_zero_sum_zmod_prod`
* `Cslib.Combinatorics.Additive.exists_no_short_zero_sum_zmod_prod`
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.Additive

open Finset ZeroSumCore Cslib.ForMathlib.Fin
open AddMonoidAlgebra (single single_pow prod_single one_def single_neg coeff_sum coeff_zero
  coeff_single)
open MvPolynomial (X eval₂Hom eval₂Hom_X' eval₂Hom_monomial support_mul mem_support_iff
  constantCoeff_eq eval_zero as_sum)
open scoped BigOperators Pointwise

universe u

/-- The `Finset` of `k`-element index subsets `I ⊆ Fin m` whose sequence sum vanishes. -/
@[expose] def zeroSumSubsetsOfCard {G : Type u} [AddCommMonoid G] [DecidableEq G] {m : ℕ}
    (k : ℕ) (s : Fin m → G) : Finset (Finset (Fin m)) :=
  (univ.powersetCard k).filter fun I => ∑ i ∈ I, s i = 0

/-- Zero-sum `k`-element subsets of a given ambient subset `W`. -/
private def zeroSumIn {α G : Type*} [AddCommMonoid G] [DecidableEq G]
    (W : Finset α) (k : ℕ) (s : α → G) : Finset (Finset α) :=
  (W.powersetCard k).filter fun I => ∑ i ∈ I, s i = 0

private theorem mem_zeroSumSubsetsOfCard {G : Type*} [AddCommMonoid G] [DecidableEq G] {m k : ℕ}
    {s : Fin m → G} {I : Finset (Fin m)} :
    I ∈ zeroSumSubsetsOfCard k s ↔ #I = k ∧ ∑ i ∈ I, s i = 0 := by
  simp only [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard, subset_univ, true_and]

private theorem mem_zeroSumIn {α G : Type*} [AddCommMonoid G] [DecidableEq G]
    {W : Finset α} {k : ℕ} {s : α → G} {I : Finset α} :
    I ∈ zeroSumIn W k s ↔ (I ⊆ W ∧ #I = k) ∧ ∑ i ∈ I, s i = 0 := by
  simp only [zeroSumIn, mem_filter, mem_powersetCard]

private theorem three_le_of_prime_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : 3 ≤ p := by
  have := (Fact.out : p.Prime).two_le
  omega

private theorem zeroSumIn_univ {G : Type*} [AddCommMonoid G] [DecidableEq G] {m k : ℕ}
    (s : Fin m → G) : zeroSumIn univ k s = zeroSumSubsetsOfCard k s := rfl

private theorem card_zeroSumIn_zero {α G : Type*} [AddCommMonoid G] [DecidableEq G]
    (W : Finset α) (s : α → G) : #(zeroSumIn W 0 s) = 1 := by
  rw [show zeroSumIn W 0 s = {∅} by
    ext I
    simp only [mem_zeroSumIn, card_eq_zero, mem_singleton]
    exact ⟨fun h => h.1.2, fun h => h.symm ▸ ⟨⟨empty_subset W, rfl⟩, sum_empty⟩⟩, card_singleton]

/-- Master 3-equation congruence over `ZMod p × ZMod p` for any subset `W` of size `≥ 3 * p - 2`. -/
private theorem zeroSumIn_alt_congruence {p : ℕ} [Fact p.Prime] {α : Type*}
    {W : Finset α} (hW : 3 * p - 2 ≤ #W) (c : ZMod p) (s : α → ZMod p × ZMod p) :
    ∑ k ∈ (range (#W + 1)).filter (fun k : ℕ => (k : ZMod p) = c),
      (-1 : ZMod p) ^ k * (#(zeroSumIn W k s) : ZMod p) = 0 := by
  classical
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have : CharP (AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p)) p :=
    (Algebra.charP_iff (ZMod p) _ p).mp inferInstance
  let t (j : α) : Fin 3 → ZMod p := ![1, (s j).1, (s j).2]
  let x (i : Fin 3) : AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p) := single (Pi.single i 1) 1 - 1
  let φ := eval₂Hom (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p))) x
  let P (g : Fin 3 → ZMod p) : MvPolynomial (Fin 3) (ZMod p) := 1 - ∏ i, (1 + X i) ^ (g i).val
  have hxpow {i : Fin 3} : x i ^ p = 0 := by
    simp only [x, sub_pow_char, single_pow, one_pow, ← Pi.single_smul, nsmul_eq_mul, mul_one,
      CharP.cast_eq_zero, Pi.single_zero, ← one_def, sub_self]
  have hφP (g : Fin 3 → ZMod p) : φ (P g) = 1 - single g 1 := by
    have hd : ∑ i : Fin 3, (g i).val • (Pi.single i (1 : ZMod p) : Fin 3 → ZMod p) = g :=
      funext fun j => by simp [Finset.sum_apply, ← Pi.single_smul]
    simp only [P, φ, map_sub, map_one, map_prod, map_pow, map_add, eval₂Hom_X', x,
      add_sub_cancel, single_pow, one_pow, prod_single, prod_const_one, hd]
  have hsupp : ∀ S : Finset α, ∀ d ∈ (∏ j ∈ S, P (t j)).support, #S ≤ ∑ i : Fin 3, d i :=
    fun S => Finset.induction_on S (fun _ _ => Nat.zero_le _) fun j S hj ih d hd => by
      rw [prod_insert hj] at hd
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := mem_add.mp (support_mul _ _ hd)
      have h1 : 1 ≤ ∑ i : Fin 3, d₁ i := Nat.pos_of_ne_zero fun h0 => mem_support_iff.mp
        ((show d₁ = 0 from Finsupp.ext fun i => sum_eq_zero_iff.mp h0 i (mem_univ i)) ▸ hd₁)
        (by simp [P, ← constantCoeff_eq, ← eval_zero])
      rw [card_insert_of_notMem hj, sum_congr rfl fun i _ => add_apply d₁ d₂ i, sum_add_distrib]
      exact add_comm 1 #S ▸ Nat.add_le_add h1 (ih d₂ hd₂)
  have hφQ : φ (∏ j ∈ W, P (t j)) = 0 := by
    refine (congrArg φ (as_sum _)).trans <| (map_sum ..).trans <| sum_eq_zero fun d hd => ?_
    have := hsupp W d hd
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := (univ : Finset (Fin 3))) (f := fun _ => p - 1)
      (g := (d ·)) (by simpa [sum_const] using (by omega : 3 * (p - 1) < ∑ i : Fin 3, d i))
    have hi0 : i ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
    rw [eval₂Hom_monomial, Finsupp.prod, prod_eq_zero hi0
      (by rw [← Nat.add_sub_of_le (by omega : p ≤ d i), pow_add, hxpow, zero_mul]), mul_zero]
  have hcoeff : ∑ I ∈ W.powerset.filter (fun I => ∑ j ∈ I, t j = ![c, 0, 0]),
      (-1 : ZMod p) ^ #I = 0 := by
    have hprod : φ (∏ j ∈ W, P (t j)) =
        ∑ I ∈ W.powerset, single (∑ j ∈ I, t j) ((-1 : ZMod p) ^ #I) := by
      rw [map_prod, prod_congr rfl fun j _ => by
        rw [hφP (t j), sub_eq_add_neg, add_comm, ← single_neg], Finset.prod_add]
      exact sum_congr rfl fun I _ => by rw [prod_const_one, mul_one, prod_single, prod_const]
    simpa only [coeff_sum, coeff_zero, _root_.sum_apply, zero_apply, coeff_single,
      Finsupp.single_apply, eq_comm, ← sum_filter] using
      congrArg (·.coeff ![c, 0, 0]) (hprod.symm.trans hφQ)
  have hcond (I : Finset α) : ∑ j ∈ I, t j = ![c, 0, 0] ↔ (#I : ZMod p) = c ∧ ∑ j ∈ I, s j = 0 := by
    simp [funext_iff, Fin.forall_fin_succ, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, t]
  refine (sum_congr rfl fun k _ => (by rw [mul_comm, ← nsmul_eq_mul, ← sum_const] :
      _ = ∑ _I ∈ zeroSumIn W k s, (-1 : ZMod p) ^ k).trans
      (sum_congr rfl fun I hI => (mem_zeroSumIn.mp hI).1.2.symm ▸ rfl)).trans <|
    (sum_biUnion fun _ _ _ _ hne => disjoint_left.mpr fun _ h1 h2 =>
      hne ((mem_zeroSumIn.mp h1).1.2.symm.trans (mem_zeroSumIn.mp h2).1.2)).symm.trans <|
    (sum_congr (by
      ext I
      simp only [mem_biUnion, mem_filter, mem_range, mem_zeroSumIn, mem_powerset, hcond]
      exact ⟨fun ⟨_, ⟨_, h⟩, ⟨hW, hc⟩, hz⟩ => ⟨hW, hc ▸ h, hz⟩,
        fun ⟨hW, hc, hz⟩ => ⟨#I, ⟨Nat.lt_succ_of_le (card_le_card hW), hc⟩, ⟨hW, rfl⟩, hz⟩⟩)
      fun _ _ => rfl).trans hcoeff

/-- Elements `k ≤ r` congruent to `0 mod p` when `(q - 1) * p ≤ r < q * p`. -/
private theorem range_filter_zmod_eq_zero {p r q : ℕ} [Fact p.Prime] (hq : 1 ≤ q)
    (hr1 : (q - 1) * p ≤ r) (hr2 : r < q * p) :
    (range (r + 1)).filter (fun k : ℕ => (k : ZMod p) = 0) = (range q).image (· * p) := by
  ext k
  simp only [mem_filter, mem_range, ZMod.natCast_eq_zero_iff, mem_image]
  exact ⟨fun ⟨hk, ⟨j, hj⟩⟩ => ⟨j, by nlinarith, by linarith⟩, fun ⟨j, hj, h⟩ =>
    ⟨by have := Nat.mul_le_mul_right p (by omega : j ≤ q - 1); omega, h ▸ dvd_mul_left p j⟩⟩

/-- Adding a `none ↦ 0` index splits `(k + 1)`-element zero-sum subsets of `W`. -/
private theorem card_zeroSumIn_option {α G : Type*} [DecidableEq α] [AddCommMonoid G]
    [DecidableEq G] (W : Finset α) (s : α → G) (k : ℕ) :
    #(zeroSumIn (insert none (W.map Function.Embedding.some)) (k + 1) (Option.elim' 0 s)) =
      #(zeroSumIn W (k + 1) s) + #(zeroSumIn W k s) := by
  have hnot : none ∉ W.map Function.Embedding.some := by simp
  have hmap (n : ℕ) :
      #(zeroSumIn (W.map Function.Embedding.some) n (Option.elim' 0 s)) = #(zeroSumIn W n s) := by
    simp only [zeroSumIn, powersetCard_map, filter_map, card_map]
    exact congrArg Finset.card <| filter_congr fun I _ => by simp [mapEmbedding_apply, sum_map]
  rw [zeroSumIn, powersetCard_succ_insert hnot k, filter_union, card_union_of_disjoint
    (disjoint_left.mpr fun I h1 h2 => let ⟨J, _, hJ⟩ := mem_image.mp (filter_subset _ _ h2)
      hnot ((mem_powersetCard.mp (filter_subset _ _ h1)).1 (hJ ▸ mem_insert_self none J))),
    filter_image, card_image_of_injOn fun I₁ hI₁ I₂ hI₂ h => by
      simpa only [erase_insert fun hm => hnot ((mem_powersetCard.mp (filter_subset _ _ hI₁)).1 hm),
        erase_insert fun hm => hnot ((mem_powersetCard.mp (filter_subset _ _ hI₂)).1 hm)] using
        congrArg (·.erase none) h, ← hmap (k + 1), ← hmap k, zeroSumIn, zeroSumIn]
  exact congrArg (_ + ·) <| congrArg Finset.card <| filter_congr fun I hI => by
    rw [sum_insert fun h => hnot ((mem_powersetCard.mp hI).1 h), Option.elim'_none, zero_add]

/-- For `W` of size `3 * p - 2` or `3 * p - 1` (odd prime `p`), `1 - N_p + N_{2p} = 0` mod `p`. -/
private theorem chevalley_congruence_3p_sub {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {α : Type*} (s : α → ZMod p × ZMod p) (W : Finset α)
    (hW1 : 3 * p - 2 ≤ #W) (hW2 : #W < 3 * p) :
    (1 : ZMod p) - (#(zeroSumIn W p s) : ZMod p) + (#(zeroSumIn W (2 * p) s) : ZMod p) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 := three_le_of_prime_ne_two hp
  have hcw := zeroSumIn_alt_congruence hW1 0 s
  rw [range_filter_zmod_eq_zero (q := 3) (by omega) (by omega) hW2,
    sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp_prime.pos h),
    sum_range_succ, sum_range_succ, sum_range_one, zero_mul, one_mul, pow_zero, one_mul,
    card_zeroSumIn_zero, Nat.cast_one, (hp_prime.odd_of_ne_two hp).neg_one_pow,
    (even_two_mul p).neg_one_pow, neg_one_mul, one_mul] at hcw
  linear_combination hcw

/-- Appending `(0, 0)` to a `(3 * p - 3)`-element subset `W` gives the 5-term congruence
`1 - N_p(W) - N_{p-1}(W) + N_{2p}(W) + N_{2p-1}(W) = 0` in `ZMod p`. -/
private theorem chevalley_congruence_3p_sub_three {p m : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (s : Fin m → ZMod p × ZMod p) (W : Finset (Fin m)) (hW : #W = 3 * p - 3) :
    (1 : ZMod p) - (#(zeroSumIn W p s) : ZMod p) - (#(zeroSumIn W (p - 1) s) : ZMod p) +
      (#(zeroSumIn W (2 * p) s) : ZMod p) + (#(zeroSumIn W (2 * p - 1) s) : ZMod p) = 0 := by
  have hp3 := three_le_of_prime_ne_two hp
  have hcard : #(insert none (W.map Function.Embedding.some)) = 3 * p - 2 := by
    rw [card_insert_of_notMem (by simp), card_map, hW]
    omega
  have hcw := chevalley_congruence_3p_sub hp (Option.elim' 0 s)
    (insert none (W.map Function.Embedding.some)) (by omega) (by omega)
  have h1 := card_zeroSumIn_option W s (p - 1)
  have h2 := card_zeroSumIn_option W s (2 * p - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * p)] at h2
  rw [h1, h2, Nat.cast_add, Nat.cast_add] at hcw
  linear_combination hcw

/-- **Reiher's Chevalley–Warning `0 mod p` Congruence (2007):** for every odd prime `p` and every
sequence `s` of length `4 * p - 3` in `ZMod p × ZMod p`, `1 - N_p + N_{2p} - N_{3p} = 0` in
`ZMod p`. -/
theorem reiher_chevalley_congruence_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (s : Fin (4 * p - 3) → ZMod p × ZMod p) :
    (1 : ZMod p) - (#(zeroSumSubsetsOfCard p s) : ZMod p) +
      (#(zeroSumSubsetsOfCard (2 * p) s) : ZMod p) -
      (#(zeroSumSubsetsOfCard (3 * p) s) : ZMod p) = 0 := by
  have hp3 := three_le_of_prime_ne_two hp
  have hodd := (Fact.out : p.Prime).odd_of_ne_two hp
  have hcw := zeroSumIn_alt_congruence (W := univ) (by simp; omega) 0 s
  rw [card_univ, Fintype.card_fin,
    range_filter_zmod_eq_zero (q := 4) (by omega) (by omega) (by omega),
    sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos h),
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, zero_mul, card_zeroSumIn_zero]
    at hcw
  simp only [one_mul, pow_zero, Nat.cast_one, hodd.neg_one_pow, (even_two_mul p).neg_one_pow,
    ((by decide : Odd 3).mul hodd).neg_one_pow, neg_one_mul, zeroSumIn_univ] at hcw
  linear_combination hcw

/-- **Reiher's Chevalley–Warning `(p - 1) mod p` Congruence (2007):** for every odd prime `p` and
every sequence `s` of length `4 * p - 3` in `ZMod p × ZMod p`,
`N_{p - 1} - N_{2p - 1} + N_{3p - 1} = 0` in `ZMod p`. -/
theorem reiher_chevalley_congruence_pred {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (s : Fin (4 * p - 3) → ZMod p × ZMod p) :
    (#(zeroSumSubsetsOfCard (p - 1) s) : ZMod p) -
      (#(zeroSumSubsetsOfCard (2 * p - 1) s) : ZMod p) +
      (#(zeroSumSubsetsOfCard (3 * p - 1) s) : ZMod p) = 0 := by
  have hp3 := three_le_of_prime_ne_two hp
  obtain ⟨t, ht⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  have hcw := zeroSumIn_alt_congruence (W := univ) (by simp; omega) (-1) s
  rw [card_univ, Fintype.card_fin, show (range (4 * p - 3 + 1)).filter
      (fun k : ℕ => (k : ZMod p) = -1) = {p - 1, 2 * p - 1, 3 * p - 1} by
    ext k
    simp only [mem_filter, mem_range, mem_insert, mem_singleton, eq_neg_iff_add_eq_zero,
      ← Nat.cast_succ, ZMod.natCast_eq_zero_iff]
    exact ⟨fun ⟨hk, j, hj⟩ => by
        rcases j with _ | _ | _ | _ | j <;> first | omega | nlinarith [show k + 1 < 4 * p by omega],
      fun h => by rcases h with rfl | rfl | rfl <;> exact ⟨by omega,
        by first | exact ⟨1, by omega⟩ | exact ⟨2, by omega⟩ | exact ⟨3, by omega⟩⟩⟩,
    sum_insert (by grind), sum_insert (by grind), sum_singleton, Even.neg_one_pow ⟨t, by omega⟩,
    Odd.neg_one_pow ⟨2 * t, by omega⟩, Even.neg_one_pow ⟨3 * t + 1, by omega⟩] at hcw
  simpa only [zeroSumIn_univ, one_mul, neg_one_mul, sub_eq_add_neg, add_assoc] using hcw

/-- Lucas congruence `Nat.choose a k ≡ q [MOD p]` when `k ≤ a`, `a - k = p`, `a = q * p + rem`. -/
private theorem choose_sub_prime_cast {p a k q rem : ℕ} [Fact p.Prime]
    (hle : k ≤ a) (hsub : a - k = p) (heq : a = q * p + rem) (hrem : rem < p) :
    (Nat.choose a k : ZMod p) = (q : ZMod p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rw [← Nat.choose_symm hle, hsub, heq]
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := q * p + rem) (k := p) (p := p)
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem, add_comm (q * p),
    Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hrem, zero_add, Nat.mod_self,
    Nat.div_self hp_pos, Nat.choose_zero_right, Nat.choose_one_right, one_mul] at hmod
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr (by rwa [add_comm rem] at hmod)

/-- Double-counting zero-sum `k`-subsets contained in `r`-element subsets `W ⊆ Fin m`. -/
private theorem sum_card_zeroSumIn {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {m r k : ℕ} (hkr : k ≤ r) (s : Fin m → G) :
    ∑ W ∈ (univ : Finset (Fin m)).powersetCard r, #(zeroSumIn W k s) =
      Nat.choose (m - k) (r - k) * #(zeroSumSubsetsOfCard k s) := by
  rw [sum_congr rfl fun W _ => by
      rw [show zeroSumIn W k s = (zeroSumSubsetsOfCard k s).filter (· ⊆ W) by
        ext I
        simp only [mem_zeroSumIn, mem_filter, mem_zeroSumSubsetsOfCard]
        tauto, card_filter], sum_comm]
  refine (sum_congr rfl fun I hI => ?_).trans (by rw [sum_const, smul_eq_mul, mul_comm])
  have hIcard := (mem_zeroSumSubsetsOfCard.mp hI).1
  rw [← card_filter]
  exact (card_bij (t := (univ \ I).powersetCard (r - k)) (fun W _ => W \ I)
    (fun W hW => mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ W) Subset.rfl, by
      rw [card_sdiff_of_subset (mem_filter.mp hW).2,
        (mem_powersetCard.mp (mem_filter.mp hW).1).2, hIcard]⟩)
    (fun _ h₁ _ h₂ h => by
      rw [← sdiff_union_of_subset (mem_filter.mp h₁).2, h,
        sdiff_union_of_subset (mem_filter.mp h₂).2])
    fun T hT => let ⟨hTs, hTc⟩ := mem_powersetCard.mp hT
      have hd : _root_.Disjoint T I := (subset_sdiff.mp hTs).2
      ⟨T ∪ I, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        (card_union_of_disjoint hd).trans (by omega)⟩, subset_union_right⟩,
        union_sdiff_cancel_right hd⟩).trans (by
      rw [card_powersetCard, card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin,
        hIcard])

/-- Double-counting disjoint pairs `(J, K) ∈ Z_a × Z_b` both by `J` and by `J ∪ K`. -/
private theorem sum_card_zeroSumIn_compl_eq_union {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m a b : ℕ} (s : Fin m → G) :
    ∑ J ∈ zeroSumSubsetsOfCard a s, #(zeroSumIn (univ \ J) b s) =
      ∑ U ∈ zeroSumSubsetsOfCard (a + b) s, #(zeroSumIn U b s) := by
  rw [← card_sigma, ← card_sigma]
  refine card_bij (fun p _ => ⟨p.1 ∪ p.2, p.2⟩)
    (fun ⟨J, K⟩ hp => by
      simp only [mem_sigma, mem_zeroSumSubsetsOfCard, mem_zeroSumIn] at hp ⊢
      have hd : _root_.Disjoint J K := disjoint_sdiff.mono_right hp.2.1.1
      exact ⟨⟨by rw [card_union_of_disjoint hd, hp.1.1, hp.2.1.2],
        by rw [sum_union hd, hp.1.2, hp.2.2, add_zero]⟩, ⟨subset_union_right, hp.2.1.2⟩, hp.2.2⟩)
    (fun ⟨J₁, K₁⟩ hp₁ ⟨J₂, K₂⟩ hp₂ h => by
      simp only [mem_sigma, mem_zeroSumIn] at hp₁ hp₂
      rcases (by simpa only [Sigma.mk.inj_iff, heq_eq_eq] using h :
        J₁ ∪ K₁ = J₂ ∪ K₂ ∧ K₁ = K₂) with ⟨hu, rfl⟩
      exact Sigma.ext (by
        rw [← union_sdiff_cancel_right (disjoint_sdiff.mono_right hp₁.2.1.1), hu,
          union_sdiff_cancel_right (disjoint_sdiff.mono_right hp₂.2.1.1)]) HEq.rfl)
    fun ⟨U, K⟩ hp => by
      simp only [mem_sigma, mem_zeroSumSubsetsOfCard, mem_zeroSumIn] at hp
      exact ⟨⟨U \ K, K⟩, mem_sigma.mpr ⟨mem_zeroSumSubsetsOfCard.mpr
        ⟨(card_sdiff_of_subset hp.2.1.1).trans (by omega),
          by rw [sum_sdiff_eq_sub hp.2.1.1, hp.1.2, hp.2.2, sub_self]⟩,
        mem_zeroSumIn.mpr ⟨⟨subset_sdiff.mpr ⟨subset_univ K, sdiff_disjoint.symm⟩, hp.2.1.2⟩,
          hp.2.2⟩⟩, by simp only [sdiff_union_of_subset hp.2.1.1]⟩

/-- Odd prime case of Reiher's (2007) resolution of Kemnitz's conjecture. -/
private theorem reiher_kemnitz_prime_odd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (s : Fin (4 * p - 3) → ZMod p × ZMod p) :
    ∃ I : Finset (Fin (4 * p - 3)), #I = p ∧ ∑ i ∈ I, s i = 0 := by
  have hp3 := three_le_of_prime_ne_two hp
  by_contra hno
  have hNp (W : Finset _) : zeroSumIn W p s = ∅ := eq_empty_iff_forall_notMem.mpr fun I h =>
    hno ⟨I, (mem_zeroSumIn.mp h).1.2, (mem_zeroSumIn.mp h).2⟩
  have hneg : ∀ W : Finset (Fin (4 * p - 3)), 3 * p - 2 ≤ #W → #W < 3 * p →
      (#(zeroSumIn W (2 * p) s) : ZMod p) = -1 := fun W hW1 hW2 => by
    have hcw := chevalley_congruence_3p_sub hp s W hW1 hW2
    rw [hNp W, card_empty, Nat.cast_zero, sub_zero] at hcw
    linear_combination hcw
  have hN3p0 : zeroSumSubsetsOfCard (3 * p) s = ∅ := eq_empty_iff_forall_notMem.mpr fun V hV => by
    have ⟨hVc, hVs⟩ := mem_zeroSumSubsetsOfCard.mp hV
    obtain ⟨v, hv⟩ : V.Nonempty := by finset_card
    have hneg1 := hneg (V.erase v) (by finset_card) (by finset_card)
    rw [eq_empty_iff_forall_notMem.mpr fun K hK => let ⟨⟨hKs, hKc⟩, hKz⟩ := mem_zeroSumIn.mp hK
      hno ⟨V \ K, by finset_card, by
        rw [sum_sdiff_eq_sub (hKs.trans (erase_subset v V)), hVs, hKz, sub_self]⟩,
      card_empty, Nat.cast_zero] at hneg1
    exact one_ne_zero (by linear_combination hneg1 : (1 : ZMod p) = 0)
  have hN2p : (#(zeroSumSubsetsOfCard (2 * p) s) : ZMod p) = -1 := by
    have hcw := reiher_chevalley_congruence_zero hp s
    rw [show zeroSumSubsetsOfCard p s = ∅ from hNp univ, hN3p0, card_empty, Nat.cast_zero] at hcw
    linear_combination hcw
  have hdc := congrArg (Nat.cast (R := ZMod p))
    (sum_card_zeroSumIn_compl_eq_union (a := p - 1) (b := 2 * p) s)
  have hJc : ∀ J ∈ zeroSumSubsetsOfCard (p - 1) s, #(univ \ J) = 3 * p - 2 := fun J hJ => by
    rw [card_sdiff_of_subset (subset_univ J), card_univ, Fintype.card_fin,
      (mem_zeroSumSubsetsOfCard.mp hJ).1]
    omega
  rw [show p - 1 + 2 * p = 3 * p - 1 by omega, Nat.cast_sum, Nat.cast_sum,
    sum_congr rfl fun J hJ => hneg (univ \ J) (hJc J hJ ▸ le_rfl) (hJc J hJ ▸ by omega),
    sum_congr rfl fun U hU => hneg U
      ((Nat.sub_le_sub_left (by decide : 1 ≤ 2) (3 * p)).trans_eq
        (mem_zeroSumSubsetsOfCard.mp hU).1.symm)
      ((mem_zeroSumSubsetsOfCard.mp hU).1.trans_lt (Nat.sub_lt (by omega) one_pos)),
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_neg_one, mul_neg_one] at hdc
  have hN2pm1 : (#(zeroSumSubsetsOfCard (2 * p - 1) s) : ZMod p) =
      2 * (#(zeroSumSubsetsOfCard (p - 1) s) : ZMod p) := by
    linear_combination -(reiher_chevalley_congruence_pred hp s) + hdc
  have hsum_W := sum_eq_zero (s := (univ : Finset (Fin (4 * p - 3))).powersetCard (3 * p - 3))
    (f := fun W => (1 : ZMod p) - (#(zeroSumIn W (p - 1) s) : ZMod p) +
      (#(zeroSumIn W (2 * p) s) : ZMod p) + (#(zeroSumIn W (2 * p - 1) s) : ZMod p)) fun W hW => by
    have hcw := chevalley_congruence_3p_sub_three hp s W (mem_powersetCard.mp hW).2
    rwa [hNp W, card_empty, Nat.cast_zero, sub_zero] at hcw
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    sum_card_zeroSumIn (by omega) s, sum_card_zeroSumIn (by omega) s,
    sum_card_zeroSumIn (by omega) s, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    choose_sub_prime_cast (q := 3) (rem := p - 3) (by omega) (by omega) (by omega) (by omega),
    choose_sub_prime_cast (q := 2) (rem := p - 2) (by omega) (by omega) (by omega) (by omega),
    choose_sub_prime_cast (q := 1) (rem := p - 3) (by omega) (by omega) (by omega) (by omega),
    choose_sub_prime_cast (q := 1) (rem := p - 2) (by omega) (by omega) (by omega) (by omega),
    Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_one, hN2p, hN2pm1] at hsum_W
  have h2 : (2 : ZMod p) = 0 := by linear_combination hsum_W
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by rwa [Nat.cast_ofNat]))
  omega

/-- General `Finset`-indexed version of Reiher's theorem `s(ZMod n × ZMod n) = 4 * n - 3`. -/
private theorem reiher_kemnitz_finset {n : ℕ} (hn : 1 ≤ n) :
    ∀ (α : Type u) (S : Finset α), 4 * n - 3 ≤ #S → ∀ s : α → ZMod n × ZMod n,
      ∃ I ⊆ S, #I = n ∧ ∑ i ∈ I, s i = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α S hS s
    classical
    by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #S)
      exact ⟨{x}, singleton_subset_iff.mpr hx, card_singleton x, Subsingleton.elim _ _⟩
    · by_cases hpr : n.Prime
      · by_cases hn2 : n = 2
        · subst hn2
          obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hne, hseq⟩ := Fintype.exists_ne_map_eq_of_card_lt
            (fun i : S => s i.val) (by simp [Fintype.card_prod]; omega)
          exact ⟨{x, y}, insert_subset hx (singleton_subset_iff.mpr hy),
            card_pair fun h => hne (Subtype.ext h), (sum_pair fun h => hne (Subtype.ext h)).trans
              (hseq ▸ (by decide : ∀ v : ZMod 2 × ZMod 2, v + v = 0) (s y))⟩
        · have : Fact n.Prime := ⟨hpr⟩
          exact lift_fin_subsequence (P := fun c v => c = n ∧ v = 0) hS s
            (reiher_kemnitz_prime_odd hn2)
      · obtain ⟨a, ha, ⟨b, rfl⟩⟩ := Nat.exists_prime_and_dvd hn1
        have ha1 := ha.one_le
        have hb2 : 2 ≤ b := by rcases b with _ | _ | b <;> simp_all
        let s_a (i : α) : ZMod a × ZMod a :=
          (ZMod.castHom (dvd_mul_right a b) (ZMod a) (s i).1,
            ZMod.castHom (dvd_mul_right a b) (ZMod a) (s i).2)
        obtain ⟨𝒜, h𝒜c, h𝒜d, h𝒜⟩ := extract_disjoint_blocks
          (fun I => #I = a ∧ ∑ i ∈ I, s_a i = 0) a (fun _ h => card_pos.mp (by omega))
          (fun _ h => h.1.le) S (4 * b - 3) (4 * a - 3)
          (fun R _ hR => ih a (lt_mul_of_one_lt_right ha.pos (by omega)) ha1 α R hR s_a) (by
            have : (4 * b - 3) * a = 4 * (a * b) - 3 * a := by
              rw [Nat.sub_mul, mul_assoc, mul_comm b a]
            have : 4 * a ≤ 4 * (a * b) := by nlinarith
            omega)
        obtain ⟨ℬ, hℬs, hℬc, hℬz⟩ := ih b (lt_mul_of_one_lt_left (by omega) ha.one_lt) (by omega)
          (Finset α) 𝒜 (h𝒜c ▸ le_rfl) fun I =>
            (↑((∑ i ∈ I, (s i).1.val) / a), ↑((∑ i ∈ I, (s i).2.val) / a))
        exact ⟨ℬ.biUnion id, biUnion_subset.mpr fun I h => (h𝒜 I (hℬs h)).1,
          by rw [card_biUnion_const (h𝒜d.mono hℬs) fun I h => (h𝒜 I (hℬs h)).2.1, hℬc, mul_comm],
          zmod_prod_sum_biUnion_eq_zero ha1 (by omega) (by omega) ℬ (h𝒜d.mono hℬs) s
            (fun I h => (h𝒜 I (hℬs h)).2.2) hℬz⟩

/-- **Reiher's Theorem (2007) — Resolution of Kemnitz's Conjecture:** for every `n ≥ 1`, every
sequence of `4 * n - 3` elements in `ZMod n × ZMod n` contains a length-`n` zero-sum subsequence. -/
theorem reiher_kemnitz {n : ℕ} (hn : 1 ≤ n) (s : Fin (4 * n - 3) → ZMod n × ZMod n) :
    ∃ I : Finset (Fin (4 * n - 3)), #I = n ∧ ∑ i ∈ I, s i = 0 :=
  let ⟨I, _, hI⟩ := reiher_kemnitz_finset hn (Fin (4 * n - 3)) univ
    (by simp only [card_univ, Fintype.card_fin, le_refl]) s
  ⟨I, hI⟩

/-- **Asymmetric Rank-`2` Erdős–Ginzburg–Ziv Upper Bound (`2 * m + 2 * n - 3`):** whenever
`1 ≤ m`, `1 ≤ n`, and `m ∣ n`, every sequence of `2 * m + 2 * n - 3` elements in `ZMod m × ZMod n`
contains a length-`n` zero-sum subsequence (paired with `exists_no_asymmetric_kemnitz_zero_sum`). -/
theorem reiher_kemnitz_asymmetric {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hdvd : m ∣ n)
    (s : Fin (2 * m + 2 * n - 3) → ZMod m × ZMod n) :
    ∃ I : Finset (Fin (2 * m + 2 * n - 3)), #I = n ∧ ∑ i ∈ I, s i = 0 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk1 : 1 ≤ k := Nat.pos_of_mul_pos_left (by omega : 0 < m * k)
  let s_m : Fin (2 * m + 2 * (m * k) - 3) → ZMod m × ZMod m :=
    fun i => ((s i).1, ZMod.castHom (dvd_mul_right m k) (ZMod m) (s i).2)
  obtain ⟨𝒜, h𝒜c, h𝒜d, h𝒜⟩ := extract_disjoint_blocks (fun I => #I = m ∧ ∑ i ∈ I, s_m i = 0) m
    (fun _ h => card_pos.mp (by omega)) (fun _ h => h.1.le) univ (2 * k - 1) (4 * m - 3)
    (fun R _ hR => reiher_kemnitz_finset hm _ R hR s_m) (by
      have : (2 * k - 1) * m = 2 * (m * k) - m := by
        rw [Nat.sub_mul, mul_assoc, mul_comm k m, one_mul]
      have := Nat.le_mul_of_pos_right m hk1
      simp only [card_univ, Fintype.card_fin]
      omega)
  obtain ⟨ℬ, hℬs, hℬc, hℬz⟩ := ZMod.erdos_ginzburg_ziv (s := 𝒜)
    (fun I => (((∑ i ∈ I, (s i).2.val) / m : ℕ) : ZMod k)) (h𝒜c ▸ le_rfl)
  exact ⟨ℬ.biUnion id,
    by rw [card_biUnion_const (h𝒜d.mono hℬs) fun I h => (h𝒜 I (hℬs h)).2.1, hℬc, mul_comm],
    Prod.ext
      (by rw [Prod.fst_sum, Prod.fst_zero, sum_biUnion (t := id) (h𝒜d.mono hℬs)]
          exact sum_eq_zero fun I h => by
            simpa [Prod.fst_sum] using congrArg Prod.fst (h𝒜 I (hℬs h)).2.2)
      (by rw [Prod.snd_sum, Prod.snd_zero]
          exact zmod_mul_sum_biUnion_eq_zero hm hk1 ℬ (h𝒜d.mono hℬs) (fun i => (s i).2)
            (fun I h => by simpa [s_m, Prod.snd_sum] using congrArg Prod.snd (h𝒜 I (hℬs h)).2.2)
            hℬz)⟩

/-- Explicit 4-block witness `(0, 0)^{n-1} (0, 1)^{n-1} (1, 0)^{m-1} (1, 1)^{m-1}` in
`ZMod m × ZMod n`. -/
private def kemnitzWitness (m n : ℕ) : Fin (2 * m + 2 * n - 4) → ZMod m × ZMod n := fun i =>
  if i.val < n - 1 then (0, 0)
  else if i.val < 2 * n - 2 then (0, 1)
  else if i.val < 2 * n - 2 + (m - 1) then (1, 0)
  else (1, 1)

private theorem sum_kemnitzWitness_ne_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (I : Finset (Fin (2 * m + 2 * n - 4))) (hI : #I = n) :
    ∑ i ∈ I, kemnitzWitness m n i ≠ 0 := by
  let I₀₀ := I.filter fun i => i.val < n - 1
  let I₀₁ := I.filter fun i => n - 1 ≤ i.val ∧ i.val < 2 * n - 2
  let I₁₀ := I.filter fun i => 2 * n - 2 ≤ i.val ∧ i.val < 2 * n - 2 + (m - 1)
  let I₁₁ := I.filter fun i => 2 * n - 2 + (m - 1) ≤ i.val
  have hle (P : Fin (2 * m + 2 * n - 4) → Prop) [DecidablePred P] :=
    card_le_card (filter_subset_filter P (subset_univ I))
  have hc₀₀ : #I₀₀ ≤ n - 1 := (hle _).trans_eq (Fin.card_filter_val_lt_of_le (by omega))
  have hc₀₁ : #I₀₁ ≤ n - 1 :=
    ((hle _).trans_eq (Fin.card_filter_val_Ico (by omega))).trans (by omega)
  have hc₁₀ : #I₁₀ ≤ m - 1 :=
    ((hle _).trans_eq (Fin.card_filter_val_Ico (by omega))).trans (by omega)
  have hc₁₁ : #I₁₁ ≤ m - 1 := ((hle _).trans_eq (card_filter_le_val _)).trans (by omega)
  have htot : #I₀₀ + #I₀₁ + #I₁₀ + #I₁₁ = n := (by
    simp only [I₀₀, I₀₁, I₁₀, I₁₁, card_filter, ← sum_add_distrib]
    rw [card_eq_sum_ones I]
    exact sum_congr rfl fun i _ => by split_ifs <;> omega : #I₀₀ + #I₀₁ + #I₁₀ + #I₁₁ = #I).trans hI
  intro hsum
  have hfst : ∑ i ∈ I, (kemnitzWitness m n i).1 = ((#I₁₀ + #I₁₁ : ℕ) : ZMod m) := by
    simp only [I₁₀, I₁₁, Nat.cast_add, ← sum_boole, ← sum_add_distrib, kemnitzWitness]
    exact sum_congr rfl fun i _ => by
      split_ifs <;> first | exact (add_zero _).symm | exact (zero_add _).symm | omega
  have hsnd : ∑ i ∈ I, (kemnitzWitness m n i).2 = ((#I₀₁ + #I₁₁ : ℕ) : ZMod n) := by
    simp only [I₀₁, I₁₁, Nat.cast_add, ← sum_boole, ← sum_add_distrib, kemnitzWitness]
    exact sum_congr rfl fun i _ => by
      split_ifs <;> first | exact (add_zero _).symm | exact (zero_add _).symm | omega
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero, hfst, hsnd,
    ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff] at hsum
  rcases eq_zero_or_eq_of_dvd_of_lt hsum.1 (by omega) with hx | hx <;>
    rcases eq_zero_or_eq_of_dvd_of_lt hsum.2 (by omega) with hy | hy <;> omega

/-- Unit-exact `2 * m + 2 * n - 4` asymmetric rank-2 Kemnitz lower bound: for all `1 ≤ m` and
`2 ≤ n` (without needing `m ∣ n`), `(0, 0)^{n-1} (0, 1)^{n-1} (1, 0)^{m-1} (1, 1)^{m-1}` avoids
length-`n` zero-sum subsequences in `ZMod m × ZMod n`. -/
theorem exists_no_asymmetric_kemnitz_zero_sum {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    ∃ s : Fin (2 * m + 2 * n - 4) → ZMod m × ZMod n,
      ∀ I : Finset (Fin (2 * m + 2 * n - 4)), #I = n → ∑ i ∈ I, s i ≠ 0 :=
  ⟨kemnitzWitness m n, sum_kemnitzWitness_ne_zero hm hn⟩

/-- Unit-exact `4 * n - 4` Kemnitz lower bound: for every `n ≥ 2`, `n - 1` copies each of
`(0, 0), (1, 0), (0, 1), (1, 1)` contain no length-`n` zero-sum subsequence. -/
theorem exists_no_kemnitz_zero_sum {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : Fin (4 * n - 4) → ZMod n × ZMod n,
      ∀ I : Finset (Fin (4 * n - 4)), #I = n → ∑ i ∈ I, s i ≠ 0 := by
  rw [show 4 * n - 4 = 2 * n + 2 * n - 4 by omega]
  exact exists_no_asymmetric_kemnitz_zero_sum (by omega : 1 ≤ n) hn

/-- **Short Zero-Sum Upper Bound `η(ZMod n × ZMod n) ≤ 3 * n - 2`:** for every `n ≥ 1`, every
`(3 * n - 2)`-sequence in `ZMod n × ZMod n` contains a nonempty zero-sum subsequence of length at
most `n` (paired with the matching `3 * n - 3` lower bound `exists_no_short_zero_sum_zmod_prod`). -/
theorem short_zero_sum_zmod_prod {n : ℕ} (hn : 1 ≤ n) (s : Fin (3 * n - 2) → ZMod n × ZMod n) :
    ∃ I : Finset (Fin (3 * n - 2)), I.Nonempty ∧ #I ≤ n ∧ ∑ i ∈ I, s i = 0 := by
  obtain ⟨J, hJcard, hJsum⟩ := reiher_kemnitz hn (zeroPad (4 * n - 3) s)
  obtain ⟨I, hIne, hIle, hIsum⟩ := exists_subset_of_zeroPad (by omega) s J (by omega)
  exact ⟨I, hIne, hIle.trans_eq hJcard, hIsum.trans hJsum⟩

/-- Unit-exact `3 * n - 3` short zero-sum lower bound: `n - 1` copies each of
`(0, 1), (1, 0), (1, 1)` contain no nonempty zero-sum subsequence of length `≤ n`. -/
theorem exists_no_short_zero_sum_zmod_prod {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : Fin (3 * n - 3) → ZMod n × ZMod n,
      ∀ I : Finset (Fin (3 * n - 3)), I.Nonempty → #I ≤ n → ∑ i ∈ I, s i ≠ 0 := by
  let shift : Fin (3 * n - 3) ↪ Fin (2 * n + 2 * n - 4) :=
    ⟨fun j => ⟨n - 1 + j.val, by omega⟩, fun _ _ h => Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩
  refine ⟨fun j => kemnitzWitness n n (shift j), fun I hIne hIle hsum => ?_⟩
  have hIpos : 1 ≤ #I := card_pos.mpr hIne
  let Z₀ : Finset (Fin (2 * n + 2 * n - 4)) := univ.filter fun i => i.val < n - #I
  have hdisj : _root_.Disjoint Z₀ (I.map shift) := disjoint_left.mpr fun i hiZ hiM => by
    obtain ⟨j, -, rfl⟩ := mem_map.mp hiM
    have : n - 1 + j.val < n - #I := (mem_filter.mp hiZ).2
    omega
  apply sum_kemnitzWitness_ne_zero (by omega) hn (Z₀ ∪ I.map shift) (by
    rw [card_union_of_disjoint hdisj, Fin.card_filter_val_lt_of_le (by omega), card_map]
    omega)
  rw [sum_union hdisj, sum_map, sum_eq_zero fun i hi => by
      have hlt : i.val < n - 1 := lt_of_lt_of_le (mem_filter.mp hi).2 (by omega)
      simp only [kemnitzWitness, hlt, ↓reduceIte, Prod.mk_eq_zero, and_self], zero_add, hsum]

end Cslib.Combinatorics.Additive
