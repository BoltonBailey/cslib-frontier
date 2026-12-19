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
import CslibFrontier.Tactic.TotalDegree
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
open scoped BigOperators

universe u

/-- The `Finset` of `k`-element index subsets `I ⊆ Fin m` whose sequence sum vanishes. -/
@[expose] def zeroSumSubsetsOfCard {G : Type u} [AddCommMonoid G] [DecidableEq G] {m : ℕ}
    (k : ℕ) (s : Fin m → G) : Finset (Finset (Fin m)) :=
  (univ.powersetCard k).filter fun I => ∑ i ∈ I, s i = 0

/-- Zero-sum `k`-element subsets of a given ambient subset `W ⊆ Fin m`. -/
private def zeroSumIn {G : Type*} [AddCommMonoid G] [DecidableEq G] {m : ℕ}
    (W : Finset (Fin m)) (k : ℕ) (s : Fin m → G) : Finset (Finset (Fin m)) :=
  (W.powersetCard k).filter fun I => ∑ i ∈ I, s i = 0

private theorem mem_zeroSumSubsetsOfCard {G : Type*} [AddCommMonoid G] [DecidableEq G] {m k : ℕ}
    {s : Fin m → G} {I : Finset (Fin m)} :
    I ∈ zeroSumSubsetsOfCard k s ↔ #I = k ∧ ∑ i ∈ I, s i = 0 := by
  simp only [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard, subset_univ, true_and]

private theorem mem_zeroSumIn {G : Type*} [AddCommMonoid G] [DecidableEq G] {m k : ℕ}
    {W : Finset (Fin m)} {s : Fin m → G} {I : Finset (Fin m)} :
    I ∈ zeroSumIn W k s ↔ (I ⊆ W ∧ #I = k) ∧ ∑ i ∈ I, s i = 0 := by
  simp only [zeroSumIn, mem_filter, mem_powersetCard]

private theorem three_le_of_prime_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : 3 ≤ p := by
  have := (Fact.out : p.Prime).two_le
  omega

private theorem card_zeroSumIn_zero {G : Type*} [AddCommMonoid G] [DecidableEq G] {m : ℕ}
    (W : Finset (Fin m)) (s : Fin m → G) : #(zeroSumIn W 0 s) = 1 := by
  rw [show zeroSumIn W 0 s = {∅} by
    ext I
    simp only [mem_zeroSumIn, card_eq_zero, mem_singleton]
    refine ⟨fun h => h.1.2, ?_⟩
    rintro rfl
    exact ⟨⟨empty_subset W, rfl⟩, sum_empty⟩, card_singleton]

private theorem exists_map_eq_of_subset_range {α β : Type*}
    (emb : α ↪ β) {T : Finset β} (hT : ∀ x ∈ T, ∃ a, emb a = x) :
    ∃ I : Finset α, I.map emb = T := by
  refine ⟨T.preimage emb emb.injective.injOn, ?_⟩
  ext b
  simp only [mem_map, mem_preimage]
  exact ⟨fun ⟨_, ha, hab⟩ => hab ▸ ha, fun hb =>
    let ⟨a, ha⟩ := hT b hb
    ⟨a, ha ▸ hb, ha⟩⟩

/-- Three-polynomial Chevalley–Warning corollary over `ZMod p`. -/
private theorem char_dvd_card_solutions_three {p m : ℕ} [Fact p.Prime]
    (f₀ f₁ f₂ : MvPolynomial (Fin m) (ZMod p))
    (hdeg : f₀.totalDegree + f₁.totalDegree + f₂.totalDegree < m) :
    p ∣ Fintype.card
      {x : Fin m → ZMod p // MvPolynomial.eval x f₀ = 0 ∧
        MvPolynomial.eval x f₁ = 0 ∧ MvPolynomial.eval x f₂ = 0} := by
  classical
  let fs : Fin 3 → MvPolynomial (Fin m) (ZMod p) := ![f₀, f₁, f₂]
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt (K := ZMod p) p (f := fs) (by
    rw [Fin.sum_univ_three, Fintype.card_fin]
    exact hdeg)
  have hiff : ∀ x : Fin m → ZMod p,
      (∀ i : Fin 3, MvPolynomial.eval x (fs i) = 0) ↔
        (MvPolynomial.eval x f₀ = 0 ∧ MvPolynomial.eval x f₁ = 0 ∧
          MvPolynomial.eval x f₂ = 0) := fun x =>
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j => by fin_cases j <;> assumption⟩
  exact (@Fintype.card_congr _ _
    (@Subtype.fintype _ _ (fun _ => Fintype.decidableForallFintype) _) _
    (Equiv.subtypeEquivRight hiff)) ▸ hdvd

/-- Chevalley–Warning divisibility step: for `m ≥ 3 * p - 2`, `p` divides the number of tuples
`x : Fin m → ZMod p` whose support has cardinality `≡ c` and zero sequence sum. -/
private theorem chevalley_dvd_card_prod_sol {p m : ℕ} [Fact p.Prime] (hm : 3 * p - 2 ≤ m)
    (c : ZMod p) (s : Fin m → ZMod p × ZMod p) :
    p ∣ #(univ.filter fun x : Fin m → ZMod p =>
      (#(univ.filter fun i => x i ≠ 0) : ZMod p) = c ∧
      ∑ i ∈ univ.filter fun i => x i ≠ 0, s i = 0) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let lin : (Fin m → ZMod p) → MvPolynomial (Fin m) (ZMod p) :=
    fun w => ∑ i : Fin m, w i • MvPolynomial.X i ^ (p - 1)
  have hdeg_lin : ∀ w, (lin w).totalDegree ≤ p - 1 := fun _ => by total_degree
  let f₀ : MvPolynomial (Fin m) (ZMod p) := lin (fun _ => 1) + MvPolynomial.C (-c)
  let f₁ : MvPolynomial (Fin m) (ZMod p) := lin fun i => (s i).fst
  let f₂ : MvPolynomial (Fin m) (ZMod p) := lin fun i => (s i).snd
  have hdvd := char_dvd_card_solutions_three f₀ f₁ f₂ (by
    have h0 : f₀.totalDegree ≤ p - 1 := by total_degree
    have h1 : f₁.totalDegree ≤ p - 1 := hdeg_lin _
    have h2 : f₂.totalDegree ≤ p - 1 := hdeg_lin _
    omega)
  let Sol : Finset (Fin m → ZMod p) :=
    univ.filter fun x =>
      (#(univ.filter fun i => x i ≠ 0) : ZMod p) = c ∧
      ∑ i ∈ univ.filter fun i => x i ≠ 0, s i = 0
  have heval_lin : ∀ (x w : Fin m → ZMod p),
      MvPolynomial.eval x (lin w) = ∑ i ∈ univ.filter fun i => x i ≠ 0, w i := fun x w => by
    rw [map_sum, sum_congr rfl fun i _ => by
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_pow,
        MvPolynomial.eval_X, ZMod.pow_card_sub_one, mul_ite, mul_one, mul_zero],
      sum_ite, sum_const_zero, add_zero]
  have hiff : ∀ x : Fin m → ZMod p,
      (MvPolynomial.eval x f₀ = 0 ∧ MvPolynomial.eval x f₁ = 0 ∧
        MvPolynomial.eval x f₂ = 0) ↔ x ∈ Sol := fun x => by
    have hev0 : MvPolynomial.eval x f₀ = (#(univ.filter fun i => x i ≠ 0) : ZMod p) - c := by
      rw [show f₀ = lin (fun _ => 1) + MvPolynomial.C (-c) from rfl, map_add, heval_lin,
        MvPolynomial.eval_C, sum_const, nsmul_eq_mul, mul_one, sub_eq_add_neg]
    rw [hev0, heval_lin, heval_lin, sub_eq_zero]
    simp only [Sol, mem_filter, mem_univ, true_and, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum,
      Prod.fst_zero, Prod.snd_zero]
  exact ((Fintype.card_congr (Equiv.subtypeEquivRight hiff)).trans (Fintype.card_coe Sol)) ▸ hdvd

/-- Number of vectors `x : Fin m → ZMod p` with exact support `I`. -/
private theorem card_filter_supp_eq {p m : ℕ} [Fact p.Prime] (I : Finset (Fin m)) :
    #(univ.filter fun x : Fin m → ZMod p => (univ.filter fun i => x i ≠ 0) = I) =
      (p - 1) ^ #I := by
  let T := {a : ZMod p // a ≠ 0}
  have hbij : #(univ.filter fun x : Fin m → ZMod p => (univ.filter fun i => x i ≠ 0) = I) =
      Fintype.card (I → T) :=
    card_bij
      (fun x hx i => ⟨x i.val,
        (mem_filter.mp ((mem_filter.mp hx).2.symm ▸ i.property :
          i.val ∈ univ.filter fun j => x j ≠ 0)).2⟩)
      (fun _ _ => mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq => funext fun i => by
        by_cases hi : i ∈ I
        · exact congrArg Subtype.val (congrFun heq ⟨i, hi⟩)
        · have hz : ∀ {x : Fin m → ZMod p}, (univ.filter fun j => x j ≠ 0) = I → x i = 0 :=
            fun hx => by_contra fun hne => hi (hx ▸ mem_filter.mpr ⟨mem_univ i, hne⟩)
          rw [hz (mem_filter.mp hx₁).2, hz (mem_filter.mp hx₂).2])
      (fun g _ => ⟨fun i => if h : i ∈ I then (g ⟨i, h⟩).val else 0,
        mem_filter.mpr ⟨mem_univ _, by
          ext i
          by_cases hi : i ∈ I
          · simp [hi, (g ⟨i, hi⟩).property]
          · simp [hi]⟩,
        funext fun ⟨i, hi⟩ => Subtype.ext (by simp only [hi, ↓reduceDIte])⟩)
  rw [hbij, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card p,
    Fintype.card_coe]

/-- Master 3-equation Chevalley–Warning congruence over `ZMod p × ZMod p` for `m ≥ 3 * p - 2`. -/
private theorem chevalley_congruence_prod {p m : ℕ} [Fact p.Prime] (hm : 3 * p - 2 ≤ m)
    (c : ZMod p) (s : Fin m → ZMod p × ZMod p) :
    ∑ k ∈ (range (m + 1)).filter (fun k : ℕ => (k : ZMod p) = c),
      (-1 : ZMod p) ^ k * (#(zeroSumSubsetsOfCard k s) : ZMod p) = 0 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  let supp : (Fin m → ZMod p) → Finset (Fin m) := fun x => univ.filter fun i => x i ≠ 0
  let Sol : Finset (Fin m → ZMod p) :=
    univ.filter fun x => (#(supp x) : ZMod p) = c ∧ ∑ i ∈ supp x, s i = 0
  let Good : Finset (Finset (Fin m)) :=
    univ.powerset.filter fun I => (#I : ZMod p) = c ∧ ∑ i ∈ I, s i = 0
  have hcard0 : (#Sol : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff #Sol p).mpr (chevalley_dvd_card_prod_sol hm c s)
  have hSol_eq : #Sol = ∑ I ∈ Good, (p - 1) ^ #I := by
    rw [card_eq_sum_card_fiberwise (f := supp) (t := Good)
      (fun x hx => mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), (mem_filter.mp hx).2⟩)]
    refine sum_congr rfl fun I hI => (card_filter_supp_eq (p := p) I) ▸ congrArg card ?_
    have := (mem_filter.mp hI).2
    ext x
    simp only [mem_filter, mem_univ, true_and]
    grind
  have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp1, Nat.cast_one, CharP.cast_eq_zero, zero_sub]
  rw [hSol_eq, Nat.cast_sum] at hcard0
  rw [← hcard0, ← sum_fiberwise_of_maps_to (g := Finset.card)
    (t := (range (m + 1)).filter fun k : ℕ => (k : ZMod p) = c)
    (fun I hI => mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le ((card_le_univ I).trans_eq (Fintype.card_fin m))),
      (mem_filter.mp hI).2.1⟩)]
  refine sum_congr rfl fun k hk => ?_
  have hfilt : Good.filter (fun I => #I = k) = zeroSumSubsetsOfCard k s := by
    have := (mem_filter.mp hk).2
    ext I
    simp only [Good, mem_filter, mem_powerset, subset_univ, true_and, mem_zeroSumSubsetsOfCard]
    grind
  rw [hfilt, sum_congr rfl fun I hI => by
    rw [Nat.cast_pow, hpm1, (mem_zeroSumSubsetsOfCard.mp hI).1], sum_const, nsmul_eq_mul, mul_comm]

/-- Elements `k ≤ r` congruent to `0 mod p` when `(q - 1) * p ≤ r < q * p`. -/
private theorem range_filter_zmod_eq_zero {p r q : ℕ} [Fact p.Prime] (hq : 1 ≤ q)
    (hr1 : (q - 1) * p ≤ r) (hr2 : r < q * p) :
    (range (r + 1)).filter (fun k : ℕ => (k : ZMod p) = 0) = (range q).image (· * p) := by
  ext k
  simp only [mem_filter, mem_range, ZMod.natCast_eq_zero_iff, mem_image]
  constructor
  · rintro ⟨hk, ⟨j, rfl⟩⟩
    exact ⟨j, Nat.lt_of_mul_lt_mul_right (a := p) (by
      rw [mul_comm j p]
      omega), mul_comm j p⟩
  · rintro ⟨j, hj, rfl⟩
    have : j * p ≤ (q - 1) * p := Nat.mul_le_mul_right p (by omega)
    exact ⟨by omega, dvd_mul_left p j⟩

/-- Elements `k ≤ r` congruent to `-1 mod p` when `q * p - 1 ≤ r < (q + 1) * p - 1`. -/
private theorem range_filter_zmod_eq_neg_one {p r q : ℕ} [Fact p.Prime]
    (hr1 : q * p - 1 ≤ r) (hr2 : r + 1 < (q + 1) * p) :
    (range (r + 1)).filter (fun k : ℕ => (k : ZMod p) = -1) =
      (range q).image fun j => (j + 1) * p - 1 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  ext k
  simp only [mem_filter, mem_range, mem_image]
  rw [show ((k : ZMod p) = -1) ↔ p ∣ k + 1 by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, add_eq_zero_iff_eq_neg]]
  constructor
  · rintro ⟨hk, ⟨j, hj⟩⟩
    have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero fun h => by
      simp only [h, mul_zero] at hj
      omega
    have hj_lt : j < q + 1 := Nat.lt_of_mul_lt_mul_right (a := p) (by
      rw [mul_comm j p]
      omega)
    exact ⟨j - 1, by omega, by
      rw [Nat.sub_add_cancel hj_pos, mul_comm j p, ← hj]
      omega⟩
  · rintro ⟨j, hj, rfl⟩
    have hjp : 1 ≤ (j + 1) * p := Nat.mul_pos (Nat.succ_pos j) hp_pos
    have hle : (j + 1) * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
    exact ⟨by omega, ⟨j + 1, by rw [Nat.sub_add_cancel hjp, mul_comm]⟩⟩

/-- Reindexing `zeroSumIn W k s` along `e : W ≃ Fin r` gives `zeroSumSubsetsOfCard k`. -/
private theorem card_zeroSumIn_eq {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {m r : ℕ} (s : Fin m → G) (W : Finset (Fin m)) (e : W ≃ Fin r) (k : ℕ) :
    #(zeroSumIn W k s) = #(zeroSumSubsetsOfCard k (fun j : Fin r => s (e.symm j).val)) := by
  let emb : Fin r ↪ Fin m :=
    ⟨fun j => (e.symm j).val, fun _ _ h => e.symm.injective (Subtype.ext h)⟩
  have heq : zeroSumIn W k s =
      (zeroSumSubsetsOfCard k fun j : Fin r => s (e.symm j).val).image (Finset.map emb) := by
    ext I
    simp only [mem_zeroSumIn, mem_image, mem_zeroSumSubsetsOfCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hsum⟩
      obtain ⟨J, rfl⟩ := exists_map_eq_of_subset_range emb fun x hx =>
        ⟨e ⟨x, hsub hx⟩, congrArg Subtype.val (e.symm_apply_apply _)⟩
      exact ⟨J, ⟨by rwa [card_map] at hcard, by rwa [sum_map] at hsum⟩, rfl⟩
    · rintro ⟨J, ⟨hcard, hsum⟩, rfl⟩
      refine ⟨⟨fun x hx => ?_, by rw [card_map, hcard]⟩, by rwa [sum_map]⟩
      obtain ⟨j, -, rfl⟩ := mem_map.mp hx
      exact (e.symm j).property
  rw [heq, card_image_of_injective _ (map_injective emb)]

/-- Splitting `zeroSumSubsetsOfCard k` of `zeroPad (r + 1) s₀` by membership of the last index. -/
private theorem card_zeroSumSubsetsOfCard_zeroPad_succ {G : Type*} [AddCommMonoid G]
    [DecidableEq G] {r k : ℕ} (hk : 1 ≤ k) (s₀ : Fin r → G) :
    #(zeroSumSubsetsOfCard k (zeroPad (r + 1) s₀)) =
      #(zeroSumSubsetsOfCard k s₀) + #(zeroSumSubsetsOfCard (k - 1) s₀) := by
  let s' := zeroPad (r + 1) s₀
  let lastIdx : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
  let emb : Fin r ↪ Fin (r + 1) := Fin.castSuccEmb
  have hs'last : s' lastIdx = 0 := by simp [s', lastIdx]
  have hsum_map : ∀ I : Finset (Fin r), ∑ j ∈ I.map emb, s' j = ∑ i ∈ I, s₀ i := fun I => by
    simp [s', emb, sum_map]
  have hlast_not : ∀ I : Finset (Fin r), lastIdx ∉ I.map emb := fun I hm => by
    obtain ⟨i, -, hi⟩ := mem_map.mp hm
    exact Nat.ne_of_lt i.isLt (Fin.mk.inj hi)
  have hpull : ∀ T : Finset (Fin (r + 1)), lastIdx ∉ T → ∃ I : Finset (Fin r), I.map emb = T :=
    fun T hnot => exists_map_eq_of_subset_range emb fun x hx =>
      ⟨⟨x.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) fun hv =>
        hnot ((Fin.ext hv : x = lastIdx) ▸ hx)⟩, Fin.ext rfl⟩
  let Z := zeroSumSubsetsOfCard k s'
  have hA : Z.filter (fun J => lastIdx ∉ J) =
      (zeroSumSubsetsOfCard k s₀).image (Finset.map emb) := by
    ext J
    simp only [Z, mem_filter, mem_zeroSumSubsetsOfCard, mem_image]
    constructor
    · rintro ⟨⟨hJc, hJs⟩, hnot⟩
      obtain ⟨I, rfl⟩ := hpull J hnot
      exact ⟨I, ⟨by rwa [card_map] at hJc, by rwa [hsum_map] at hJs⟩, rfl⟩
    · rintro ⟨I, ⟨hIc, hIs⟩, rfl⟩
      exact ⟨⟨by rw [card_map, hIc], (hsum_map I).trans hIs⟩, hlast_not I⟩
  have hB : Z.filter (fun J => lastIdx ∈ J) =
      (zeroSumSubsetsOfCard (k - 1) s₀).image fun I => insert lastIdx (I.map emb) := by
    ext J
    simp only [Z, mem_filter, mem_zeroSumSubsetsOfCard, mem_image]
    constructor
    · rintro ⟨⟨hJc, hJs⟩, hin⟩
      obtain ⟨I, hmap⟩ := hpull (J.erase lastIdx) (notMem_erase lastIdx J)
      rw [← add_sum_erase J s' hin, hs'last, zero_add, ← hmap, hsum_map] at hJs
      exact ⟨I, ⟨by rw [← card_map emb, hmap, card_erase_of_mem hin, hJc], hJs⟩,
        by rw [hmap, insert_erase hin]⟩
    · rintro ⟨I, ⟨hIc, hIs⟩, rfl⟩
      refine ⟨⟨?_, by rw [sum_insert (hlast_not I), hs'last, zero_add, hsum_map, hIs]⟩,
        mem_insert_self _ _⟩
      rw [card_insert_of_notMem (hlast_not I), card_map, hIc]
      omega
  have hinjB : Function.Injective fun I : Finset (Fin r) => insert lastIdx (I.map emb) :=
    fun I₁ I₂ h => map_inj.mp <| by
      simpa only [erase_insert (hlast_not I₁), erase_insert (hlast_not I₂)] using
        congrArg (·.erase lastIdx) h
  change #Z = #(zeroSumSubsetsOfCard k s₀) + #(zeroSumSubsetsOfCard (k - 1) s₀)
  rw [← card_image_of_injective _ (map_injective emb), ← hA,
    ← card_image_of_injective _ hinjB, ← hB]
  exact (card_filter_add_card_filter_not (s := Z) (fun J => lastIdx ∈ J)).symm.trans
    (add_comm _ _)

/-- Transfer `chevalley_congruence_prod` to any subset `W ⊆ Fin m` of size `r ≥ 3 * p - 2`. -/
private theorem chevalley_congruence_subset {p m r : ℕ} [Fact p.Prime] (hr : 3 * p - 2 ≤ r)
    (c : ZMod p) (s : Fin m → ZMod p × ZMod p) (W : Finset (Fin m)) (hW : #W = r) :
    ∑ k ∈ (range (r + 1)).filter (fun k : ℕ => (k : ZMod p) = c),
      (-1 : ZMod p) ^ k * (#(zeroSumIn W k s) : ZMod p) = 0 := by
  let e : W ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW])
  rw [← chevalley_congruence_prod hr c (fun j => s (e.symm j).val)]
  exact sum_congr rfl fun k _ => by rw [card_zeroSumIn_eq s W e k]

/-- For `W` of size `3 * p - 2` or `3 * p - 1` (odd prime `p`), `1 - N_p + N_{2p} = 0` mod `p`. -/
private theorem chevalley_congruence_3p_sub {p m r : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hr1 : 3 * p - 2 ≤ r) (hr2 : r < 3 * p)
    (s : Fin m → ZMod p × ZMod p) (W : Finset (Fin m)) (hW : #W = r) :
    (1 : ZMod p) - (#(zeroSumIn W p s) : ZMod p) + (#(zeroSumIn W (2 * p) s) : ZMod p) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 := three_le_of_prime_ne_two hp
  have hcw := chevalley_congruence_subset hr1 0 s W hW
  rw [range_filter_zmod_eq_zero (q := 3) (by omega) (by omega) hr2,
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
  let r := 3 * p - 3
  let e : W ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW])
  let s₀ : Fin r → ZMod p × ZMod p := fun j => s (e.symm j).val
  have hcw := chevalley_congruence_3p_sub hp (r := r + 1) (by omega) (by omega)
    (zeroPad (r + 1) s₀) univ (by simp only [card_univ, Fintype.card_fin])
  change (1 : ZMod p) - (#(zeroSumSubsetsOfCard p (zeroPad (r + 1) s₀)) : ZMod p) +
    (#(zeroSumSubsetsOfCard (2 * p) (zeroPad (r + 1) s₀)) : ZMod p) = 0 at hcw
  rw [card_zeroSumSubsetsOfCard_zeroPad_succ (by omega : 1 ≤ p) s₀,
    card_zeroSumSubsetsOfCard_zeroPad_succ (by omega : 1 ≤ 2 * p) s₀,
    ← card_zeroSumIn_eq s W e p, ← card_zeroSumIn_eq s W e (p - 1),
    ← card_zeroSumIn_eq s W e (2 * p), ← card_zeroSumIn_eq s W e (2 * p - 1),
    Nat.cast_add, Nat.cast_add] at hcw
  linear_combination hcw

/-- **Reiher's Chevalley–Warning `0 mod p` Congruence (2007):** for every odd prime `p` and every
sequence `s` of length `4 * p - 3` in `ZMod p × ZMod p`, `1 - N_p + N_{2p} - N_{3p} = 0` in
`ZMod p`. -/
theorem reiher_chevalley_congruence_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (s : Fin (4 * p - 3) → ZMod p × ZMod p) :
    (1 : ZMod p) - (#(zeroSumSubsetsOfCard p s) : ZMod p) +
      (#(zeroSumSubsetsOfCard (2 * p) s) : ZMod p) -
      (#(zeroSumSubsetsOfCard (3 * p) s) : ZMod p) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 := three_le_of_prime_ne_two hp
  have hodd : Odd p := hp_prime.odd_of_ne_two hp
  have hcw := chevalley_congruence_prod (m := 4 * p - 3) (by omega) 0 s
  rw [range_filter_zmod_eq_zero (q := 4) (by omega) (by omega) (by omega),
    sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp_prime.pos h),
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, zero_mul, one_mul, pow_zero,
    one_mul, show #(zeroSumSubsetsOfCard 0 s) = 1 from card_zeroSumIn_zero univ s, Nat.cast_one,
    hodd.neg_one_pow, (even_two_mul p).neg_one_pow, ((by decide : Odd 3).mul hodd).neg_one_pow,
    neg_one_mul, one_mul] at hcw
  linear_combination hcw

/-- **Reiher's Chevalley–Warning `(p - 1) mod p` Congruence (2007):** for every odd prime `p` and
every sequence `s` of length `4 * p - 3` in `ZMod p × ZMod p`,
`N_{p - 1} - N_{2p - 1} + N_{3p - 1} = 0` in `ZMod p`. -/
theorem reiher_chevalley_congruence_pred {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (s : Fin (4 * p - 3) → ZMod p × ZMod p) :
    (#(zeroSumSubsetsOfCard (p - 1) s) : ZMod p) -
      (#(zeroSumSubsetsOfCard (2 * p - 1) s) : ZMod p) +
      (#(zeroSumSubsetsOfCard (3 * p - 1) s) : ZMod p) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 := three_le_of_prime_ne_two hp
  obtain ⟨t, ht⟩ := hp_prime.odd_of_ne_two hp
  have hcw := chevalley_congruence_prod (m := 4 * p - 3) (by omega) (-1) s
  rw [range_filter_zmod_eq_neg_one (q := 3) (by omega) (by omega),
    sum_image (fun j₁ _ j₂ _ h => by
      have h1 : 1 ≤ (j₁ + 1) * p := Nat.mul_pos (Nat.succ_pos j₁) hp_prime.pos
      have h2 : 1 ≤ (j₂ + 1) * p := Nat.mul_pos (Nat.succ_pos j₂) hp_prime.pos
      have hmul : (j₁ + 1) * p = (j₂ + 1) * p := by omega
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hp_prime.pos hmul)),
    sum_range_succ, sum_range_succ, sum_range_one] at hcw
  simp only [zero_add, one_mul] at hcw
  rw [Even.neg_one_pow ⟨t, by omega⟩, Odd.neg_one_pow ⟨2 * t, by omega⟩,
    Even.neg_one_pow ⟨3 * t + 1, by omega⟩, one_mul, neg_one_mul] at hcw
  linear_combination hcw

/-- Lucas congruence `Nat.choose (q * p + rem) p ≡ q [MOD p]` for prime `p` and `rem < p`. -/
private theorem choose_mul_add_prime_cast {p q rem : ℕ} [Fact p.Prime] (hrem : rem < p) :
    (Nat.choose (q * p + rem) p : ZMod p) = (q : ZMod p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := q * p + rem) (k := p) (p := p)
  have hn_mod : (q * p + rem) % p = rem := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
  have hn_div : (q * p + rem) / p = q := by
    rw [mul_comm q p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hrem, add_zero]
  rw [hn_mod, hn_div, Nat.mod_self, Nat.div_self hp_pos, Nat.choose_zero_right,
    Nat.choose_one_right, one_mul] at hmod
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod

/-- Double-counting zero-sum `k`-subsets contained in `r`-element subsets `W ⊆ Fin m`. -/
private theorem sum_card_zeroSumIn {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {m r k : ℕ} (hkr : k ≤ r) (s : Fin m → G) :
    ∑ W ∈ (univ : Finset (Fin m)).powersetCard r, #(zeroSumIn W k s) =
      Nat.choose (m - k) (r - k) * #(zeroSumSubsetsOfCard k s) := by
  have hbij : #(((univ : Finset (Fin m)).powersetCard r).sigma fun W => zeroSumIn W k s) =
      #((zeroSumSubsetsOfCard k s).sigma fun I => (univ \ I).powersetCard (r - k)) :=
    card_bij (fun p _ => ⟨p.2, p.1 \ p.2⟩)
      (fun ⟨W, I⟩ hp => by
        simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_zeroSumIn,
          mem_zeroSumSubsetsOfCard] at hp ⊢
        exact ⟨⟨hp.2.1.2, hp.2.2⟩, sdiff_subset_sdiff (subset_univ W) Subset.rfl, by
          rw [card_sdiff_of_subset hp.2.1.1, hp.1, hp.2.1.2]⟩)
      (fun ⟨W₁, I₁⟩ hp₁ ⟨W₂, I₂⟩ hp₂ h => by
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        rcases h with ⟨rfl, hd⟩
        simp only [mem_sigma, mem_zeroSumIn] at hp₁ hp₂
        rw [← union_sdiff_of_subset hp₁.2.1.1, ← union_sdiff_of_subset hp₂.2.1.1, hd])
      (fun ⟨I, T⟩ hp => by
        simp only [mem_sigma, mem_zeroSumSubsetsOfCard, mem_powersetCard] at hp
        have hdisj : _root_.Disjoint T I := disjoint_sdiff.symm.mono_left hp.2.1
        refine ⟨⟨T ∪ I, I⟩, ?_, by simp only [union_sdiff_cancel_right hdisj]⟩
        simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_zeroSumIn]
        exact ⟨by
          rw [card_union_of_disjoint hdisj, hp.2.2, hp.1.1]
          omega, ⟨subset_union_right, hp.1.1⟩, hp.1.2⟩)
  rw [card_sigma, card_sigma] at hbij
  rw [hbij, sum_congr rfl fun I hI => by
    rw [card_powersetCard, card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin,
      (mem_zeroSumSubsetsOfCard.mp hI).1], sum_const, smul_eq_mul, mul_comm]

/-- Double-counting disjoint pairs `(J, K) ∈ Z_a × Z_b` both by `J` and by `J ∪ K`. -/
private theorem sum_card_zeroSumIn_compl_eq_union {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m a b : ℕ} (s : Fin m → G) :
    ∑ J ∈ zeroSumSubsetsOfCard a s, #(zeroSumIn (univ \ J) b s) =
      ∑ U ∈ zeroSumSubsetsOfCard (a + b) s, #(zeroSumIn U b s) := by
  rw [← card_sigma, ← card_sigma]
  refine card_bij (fun p _ => ⟨p.1 ∪ p.2, p.2⟩)
    (fun ⟨J, K⟩ hp => by
      simp only [mem_sigma, mem_zeroSumSubsetsOfCard, mem_zeroSumIn] at hp ⊢
      have hdisj : _root_.Disjoint J K := disjoint_sdiff.mono_right hp.2.1.1
      exact ⟨⟨by rw [card_union_of_disjoint hdisj, hp.1.1, hp.2.1.2],
        by rw [sum_union hdisj, hp.1.2, hp.2.2, add_zero]⟩,
        ⟨subset_union_right, hp.2.1.2⟩, hp.2.2⟩)
    (fun ⟨J₁, K₁⟩ hp₁ ⟨J₂, K₂⟩ hp₂ h => by
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      rcases h with ⟨hu, rfl⟩
      simp only [mem_sigma, mem_zeroSumIn] at hp₁ hp₂
      have hd1 : _root_.Disjoint J₁ K₁ := disjoint_sdiff.mono_right hp₁.2.1.1
      have hd2 : _root_.Disjoint J₂ K₁ := disjoint_sdiff.mono_right hp₂.2.1.1
      rw [← union_sdiff_cancel_right hd1, hu, union_sdiff_cancel_right hd2])
    (fun ⟨U, K⟩ hp => by
      simp only [mem_sigma, mem_zeroSumSubsetsOfCard, mem_zeroSumIn] at hp
      refine ⟨⟨U \ K, K⟩, ?_, by simp only [sdiff_union_of_subset hp.2.1.1]⟩
      simp only [mem_sigma, mem_zeroSumSubsetsOfCard, mem_zeroSumIn]
      exact ⟨⟨by
          rw [card_sdiff_of_subset hp.2.1.1, hp.1.1, hp.2.1.2]
          omega, by rw [sum_sdiff_eq_sub hp.2.1.1, hp.1.2, hp.2.2, sub_self]⟩,
        ⟨subset_sdiff.mpr ⟨subset_univ K, sdiff_disjoint.symm⟩, hp.2.1.2⟩, hp.2.2⟩)

/-- Odd prime case of Reiher's (2007) resolution of Kemnitz's conjecture. -/
private theorem reiher_kemnitz_prime_odd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (s : Fin (4 * p - 3) → ZMod p × ZMod p) :
    ∃ I : Finset (Fin (4 * p - 3)), #I = p ∧ ∑ i ∈ I, s i = 0 := by
  have hp3 := three_le_of_prime_ne_two hp
  by_contra hno
  have hNp_in : ∀ W : Finset (Fin (4 * p - 3)), zeroSumIn W p s = ∅ := fun W =>
    eq_empty_iff_forall_notMem.mpr fun I hI =>
      hno ⟨I, (mem_zeroSumIn.mp hI).1.2, (mem_zeroSumIn.mp hI).2⟩
  have hsub_neg1 : ∀ W : Finset (Fin (4 * p - 3)), 3 * p - 2 ≤ #W → #W < 3 * p →
      (#(zeroSumIn W (2 * p) s) : ZMod p) = -1 := fun W hW1 hW2 => by
    have hcw := chevalley_congruence_3p_sub hp hW1 hW2 s W rfl
    rw [hNp_in W, card_empty, Nat.cast_zero, sub_zero] at hcw
    linear_combination hcw
  have hN3p0 : zeroSumSubsetsOfCard (3 * p) s = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun V hV => by
      have hV0 := mem_zeroSumSubsetsOfCard.mp hV
      obtain ⟨v, hv⟩ : V.Nonempty := by finset_card
      have hWcard : #(V.erase v) = 3 * p - 1 := by finset_card
      have hW2p : zeroSumIn (V.erase v) (2 * p) s = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun K hK => by
          have hK0 := mem_zeroSumIn.mp hK
          exact hno ⟨V \ K, by finset_card,
            by rw [sum_sdiff_eq_sub (hK0.1.1.trans (erase_subset v V)), hV0.2, hK0.2, sub_self]⟩
      have hneg1 := hsub_neg1 (V.erase v) (by omega) (by omega)
      rw [hW2p, card_empty, Nat.cast_zero] at hneg1
      exact one_ne_zero (by linear_combination hneg1 : (1 : ZMod p) = 0)
  have hN2p : (#(zeroSumSubsetsOfCard (2 * p) s) : ZMod p) = -1 := by
    have hcw := reiher_chevalley_congruence_zero hp s
    rw [show zeroSumSubsetsOfCard p s = ∅ from hNp_in univ, hN3p0, card_empty, Nat.cast_zero] at hcw
    linear_combination hcw
  have hdc := congrArg (Nat.cast (R := ZMod p))
    (sum_card_zeroSumIn_compl_eq_union (a := p - 1) (b := 2 * p) s)
  rw [show p - 1 + 2 * p = 3 * p - 1 by omega, Nat.cast_sum, Nat.cast_sum,
    sum_congr rfl fun J hJ => by
      have hJc : #(univ \ J) = 3 * p - 2 := by
        rw [card_sdiff_of_subset (subset_univ J), card_univ, Fintype.card_fin,
          (mem_zeroSumSubsetsOfCard.mp hJ).1]
        omega
      exact hsub_neg1 (univ \ J) (by omega) (by omega),
    sum_const, nsmul_eq_mul, mul_neg_one,
    sum_congr rfl fun U hU => by
      have := (mem_zeroSumSubsetsOfCard.mp hU).1
      exact hsub_neg1 U (by omega) (by omega),
    sum_const, nsmul_eq_mul, mul_neg_one] at hdc
  have hN2pm1 : (#(zeroSumSubsetsOfCard (2 * p - 1) s) : ZMod p) =
      2 * (#(zeroSumSubsetsOfCard (p - 1) s) : ZMod p) := by
    linear_combination -(reiher_chevalley_congruence_pred hp s) + hdc
  have hsum_W :
      ∑ W ∈ (univ : Finset (Fin (4 * p - 3))).powersetCard (3 * p - 3),
        ((1 : ZMod p) - (#(zeroSumIn W (p - 1) s) : ZMod p) +
          (#(zeroSumIn W (2 * p) s) : ZMod p) +
          (#(zeroSumIn W (2 * p - 1) s) : ZMod p)) = 0 := sum_eq_zero fun W hW => by
    have hcw := chevalley_congruence_3p_sub_three hp s W (mem_powersetCard.mp hW).2
    rwa [hNp_in W, card_empty, Nat.cast_zero, sub_zero] at hcw
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    sum_card_zeroSumIn (by omega) s, sum_card_zeroSumIn (by omega) s,
    sum_card_zeroSumIn (by omega) s, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hsum_W
  have hch : ∀ (a k q rem : ℕ), k ≤ a → a - k = p → a = q * p + rem → rem < p →
      (Nat.choose a k : ZMod p) = (q : ZMod p) := fun a k q rem hle hsub heq hrem => by
    rw [← Nat.choose_symm hle, hsub, heq]
    exact choose_mul_add_prime_cast hrem
  rw [hch _ _ 3 (p - 3) (by omega) (by omega) (by omega) (by omega),
    hch _ _ 2 (p - 2) (by omega) (by omega) (by omega) (by omega),
    hch _ _ 1 (p - 3) (by omega) (by omega) (by omega) (by omega),
    hch _ _ 1 (p - 2) (by omega) (by omega) (by omega) (by omega),
    Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_one, hN2p, hN2pm1] at hsum_W
  have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_ofNat]
    linear_combination hsum_W
  have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h2zero)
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
          have hlt : Fintype.card (ZMod 2 × ZMod 2) < Fintype.card S := by
            rw [Fintype.card_prod, ZMod.card 2, Fintype.card_coe]
            omega
          obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hne, hseq⟩ :=
            Fintype.exists_ne_map_eq_of_card_lt (fun i : S => s i.val) hlt
          have hxy : x ≠ y := fun h => hne (Subtype.ext h)
          refine ⟨{x, y}, insert_subset hx (singleton_subset_iff.mpr hy), card_pair hxy, ?_⟩
          rw [sum_pair hxy, ← hseq]
          exact (by decide : ∀ v : ZMod 2 × ZMod 2, v + v = 0) (s x)
        · have : Fact n.Prime := ⟨hpr⟩
          exact lift_fin_subsequence (P := fun c v => c = n ∧ v = 0) hS s
            (reiher_kemnitz_prime_odd hn2)
      · obtain ⟨a, ha_pr, ⟨b, rfl⟩⟩ := Nat.exists_prime_and_dvd hn1
        have ha1 : 1 ≤ a := ha_pr.one_le
        have hb2 : 2 ≤ b := by
          rcases b with _ | _ | b
          · simp only [mul_zero] at hn
            omega
          · exact absurd ha_pr (by simpa only [Nat.zero_add, mul_one] using hpr)
          · omega
        let π : ZMod (a * b) →+* ZMod a := ZMod.castHom (dvd_mul_right a b) (ZMod a)
        let s_a : α → ZMod a × ZMod a := fun i => (π (s i).1, π (s i).2)
        obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := extract_disjoint_blocks
          (fun I => #I = a ∧ ∑ i ∈ I, s_a i = 0) a
          (fun _ hI => card_pos.mp (by omega)) (fun _ hI => le_of_eq hI.1)
          S (4 * b - 3) (4 * a - 3)
          (fun R _ hR => ih a (lt_mul_of_one_lt_right ha_pr.pos (by omega)) ha1 α R hR s_a)
          (by
            have hsub : (4 * b - 3) * a = 4 * (a * b) - 3 * a := by
              rw [Nat.sub_mul]
              ring_nf
            have hab : 4 * a ≤ 4 * (a * b) :=
              Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right a (by omega))
            omega)
        obtain ⟨ℬ, hℬsub, hℬcard, hℬsum⟩ :=
          ih b (lt_mul_of_one_lt_left (by omega) ha_pr.one_lt) (by omega) (Finset α) 𝒜
            (by rw [h𝒜card]) fun I =>
              ((((∑ i ∈ I, (s i).1.val) / a : ℕ) : ZMod b),
               (((∑ i ∈ I, (s i).2.val) / a : ℕ) : ZMod b))
        have hℬdisj := h𝒜disj.mono hℬsub
        refine ⟨ℬ.biUnion id, biUnion_subset.mpr fun I hI => (h𝒜 I (hℬsub hI)).1, ?_,
          zmod_prod_sum_biUnion_eq_zero ha1 (by omega) (by omega) ℬ hℬdisj s
            (fun I hI => (h𝒜 I (hℬsub hI)).2.2) hℬsum⟩
        rw [card_biUnion_const hℬdisj (fun I hI => (h𝒜 I (hℬsub hI)).2.1), hℬcard, mul_comm]

/-- **Reiher's Theorem (2007) — Resolution of Kemnitz's Conjecture:** for every `n ≥ 1`, every
sequence of `4 * n - 3` elements in `ZMod n × ZMod n` contains a length-`n` zero-sum subsequence. -/
theorem reiher_kemnitz {n : ℕ} (hn : 1 ≤ n) (s : Fin (4 * n - 3) → ZMod n × ZMod n) :
    ∃ I : Finset (Fin (4 * n - 3)), #I = n ∧ ∑ i ∈ I, s i = 0 := by
  obtain ⟨I, -, hI⟩ := reiher_kemnitz_finset hn (Fin (4 * n - 3)) univ
    (by simp only [card_univ, Fintype.card_fin, le_refl]) s
  exact ⟨I, hI⟩

/-- **Asymmetric Rank-`2` Erdős–Ginzburg–Ziv Upper Bound (`2 * m + 2 * n - 3`):** whenever
`1 ≤ m`, `1 ≤ n`, and `m ∣ n`, every sequence of `2 * m + 2 * n - 3` elements in `ZMod m × ZMod n`
contains a length-`n` zero-sum subsequence (paired with `exists_no_asymmetric_kemnitz_zero_sum`). -/
theorem reiher_kemnitz_asymmetric {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hdvd : m ∣ n)
    (s : Fin (2 * m + 2 * n - 3) → ZMod m × ZMod n) :
    ∃ I : Finset (Fin (2 * m + 2 * n - 3)), #I = n ∧ ∑ i ∈ I, s i = 0 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk1 : 1 ≤ k := Nat.pos_of_mul_pos_left (by omega : 0 < m * k)
  let π : ZMod (m * k) →+* ZMod m := ZMod.castHom (dvd_mul_right m k) (ZMod m)
  let s_m : Fin (2 * m + 2 * (m * k) - 3) → ZMod m × ZMod m := fun i => ((s i).1, π (s i).2)
  obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := extract_disjoint_blocks
    (fun I => #I = m ∧ ∑ i ∈ I, s_m i = 0) m
    (fun _ hI => card_pos.mp (by omega)) (fun _ hI => le_of_eq hI.1)
    (univ : Finset (Fin (2 * m + 2 * (m * k) - 3))) (2 * k - 1) (4 * m - 3)
    (fun R _ hR => reiher_kemnitz_finset hm (Fin (2 * m + 2 * (m * k) - 3)) R hR s_m)
    (by
      rw [card_univ, Fintype.card_fin]
      have hsub : (2 * k - 1) * m = 2 * (m * k) - m := by
        rw [Nat.sub_mul]
        ring_nf
      have hmk : m ≤ m * k := Nat.le_mul_of_pos_right m hk1
      omega)
  obtain ⟨ℬ, hℬsub, hℬcard, hℬsum⟩ := ZMod.erdos_ginzburg_ziv (s := 𝒜)
    (fun I => (((∑ i ∈ I, (s i).2.val) / m : ℕ) : ZMod k)) (by rw [h𝒜card])
  have hℬdisj := h𝒜disj.mono hℬsub
  refine ⟨ℬ.biUnion id,
    by rw [card_biUnion_const hℬdisj (fun I hI => (h𝒜 I (hℬsub hI)).2.1), hℬcard, mul_comm], ?_⟩
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero]
  refine ⟨?_, zmod_mul_sum_biUnion_eq_zero hm hk1 ℬ hℬdisj (fun i => (s i).2) (fun I hI => by
    simpa only [Prod.snd_sum, Prod.snd_zero] using congrArg Prod.snd (h𝒜 I (hℬsub hI)).2.2) hℬsum⟩
  rw [sum_biUnion (t := id) hℬdisj]
  simpa only [id_eq] using sum_eq_zero fun I hI => by
    simpa only [Prod.fst_sum, Prod.fst_zero] using congrArg Prod.fst (h𝒜 I (hℬsub hI)).2.2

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
  have hle : ∀ (P : Fin (2 * m + 2 * n - 4) → Prop) [DecidablePred P],
      #(I.filter P) ≤ #(univ.filter P) := fun _ _ =>
    card_le_card (filter_subset_filter _ (subset_univ I))
  have hc₀₀ : #I₀₀ ≤ n - 1 := (hle _).trans_eq (Fin.card_filter_val_lt_of_le (by omega))
  have hc₀₁ : #I₀₁ ≤ n - 1 :=
    ((hle _).trans_eq (Fin.card_filter_val_Ico (by omega))).trans (by omega)
  have hc₁₀ : #I₁₀ ≤ m - 1 :=
    ((hle _).trans_eq (Fin.card_filter_val_Ico (by omega))).trans (by omega)
  have hc₁₁ : #I₁₁ ≤ m - 1 :=
    ((hle _).trans_eq (Cslib.ForMathlib.Fin.card_filter_le_val _)).trans (by omega)
  have hsplit : ∀ {P Q R : Fin (2 * m + 2 * n - 4) → Prop} [DecidablePred P] [DecidablePred Q]
      [DecidablePred R], (∀ i, R i ↔ P i ∨ Q i) → (∀ i, P i → Q i → False) →
      #(I.filter R) = #(I.filter P) + #(I.filter Q) := by
    intro P Q R _ _ _ hiff hd
    rw [show I.filter R = I.filter P ∪ I.filter Q by
        ext i
        grind,
      card_union_of_disjoint (disjoint_filter.mpr fun i _ => hd i)]
  have hlo : #(I.filter fun i => i.val < 2 * n - 2) = #I₀₀ + #I₀₁ :=
    hsplit (fun _ => by omega) (fun _ _ _ => by omega)
  have hhi : #(I.filter fun i => 2 * n - 2 ≤ i.val) = #I₁₀ + #I₁₁ :=
    hsplit (fun _ => by omega) (fun _ _ _ => by omega)
  have htot : #I₀₀ + #I₀₁ + #I₁₀ + #I₁₁ = n := by
    have h := hsplit (P := fun i => i.val < 2 * n - 2) (Q := fun i => 2 * n - 2 ≤ i.val)
      (R := fun _ => True) (fun _ => iff_of_true trivial (lt_or_ge _ _)) (fun _ _ _ => by omega)
    rw [filter_true, hI, hlo, hhi] at h
    omega
  intro hsum
  have hfst : ∑ i ∈ I, (kemnitzWitness m n i).1 =
      (#(I.filter fun i => 2 * n - 2 ≤ i.val) : ZMod m) := by
    rw [sum_congr rfl fun i _ =>
      show (kemnitzWitness m n i).1 = if 2 * n - 2 ≤ i.val then 1 else 0 by
        simp only [kemnitzWitness]
        split_ifs <;> first | rfl | omega, sum_boole]
  have hsnd : ∑ i ∈ I, (kemnitzWitness m n i).2 =
      (#(I.filter fun i => (n - 1 ≤ i.val ∧ i.val < 2 * n - 2) ∨
        2 * n - 2 + (m - 1) ≤ i.val) : ZMod n) := by
    rw [sum_congr rfl fun i _ =>
      show (kemnitzWitness m n i).2 =
          if (n - 1 ≤ i.val ∧ i.val < 2 * n - 2) ∨ 2 * n - 2 + (m - 1) ≤ i.val then 1 else 0 by
        simp only [kemnitzWitness]
        split_ifs <;> first | rfl | omega, sum_boole]
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero, hfst, hhi, hsnd,
    hsplit (fun _ => Iff.rfl) (fun _ _ _ => by omega),
    ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff] at hsum
  change m ∣ #I₁₀ + #I₁₁ ∧ n ∣ #I₀₁ + #I₁₁ at hsum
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
  obtain ⟨I, hIne, hIle, hIsum⟩ :=
    exists_subset_of_zeroPad (m := 3 * n - 2) (N := 4 * n - 3) (by omega) s J (by omega)
  exact ⟨I, hIne, hIle.trans_eq hJcard, hIsum.trans hJsum⟩

/-- Unit-exact `3 * n - 3` short zero-sum lower bound: `n - 1` copies each of
`(0, 1), (1, 0), (1, 1)` contain no nonempty zero-sum subsequence of length `≤ n`. -/
theorem exists_no_short_zero_sum_zmod_prod {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : Fin (3 * n - 3) → ZMod n × ZMod n,
      ∀ I : Finset (Fin (3 * n - 3)), I.Nonempty → #I ≤ n → ∑ i ∈ I, s i ≠ 0 := by
  let shift : Fin (3 * n - 3) ↪ Fin (2 * n + 2 * n - 4) :=
    ⟨fun j => ⟨n - 1 + j.val, by omega⟩, fun _ _ h => Fin.ext (by
      have := Fin.mk.inj h
      omega)⟩
  refine ⟨fun j => kemnitzWitness n n (shift j), fun I hIne hIle hsum => ?_⟩
  have hIpos : 1 ≤ #I := card_pos.mpr hIne
  let Z₀ : Finset (Fin (2 * n + 2 * n - 4)) := univ.filter fun i => i.val < n - #I
  have hdisj : _root_.Disjoint Z₀ (I.map shift) := disjoint_left.mpr fun i hiZ hiM => by
    obtain ⟨j, -, rfl⟩ := mem_map.mp hiM
    have hlt : n - 1 + j.val < n - #I := (mem_filter.mp hiZ).2
    omega
  apply sum_kemnitzWitness_ne_zero (by omega : 1 ≤ n) hn (Z₀ ∪ I.map shift) (by
    rw [card_union_of_disjoint hdisj, Fin.card_filter_val_lt_of_le (by omega), card_map]
    omega)
  rw [sum_union hdisj, sum_map, sum_eq_zero fun i hi => by
      have hlt : i.val < n - 1 := by
        have := (mem_filter.mp hi).2
        omega
      simp only [kemnitzWitness, hlt, ↓reduceIte]
      rfl,
    zero_add, hsum]

end Cslib.Combinatorics.Additive
