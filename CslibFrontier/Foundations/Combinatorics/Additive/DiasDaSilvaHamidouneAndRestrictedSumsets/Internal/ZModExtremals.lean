/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.DiasDaSilvaHamidouneAndRestrictedSumsets.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Combinatorics.Additive.DiasDaSilvaHamidouneAndRestrictedSumsets.Internal.PolynomialMethod
import CslibFrontier.Foundations.Data.ZMod.Multiples
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Field.ZMod

/-!
# Internal Extremal Constructions and `ZMod` Obstruction Helpers

Internal Layer-A helpers for `ZMod` small-cast injectivity, triangular and centered subset-sum
interval bounds, AP injectivity and minimum-sum bounds, composite-modulus obstructions (reusing
`CslibFrontier.Foundations.Data.ZMod.Multiples`), and `ZMod 4` / `ZMod 9` verifications.

## Main results

* `Internal.natCast_inj_zmod_of_lt`: injectivity of `Nat.cast` on `{0, …, n - 1}` into `ZMod n`.
* `Internal.sum_Icc_sub_eq_tri`, `Internal.centered_subset_sum_mem_Icc`: subset-sum interval bounds.
* `Internal.injOn_ap_zmod`, `Internal.choose_two_le_sum_finset_nat`: AP extremal helpers.
* `Internal.card_four_pair_zmod`, `Internal.add_half_zmod_eq`,
  `Internal.exists_odd_composite_subgroup_zmod`, `Internal.not_sym_eh_of_composite_ne_four_nine`,
  `Internal.dsh_zmod_four`, `Internal.erdosHeilbronn_self_zmod_nine`: modular dichotomy helpers.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive.Internal

open scoped BigOperators

/-- Natural-number casts strictly below `n` are injective into `ZMod n`. -/
theorem natCast_inj_zmod_of_lt {n u v : ℕ} (hu : u < n) (hv : v < n)
    (heq : (u : ZMod n) = (v : ZMod n)) : u = v := by
  have h := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at h

private theorem sum_range_succ_eq_tri (n : ℕ) :
    ∑ r ∈ Finset.range n, (r + 1) = n * (n + 1) / 2 := by
  simpa [Finset.sum_range_succ', mul_comm] using Finset.sum_range_id (n + 1)

/-- Shifted interval sum `∑_{j ∈ [a+1, a+s]} (j - a) = s(s+1)/2`. -/
theorem sum_Icc_sub_eq_tri (a s : ℕ) :
    ∑ j ∈ Finset.Icc (a + 1) (a + s), (j - a) = s * (s + 1) / 2 := by
  have himg : (Finset.range s).image (fun r => a + 1 + r) = Finset.Icc (a + 1) (a + s) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨r, hr, h⟩ => by omega, fun ⟨h1, h2⟩ => ⟨j - a - 1, by omega, by omega⟩⟩
  rw [← himg, Finset.sum_image (fun _ _ _ _ h => by omega)]
  simpa [show ∀ r, a + 1 + r - a = r + 1 from fun _ => by omega] using sum_range_succ_eq_tri s

private theorem sum_le_sum_of_pos_subset {ι : Type*} {U S : Finset ι} {g : ι → ℤ}
    (hU : ∀ x ∈ U, 0 < g x → x ∈ S) (hS : ∀ x ∈ S, 0 ≤ g x) :
    ∑ x ∈ U, g x ≤ ∑ x ∈ S, g x := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not U (fun x => 0 < g x) g).symm
  have hnonpos : ∑ x ∈ U.filter (fun x => ¬ 0 < g x), g x ≤ 0 :=
    Finset.sum_nonpos fun x hx => by have := (Finset.mem_filter.mp hx).right; omega
  have hpos : ∑ x ∈ U.filter (fun x => 0 < g x), g x ≤ ∑ x ∈ S, g x :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => hU x (Finset.mem_filter.mp hx).left (Finset.mem_filter.mp hx).right)
      (fun x hx _ => hS x hx)
  omega

/-- Every subset sum of `{0, …, c} \ {⌊c/2⌋}` lies in `[-T_{⌊c/2⌋}, T_{⌈c/2⌉}]`. -/
theorem centered_subset_sum_mem_Icc (c : ℕ) {U : Finset ℕ}
    (hU : U ⊆ (Finset.range (c + 1)).erase (c / 2)) :
    (∑ j ∈ U, ((j : ℤ) - ((c / 2 : ℕ) : ℤ))) ∈
      Finset.Icc (-(((c / 2) * ((c / 2) + 1) / 2 : ℕ) : ℤ))
        ((((c - c / 2) * ((c - c / 2) + 1) / 2 : ℕ) : ℤ)) := by
  set m := c / 2
  set s := c - m
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · have hneg := sum_le_sum_of_pos_subset (U := U) (S := Finset.range m)
      (g := fun j => (m : ℤ) - (j : ℤ)) (fun _ _ h => Finset.mem_range.mpr (by omega))
      (fun _ hj => by have := Finset.mem_range.mp hj; omega)
    have hflip : ∑ j ∈ U, ((m : ℤ) - (j : ℤ)) = -(∑ j ∈ U, ((j : ℤ) - (m : ℤ))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have htri : ∑ j ∈ Finset.range m, ((m : ℤ) - (j : ℤ)) = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
      rw [← sum_range_succ_eq_tri m, ← Finset.sum_range_reflect (fun j => j + 1) m, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      omega
    omega
  · have hpos := sum_le_sum_of_pos_subset (U := U) (S := Finset.Icc (m + 1) c)
      (g := fun j => (j : ℤ) - (m : ℤ))
      (fun _ hjU h => Finset.mem_Icc.mpr ⟨by omega,
        by have := Finset.mem_range.mp (Finset.mem_erase.mp (hU hjU)).right; omega⟩)
      (fun _ hj => by have := (Finset.mem_Icc.mp hj).left; omega)
    have htri : ∑ j ∈ Finset.Icc (m + 1) c, ((j : ℤ) - (m : ℤ)) =
        ((s * (s + 1) / 2 : ℕ) : ℤ) := by
      rw [show c = m + s by omega, ← sum_Icc_sub_eq_tri m s, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := (Finset.mem_Icc.mp hj).left
      omega
    omega

/-- A nondegenerate arithmetic progression of length `c ≤ p` in `ZMod p` is injective. -/
theorem injOn_ap_zmod {p c : ℕ} [Fact p.Prime] (hcp : c ≤ p) (a d : ZMod p) (hd : d ≠ 0) :
    Set.InjOn (fun j : ℕ => a + j • d) (Finset.range c) := fun _ hj₁ _ hj₂ heq => by
  have h1 := Finset.mem_range.mp hj₁
  have h2 := Finset.mem_range.mp hj₂
  exact natCast_inj_zmod_of_lt (by omega) (by omega)
    (mul_right_cancel₀ hd (by simpa [nsmul_eq_mul] using add_left_cancel heq))

/-- Any `k`-element `Finset ℕ` has sum at least `k.choose 2`. -/
theorem choose_two_le_sum_finset_nat {S : Finset ℕ} {k : ℕ} (hcard : S.card = k) :
    k.choose 2 ≤ ∑ j ∈ S, j := by
  let e : Fin k ↪o ℕ := S.orderEmbOfFin hcard
  have hrange : Finset.univ.image e = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => h ▸ S.orderEmbOfFin_mem hcard i, fun hx =>
      Set.mem_range.mp ((Finset.range_orderEmbOfFin S hcard).symm ▸ Finset.mem_coe.mpr hx)⟩
  rw [← hrange, Finset.sum_image (fun _ _ _ _ h => e.injective h), ← sum_fin_val_eq_choose_two]
  have hle : ∀ m (hm : m < k), m ≤ e ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => exact fun _ => Nat.zero_le _
    | succ m ih => exact fun hm =>
      Nat.succ_le_of_lt ((ih (Nat.lt_of_succ_lt hm)).trans_lt
        (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))))
  exact Finset.sum_le_sum fun i _ => hle i.val i.isLt

/-- The four-element even-modulus obstruction set `{0, 1, a, a + 1} ⊆ ZMod (2 * a)` has card `4`. -/
theorem card_four_pair_zmod {n a : ℕ} (ha2 : 2 ≤ a) (ha : n = 2 * a) :
    ({0, 1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n)} : Finset (ZMod n)).card = 4 := by
  let L : List ℕ := [0, 1, a, a + 1]
  have hL : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true]
    grind
  have hnodup : (L.map (Nat.cast : ℕ → ZMod n)).Nodup := hL.map_on fun _ hu _ hv h => by
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    exact natCast_inj_zmod_of_lt (by omega) (by omega) h
  rw [show ({0, 1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n)} : Finset (ZMod n)) =
      (L.map (Nat.cast : ℕ → ZMod n)).toFinset by simp [L],
    List.toFinset_card_of_nodup hnodup]
  rfl

/-- Addition identities for the order-`2` element `a : ZMod (2 * a)`. -/
theorem add_half_zmod_eq {n a : ℕ} (ha : n = 2 * a) :
    (a : ZMod n) + (a : ZMod n) = 0 ∧
    (a : ZMod n) + ((a + 1 : ℕ) : ZMod n) = 1 ∧
    (a : ZMod n) + 1 = ((a + 1 : ℕ) : ZMod n) := by
  have h2a : (a : ZMod n) + (a : ZMod n) = 0 := by
    rw [← Nat.cast_add, ← two_mul, ← ha, ZMod.natCast_self]
  exact ⟨h2a, by rw [Nat.cast_add, Nat.cast_one, ← add_assoc, h2a, zero_add],
    by rw [Nat.cast_add, Nat.cast_one]⟩

/-- Every odd composite `n ≠ 9` has an additive subgroup `B ⊆ ZMod n` of size `b ≥ 5` with
`3 * b ≤ n`. -/
theorem exists_odd_composite_subgroup_zmod {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    (hnp : ¬ n.Prime) (hodd : ¬ 2 ∣ n) (hne9 : n ≠ 9) :
    ∃ B : Finset (ZMod n), 5 ≤ B.card ∧ 3 * B.card ≤ n ∧ (0 : ZMod n) ∈ B ∧
      ∀ X : Finset (ZMod n), X ⊆ B → restrictedSumset X B ⊆ B := by
  let q := n.minFac
  have hq_dvd : q ∣ n := Nat.minFac_dvd n
  have hq_ge3 : 3 ≤ q :=
    lt_of_le_of_ne (Nat.minFac_prime (by omega)).two_le fun h => hodd (h ▸ hq_dvd)
  have hq_sq : q * q ≤ n := sq q ▸ Nat.minFac_sq_le_self (by omega) hnp
  let b := n / q
  have hqb : q * b = n := Nat.mul_div_cancel' hq_dvd
  have hb_ge_q : q ≤ b := Nat.le_of_mul_le_mul_left (hqb.symm ▸ hq_sq) (by omega)
  have hb_odd : b % 2 = 1 := by
    by_contra hev
    exact hodd (hqb ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) q)
  have hb_ge5 : 5 ≤ b := by
    by_contra hlt
    have h3 : q = 3 ∧ b = 3 := by omega
    rw [h3.left, h3.right] at hqb
    omega
  let B : Finset (ZMod n) := Finset.univ.filter fun x : ZMod n => q ∣ x.val
  have hBcard : B.card = b := ZMod.card_filter_dvd_val hq_dvd
  refine ⟨B, by omega, hBcard ▸ hqb ▸ Nat.mul_le_mul_right b hq_ge3, by simp [B],
    fun X hX y hy => ?_⟩
  obtain ⟨⟨x, z⟩, hp, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hx, hz⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).left
  have hx' := (ZMod.mem_zmultiples_iff_dvd_val hq_dvd x).mpr (Finset.mem_filter.mp (hX hx)).right
  have hz' := (ZMod.mem_zmultiples_iff_dvd_val hq_dvd z).mpr (Finset.mem_filter.mp hz).right
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (ZMod.mem_zmultiples_iff_dvd_val hq_dvd _).mp (add_mem hx' hz')⟩

/-- Every composite `n ∉ {4, 9}` admits a counterexample to symmetric Erdős–Heilbronn on
`ZMod n`. -/
theorem not_sym_eh_of_composite_ne_four_nine {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hnp : ¬ n.Prime) (hne4 : n ≠ 4) (hne9 : n ≠ 9) :
    ∃ A : Finset (ZMod n), 2 ≤ A.card ∧
      (restrictedSumset A A).card < min n (2 * A.card - 3) := by
  by_cases heven : 2 ∣ n
  · obtain ⟨a, ha⟩ := heven
    have ha3 : 3 ≤ a := by
      by_contra hlt
      rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl
      · exact hnp (ha.symm ▸ Nat.prime_two)
      · exact hne4 (by omega)
    let A : Finset (ZMod n) := {0, 1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n)}
    have hAcard : A.card = 4 := card_four_pair_zmod (by omega) ha
    have hsub : restrictedSumset A A ⊆
        {1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n), ((a + 2 : ℕ) : ZMod n)} := by
      intro y hy
      obtain ⟨⟨x, z⟩, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, hz⟩ := Finset.mem_product.mp hprod
      obtain ⟨_, ha_a1, ha_1⟩ := add_half_zmod_eq ha
      have h1_a : (1 : ZMod n) + (a : ZMod n) = ((a + 1 : ℕ) : ZMod n) := (add_comm 1 _).trans ha_1
      have h1_a1 : (1 : ZMod n) + ((a + 1 : ℕ) : ZMod n) = ((a + 2 : ℕ) : ZMod n) := by
        push_cast
        ring
      have ha1_1 : ((a + 1 : ℕ) : ZMod n) + 1 = ((a + 2 : ℕ) : ZMod n) := (add_comm _ 1).trans h1_a1
      have ha1_a : ((a + 1 : ℕ) : ZMod n) + (a : ZMod n) = 1 := (add_comm _ _).trans ha_a1
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx hz
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
        simp only [zero_add, add_zero, ha_1, ha_a1, h1_a, h1_a1, ha1_1, ha1_a,
          Finset.mem_insert, Finset.mem_singleton, ne_eq, not_true_eq_false,
          true_or, or_true] at hne ⊢
    have hcard_le : (restrictedSumset A A).card ≤ 4 := by finset_card
    exact ⟨A, by omega, by omega⟩
  · obtain ⟨A, hA5, h3A, _, hclosed⟩ := exists_odd_composite_subgroup_zmod hn hnp heven hne9
    have hle := Finset.card_le_card (hclosed A (Finset.Subset.refl A))
    exact ⟨A, by omega, by omega⟩

/-- All-`k` Dias da Silva–Hamidoune holds on `ZMod 4`. -/
theorem dsh_zmod_four (k : ℕ) (A : Finset (ZMod 4)) (hk1 : 1 ≤ k) (hkA : k ≤ A.card) :
    min 4 (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card := by
  have hAle4 : A.card ≤ 4 := (Finset.card_le_univ A).trans_eq (ZMod.card 4)
  by_cases hk1eq : k = 1
  · subst hk1eq
    have heq : restrictedKSumset 1 A = A := by
      ext x
      simp [restrictedKSumset, Finset.powersetCard_one]
    rw [heq, show 1 * A.card - 1 ^ 2 + 1 = A.card by omega]
    exact min_le_right _ _
  · by_cases hkeqA : k = A.card
    · subst hkeqA
      rw [show min 4 (A.card * A.card - A.card ^ 2 + 1) = 1 by rw [sq]; omega]
      exact (restrictedKSumset_card_nonempty A).card_pos
    · rcases (show (k = 2 ∧ A.card = 3) ∨ ((k = 2 ∨ k = 3) ∧ A.card = 4) by omega) with
        ⟨rfl, hA3⟩ | ⟨hk23, hA4⟩
      · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hA3
        have h1 : x + y ≠ x + z := fun h => hyz (add_left_cancel h)
        have h2 : x + y ≠ y + z := fun h => hxz (add_left_cancel (by rwa [add_comm x y] at h))
        have h3 : x + z ≠ y + z := fun h => hxy (add_right_cancel h)
        have hsub : ({x + y, x + z, y + z} : Finset (ZMod 4)) ⊆ restrictedKSumset 2 {x, y, z} := by
          rw [← restrictedSumset_self_eq_restrictedKSumset_two]
          simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨mem_restrictedSumset_of_ne (by simp) (by simp) hxy,
            mem_restrictedSumset_of_ne (by simp) (by simp) hxz,
            mem_restrictedSumset_of_ne (by simp) (by simp) hyz⟩
        have hle : 3 ≤ (restrictedKSumset 2 {x, y, z}).card := by finset_card
        rw [hA3]
        omega
      · have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A (by rw [hA4, ZMod.card])
        subst hAuniv
        rw [show (restrictedKSumset k (Finset.univ : Finset (ZMod 4))).card = 4 by
          rcases hk23 with rfl | rfl <;> decide]
        exact min_le_left _ _

private theorem zmod9_coset_card (r : ℕ) (hr : r < 3) :
    (Finset.univ.filter fun x : ZMod 9 => x.val % 3 = r).card = 3 := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> decide

private theorem zmod9_coset_self_card {C : Finset (ZMod 9)} {r : ℕ} (hr : r < 3)
    (hC : ∀ x ∈ C, x.val % 3 = r) :
    (if C.card = 3 then 3 else if C.card = 2 then 1 else 0) ≤ (restrictedSumset C C).card := by
  split_ifs with hC3 hC2
  · rw [Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hC x hx⟩)
      (by rw [zmod9_coset_card r hr, hC3])]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> decide
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hC2
    exact Finset.card_pos.mpr ⟨x + y, mem_restrictedSumset_of_ne (by simp) (by simp) hxy⟩
  · exact Nat.zero_le _

private theorem zmod9_coset_cross_card {C D : Finset (ZMod 9)} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < 3) (hne : r₁ ≠ r₂)
    (hC : ∀ x ∈ C, x.val % 3 = r₁) (hD : ∀ x ∈ D, x.val % 3 = r₂) :
    (if 1 ≤ C.card ∧ 1 ≤ D.card then min 3 (C.card + D.card - 1) else 0) ≤
      (restrictedSumset C D).card := by
  split_ifs with h12
  · have hmem_add : ∀ x ∈ C, ∀ z ∈ D, x + z ∈ restrictedSumset C D := fun x hx z hz =>
      mem_restrictedSumset_of_ne hx hz (fun h => hne ((hC x hx).symm.trans (h ▸ hD z hz)))
    by_cases hboth : 2 ≤ C.card ∧ 2 ≤ D.card
    · let O : Finset (ZMod 9) := Finset.univ.filter fun y : ZMod 9 => y.val % 3 = (r₁ + r₂) % 3
      let U₁ : Finset (ZMod 9) := Finset.univ.filter fun x : ZMod 9 => x.val % 3 = r₁
      have hO_sub : O ⊆ restrictedSumset C D := fun y hy => by
        have hym : y.val % 3 = (r₁ + r₂) % 3 := (Finset.mem_filter.mp hy).right
        let D' : Finset (ZMod 9) := D.image fun z => y - z
        have hD'_card : D'.card = D.card :=
          Finset.card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)
        have hD'_sub : D' ⊆ U₁ := fun w hw => by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hzm := hD z hz
          have hadd : ((y - z) + z).val = y.val := by rw [sub_add_cancel]
          rw [ZMod.val_add] at hadd
          omega
        have hC_sub : C ⊆ U₁ := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC x hx⟩
        have hU₁_card : U₁.card = 3 := zmod9_coset_card r₁ hr₁
        have hnot_disj : ¬ Disjoint C D' := by finset_card
        obtain ⟨x, hxC, hxD'⟩ := Finset.not_disjoint_iff.mp hnot_disj
        obtain ⟨z, hzD, hxz⟩ := Finset.mem_image.mp hxD'
        rw [show y = x + z from (sub_add_cancel y z).symm.trans (congrArg (· + z) hxz)]
        exact hmem_add x hxC z hzD
      exact (min_le_left _ _).trans
        ((zmod9_coset_card ((r₁ + r₂) % 3) (Nat.mod_lt _ (by omega))).symm.trans_le
          (Finset.card_le_card hO_sub))
    · have hshift : ∀ X Y : Finset (ZMod 9),
          (∀ x ∈ X, ∀ y ∈ Y, x + y ∈ restrictedSumset C D) → 1 ≤ Y.card →
          X.card ≤ (restrictedSumset C D).card := fun X Y hXY hY =>
        let ⟨y₀, hy₀⟩ := Finset.card_pos.mp hY
        (Finset.card_image_of_injective _ (add_left_injective y₀)).symm.trans_le
          (Finset.card_le_card fun _ hz =>
            let ⟨x, hx, h⟩ := Finset.mem_image.mp hz
            h ▸ hXY x hx y₀ hy₀)
      have hC_le := hshift C D hmem_add h12.right
      have hD_le := hshift D C (fun z hz x hx => add_comm x z ▸ hmem_add x hx z hz) h12.left
      omega
  · exact Nat.zero_le _

private theorem card_eq_sum_zmod9_cosets (S : Finset (ZMod 9)) :
    S.card = (S.filter fun x => x.val % 3 = 0).card +
      (S.filter fun x => x.val % 3 = 1).card +
      (S.filter fun x => x.val % 3 = 2).card := by
  have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := (Finset.univ : Finset (Fin 3)))
    (f := fun x : ZMod 9 => (⟨x.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3))
    (fun _ _ => Finset.mem_univ _)
  rw [hfib, Fin.sum_univ_three]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]

/-- Symmetric `k = 2` Erdős–Heilbronn holds on `ZMod 9`. -/
theorem erdosHeilbronn_self_zmod_nine (A : Finset (ZMod 9)) (hA : 2 ≤ A.card) :
    min 9 (2 * A.card - 3) ≤ (restrictedSumset A A).card := by
  let C : Fin 3 → Finset (ZMod 9) := fun r => A.filter fun x => x.val % 3 = r.val
  let O : Fin 3 → Finset (ZMod 9) := fun t =>
    (restrictedSumset A A).filter fun y => y.val % 3 = t.val
  have hA_card : A.card = (C 0).card + (C 1).card + (C 2).card := card_eq_sum_zmod9_cosets A
  have hO_card : (restrictedSumset A A).card = (O 0).card + (O 1).card + (O 2).card :=
    card_eq_sum_zmod9_cosets (restrictedSumset A A)
  have hCle3 : ∀ r : Fin 3, (C r).card ≤ 3 := fun r =>
    (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).right⟩).trans_eq
      (zmod9_coset_card r.val r.isLt)
  have hsubO : ∀ (r₁ r₂ t : Fin 3), (r₁.val + r₂.val) % 3 = t.val →
      restrictedSumset (C r₁) (C r₂) ⊆ O t := fun r₁ r₂ t hrt y hy => by
    obtain ⟨⟨x, z⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hx, hz⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).left
    have hx' : x.val % 3 = r₁.val := (Finset.mem_filter.mp hx).right
    have hz' : z.val % 3 = r₂.val := (Finset.mem_filter.mp hz).right
    refine Finset.mem_filter.mpr ⟨restrictedSumset_mono (Finset.filter_subset _ A)
      (Finset.filter_subset _ A) hy, ?_⟩
    dsimp only
    rw [ZMod.val_add]
    omega
  let selfLb (c : ℕ) : ℕ := if c = 3 then 3 else if c = 2 then 1 else 0
  let crossLb (a b : ℕ) : ℕ := if 1 ≤ a ∧ 1 ≤ b then min 3 (a + b - 1) else 0
  have hlb : ∀ (r r₁ r₂ t : Fin 3), (r.val + r.val) % 3 = t.val →
      r₁.val ≠ r₂.val → (r₁.val + r₂.val) % 3 = t.val →
      max (selfLb (C r).card) (crossLb (C r₁).card (C r₂).card) ≤ (O t).card :=
    fun r r₁ r₂ t hs hne hc => max_le
      ((zmod9_coset_self_card r.isLt fun _ hx => (Finset.mem_filter.mp hx).right).trans
        (Finset.card_le_card (hsubO r r t hs)))
      ((zmod9_coset_cross_card r₁.isLt hne (fun _ hx => (Finset.mem_filter.mp hx).right)
          (fun _ hx => (Finset.mem_filter.mp hx).right)).trans
        (Finset.card_le_card (hsubO r₁ r₂ t hc)))
  have harith : ∀ c₀ c₁ c₂ : Fin 4, 2 ≤ c₀.val + c₁.val + c₂.val →
      min 9 (2 * (c₀.val + c₁.val + c₂.val) - 3) ≤
        max (selfLb c₀.val) (crossLb c₁.val c₂.val) +
        max (selfLb c₂.val) (crossLb c₀.val c₁.val) +
        max (selfLb c₁.val) (crossLb c₀.val c₂.val) := by decide
  rw [hA_card, hO_card]
  exact (harith ⟨(C 0).card, Nat.lt_succ_of_le (hCle3 0)⟩ ⟨(C 1).card, Nat.lt_succ_of_le (hCle3 1)⟩
    ⟨(C 2).card, Nat.lt_succ_of_le (hCle3 2)⟩ (hA_card ▸ hA)).trans
    (Nat.add_le_add
      (Nat.add_le_add (hlb 0 1 2 0 (by decide) (by decide) (by decide))
        (hlb 2 0 1 1 (by decide) (by decide) (by decide)))
      (hlb 1 0 2 2 (by decide) (by decide) (by decide)))

end Cslib.Combinatorics.Additive.Internal
