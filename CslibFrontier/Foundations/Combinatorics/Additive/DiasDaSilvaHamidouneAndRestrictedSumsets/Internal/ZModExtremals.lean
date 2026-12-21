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
  rw [show Finset.Icc (a + 1) (a + s) = Finset.Ico (a + 1) (a + s + 1) from
      Finset.ext fun _ => by simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range]
  simpa [show a + s + 1 - (a + 1) = s by omega,
    show ∀ r, a + 1 + r - a = r + 1 from fun _ => by omega] using sum_range_succ_eq_tri s

private theorem sum_le_sum_of_pos_subset {ι : Type*} {U S : Finset ι} {g : ι → ℤ}
    (hU : ∀ x ∈ U, 0 < g x → x ∈ S) (hS : ∀ x ∈ S, 0 ≤ g x) :
    ∑ x ∈ U, g x ≤ ∑ x ∈ S, g x := by
  rw [← Finset.sum_filter_add_sum_filter_not U (fun x => 0 < g x)]
  exact add_le_of_le_of_nonpos (Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => hU x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
      fun x hx _ => hS x hx)
    (Finset.sum_nonpos fun x hx => le_of_not_gt (Finset.mem_filter.mp hx).2)

/-- Every subset sum of `{0, …, c} \ {⌊c/2⌋}` lies in `[-T_{⌊c/2⌋}, T_{⌈c/2⌉}]`. -/
theorem centered_subset_sum_mem_Icc (c : ℕ) {U : Finset ℕ}
    (hU : U ⊆ (Finset.range (c + 1)).erase (c / 2)) :
    (∑ j ∈ U, ((j : ℤ) - ((c / 2 : ℕ) : ℤ))) ∈
      Finset.Icc (-(((c / 2) * ((c / 2) + 1) / 2 : ℕ) : ℤ))
        ((((c - c / 2) * ((c - c / 2) + 1) / 2 : ℕ) : ℤ)) := by
  set m := c / 2
  set s := c - m
  refine Finset.mem_Icc.mpr ⟨neg_le.mp <| (by simp [Finset.sum_sub_distrib] :
      -(∑ j ∈ U, ((j : ℤ) - m)) = ∑ j ∈ U, ((m : ℤ) - j)) ▸
    (sum_le_sum_of_pos_subset (S := Finset.range m) (fun _ _ h => Finset.mem_range.mpr (by omega))
      fun _ hj => by simp only [Finset.mem_range] at hj; omega).trans_eq (by
        rw [← sum_range_succ_eq_tri m, ← Finset.sum_range_reflect (· + 1) m, Nat.cast_sum]
        exact Finset.sum_congr rfl fun _ hj => by simp only [Finset.mem_range] at hj; omega),
    (sum_le_sum_of_pos_subset (S := Finset.Icc (m + 1) c)
      (fun _ hjU h => Finset.mem_Icc.mpr ⟨by omega,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp (hU hjU)).2)⟩)
      fun _ hj => by simp only [Finset.mem_Icc] at hj; omega).trans_eq (by
        rw [show c = m + s by omega, ← sum_Icc_sub_eq_tri m s, Nat.cast_sum]
        exact Finset.sum_congr rfl fun _ hj => by simp only [Finset.mem_Icc] at hj; omega)⟩

/-- A nondegenerate arithmetic progression of length `c ≤ p` in `ZMod p` is injective. -/
theorem injOn_ap_zmod {p c : ℕ} [Fact p.Prime] (hcp : c ≤ p) (a d : ZMod p) (hd : d ≠ 0) :
    Set.InjOn (fun j : ℕ => a + j • d) (Finset.range c) := fun _ hj₁ _ hj₂ heq =>
  natCast_inj_zmod_of_lt ((Finset.mem_range.mp hj₁).trans_le hcp)
    ((Finset.mem_range.mp hj₂).trans_le hcp)
    (mul_right_cancel₀ hd (by simpa [nsmul_eq_mul] using add_left_cancel heq))

/-- Any `k`-element `Finset ℕ` has sum at least `k.choose 2`. -/
theorem choose_two_le_sum_finset_nat {S : Finset ℕ} {k : ℕ} (hcard : S.card = k) :
    k.choose 2 ≤ ∑ j ∈ S, j := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    let m := S.max' (Finset.card_pos.mp (by omega))
    have hm : S.card ≤ m + 1 :=
      (Finset.card_le_card fun _ hx => Finset.mem_Iic.mpr (S.le_max' _ hx)).trans_eq
        (Nat.card_Iic m)
    have hih := ih (show (S.erase m).card = k by
      simp only [m, Finset.card_erase_of_mem (S.max'_mem _), hcard]; omega)
    have hch : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have hsum := Finset.add_sum_erase S (fun x => x) (S.max'_mem (Finset.card_pos.mp (by omega)))
    dsimp only [m] at hih
    omega

/-- The four-element even-modulus obstruction set `{0, 1, a, a + 1} ⊆ ZMod (2 * a)` has card `4`. -/
theorem card_four_pair_zmod {n a : ℕ} (ha2 : 2 ≤ a) (ha : n = 2 * a) :
    ({0, 1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n)} : Finset (ZMod n)).card = 4 := by
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod n) ({0, 1, a, a + 1} : Finset ℕ) :=
    fun _ hu _ hv h => by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    exact natCast_inj_zmod_of_lt (by omega) (by omega) h
  have h4 : ({0, 1, a, a + 1} : Finset ℕ).card = 4 := by
    repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    rfl
  simpa [Finset.image_insert] using (Finset.card_image_of_injOn hinj).trans h4

/-- Addition identities for the order-`2` element `a : ZMod (2 * a)`. -/
theorem add_half_zmod_eq {n a : ℕ} (ha : n = 2 * a) :
    (a : ZMod n) + (a : ZMod n) = 0 ∧
    (a : ZMod n) + ((a + 1 : ℕ) : ZMod n) = 1 ∧
    (a : ZMod n) + 1 = ((a + 1 : ℕ) : ZMod n) := by
  have h2a : (a : ZMod n) + (a : ZMod n) = 0 := by
    rw [← Nat.cast_add, ← two_mul, ← ha, ZMod.natCast_self]
  exact ⟨h2a, by simp [← add_assoc, h2a], by simp⟩

/-- Every odd composite `n ≠ 9` has an additive subgroup `B ⊆ ZMod n` of size `b ≥ 5` with
`3 * b ≤ n`. -/
theorem exists_odd_composite_subgroup_zmod {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    (hnp : ¬ n.Prime) (hodd : ¬ 2 ∣ n) (hne9 : n ≠ 9) :
    ∃ B : Finset (ZMod n), 5 ≤ B.card ∧ 3 * B.card ≤ n ∧ (0 : ZMod n) ∈ B ∧
      ∀ X : Finset (ZMod n), X ⊆ B → restrictedSumset X B ⊆ B := by
  let q := n.minFac
  have hq_dvd := Nat.minFac_dvd n
  have hq3 : 3 ≤ q :=
    lt_of_le_of_ne (Nat.minFac_prime (by omega)).two_le fun h => hodd (h ▸ hq_dvd)
  have hqb : q * (n / q) = n := Nat.mul_div_cancel' hq_dvd
  have hq_le : q ≤ n / q :=
    Nat.le_of_mul_le_mul_left (hqb.symm ▸ sq q ▸ Nat.minFac_sq_le_self (by omega) hnp) (by omega)
  have hb5 : 5 ≤ n / q := by
    have : n / q ≠ 4 := fun h => hodd ⟨2 * q, by nlinarith⟩
    have : n / q ≠ 3 := fun h => hne9 (by nlinarith)
    omega
  let B : Finset (ZMod n) := Finset.univ.filter fun x : ZMod n => q ∣ x.val
  have hBcard : B.card = n / q := ZMod.card_filter_dvd_val hq_dvd
  refine ⟨B, by omega, by nlinarith, by simp [B],
    fun X hX => Finset.image_subset_iff.mpr fun ⟨x, z⟩ hp => ?_⟩
  obtain ⟨⟨hx, hz⟩, _⟩ := (Finset.mem_filter.mp hp).imp_left Finset.mem_product.mp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ZMod.mem_zmultiples_iff_dvd_val hq_dvd _).mp <|
    add_mem ((ZMod.mem_zmultiples_iff_dvd_val hq_dvd x).mpr (Finset.mem_filter.mp (hX hx)).2)
      ((ZMod.mem_zmultiples_iff_dvd_val hq_dvd z).mpr (Finset.mem_filter.mp hz).2)⟩

/-- Every composite `n ∉ {4, 9}` admits a counterexample to symmetric Erdős–Heilbronn on
`ZMod n`. -/
theorem not_sym_eh_of_composite_ne_four_nine {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hnp : ¬ n.Prime) (hne4 : n ≠ 4) (hne9 : n ≠ 9) :
    ∃ A : Finset (ZMod n), 2 ≤ A.card ∧
      (restrictedSumset A A).card < min n (2 * A.card - 3) := by
  by_cases heven : 2 ∣ n
  · obtain ⟨a, ha⟩ := heven
    have ha3 : 3 ≤ a := by
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | rfl | h <;>
        simp_all [Nat.prime_two]
    let A : Finset (ZMod n) := {0, 1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n)}
    have hAcard : A.card = 4 := card_four_pair_zmod (by omega) ha
    have hsub : restrictedSumset A A ⊆
        {1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n), ((a + 2 : ℕ) : ZMod n)} :=
      Finset.image_subset_iff.mpr fun ⟨_, _⟩ hp => by
        obtain ⟨⟨hx, hz⟩, hne⟩ := (Finset.mem_filter.mp hp).imp_left Finset.mem_product.mp
        have h2a := (add_half_zmod_eq ha).1
        simp only [A, Finset.mem_insert, Finset.mem_singleton, Nat.cast_add, Nat.cast_one,
          Nat.cast_ofNat] at hx hz ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;> grind
    have hcard_le : (restrictedSumset A A).card ≤ 4 := by finset_card
    exact ⟨A, by omega, by omega⟩
  · obtain ⟨A, hA5, h3A, _, hclosed⟩ := exists_odd_composite_subgroup_zmod hn hnp heven hne9
    have := hclosed A Finset.Subset.rfl
    exact ⟨A, by omega, by finset_card⟩

/-- All-`k` Dias da Silva–Hamidoune holds on `ZMod 4`. -/
theorem dsh_zmod_four (k : ℕ) (A : Finset (ZMod 4)) (hk1 : 1 ≤ k) (hkA : k ≤ A.card) :
    min 4 (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card := by
  exact (by decide : ∀ k : Fin 5, ∀ A : Finset (ZMod 4), 1 ≤ k.val → k.val ≤ A.card →
      min 4 (k.val * A.card - k.val ^ 2 + 1) ≤ (restrictedKSumset k.val A).card)
    ⟨k, Nat.lt_succ_of_le (hkA.trans ((Finset.card_le_univ A).trans_eq (ZMod.card 4)))⟩ A hk1 hkA

/-- Symmetric `k = 2` Erdős–Heilbronn holds on `ZMod 9`. -/
theorem erdosHeilbronn_self_zmod_nine (A : Finset (ZMod 9)) (hA : 2 ≤ A.card) :
    min 9 (2 * A.card - 3) ≤ (restrictedSumset A A).card := by
  let e : Fin 3 × ZMod 3 ≃ ZMod 9 :=
    Equiv.ofBijective (fun p => ((p.1.val + 3 * p.2.val : ℕ) : ZMod 9)) ⟨by decide, by decide⟩
  have hadd : ∀ r₁ r₂ t : Fin 3, (r₁.val + r₂.val) % 3 = t.val → ∀ k₁ k₂ : ZMod 3,
      e (r₁, k₁) + e (r₂, k₂) = e (t, k₁ + k₂ + ((r₁.val + r₂.val) / 3 : ℕ)) := by
    dsimp only [e, Equiv.ofBijective_apply]
    decide
  have hcard (X : Finset (ZMod 9)) :
      X.card = ∑ r : Fin 3, (Finset.univ.filter fun k : ZMod 3 => e (r, k) ∈ X).card := by
    rw [← Finset.card_map e.symm.toEmbedding, show X.map e.symm.toEmbedding =
      Finset.univ.filter (e · ∈ X) from Finset.ext fun _ => by simp]
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  let C (r : Fin 3) := Finset.univ.filter fun k : ZMod 3 => e (r, k) ∈ A
  let O (t : Fin 3) := Finset.univ.filter fun k : ZMod 3 => e (t, k) ∈ restrictedSumset A A
  let fd (c : ℕ) := if c = 3 then 3 else if c = 2 then 1 else 0
  let fc (a b : ℕ) := if 1 ≤ a ∧ 1 ≤ b then min 3 (a + b - 1) else 0
  have hpush (r₁ r₂ t : Fin 3) (ht : (r₁.val + r₂.val) % 3 = t.val) {P : Finset (ZMod 3 × ZMod 3)}
      (hP : ∀ p ∈ P, e (r₁, p.1) ∈ A ∧ e (r₂, p.2) ∈ A ∧ e (r₁, p.1) ≠ e (r₂, p.2)) :
      (P.image fun p => p.1 + p.2).card ≤ (O t).card :=
    let f := add_left_injective (((r₁.val + r₂.val) / 3 : ℕ) : ZMod 3)
    (Finset.card_image_of_injective _ f).symm.trans_le <| Finset.card_le_card <|
      Finset.image_subset_iff.mpr fun _ hz => (Finset.mem_image.mp hz).elim fun p ⟨hp, hq⟩ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq ▸ hadd r₁ r₂ t ht p.1 p.2 ▸
          mem_restrictedSumset_of_ne (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2⟩
  have hd : ∀ X : Finset (ZMod 3), fd X.card ≤ (restrictedSumset X X).card := by decide
  have hc : ∀ X Y : Finset (ZMod 3),
      fc X.card Y.card ≤ ((X ×ˢ Y).image fun p => p.1 + p.2).card := by decide
  have hcoset (r r₁ r₂ t : Fin 3) (hr : (r.val + r.val) % 3 = t.val) (hne : r₁ ≠ r₂)
      (hrc : (r₁.val + r₂.val) % 3 = t.val) :
      max (fd (C r).card) (fc (C r₁).card (C r₂).card) ≤ (O t).card :=
    max_le ((hd (C r)).trans <| hpush r r t hr fun _ hp => by
        simp only [Finset.mem_filter, Finset.mem_product, C, Finset.mem_univ, true_and] at hp
        exact ⟨hp.1.1, hp.1.2, fun h => hp.2 (Prod.mk.inj (e.injective h)).2⟩)
      ((hc (C r₁) (C r₂)).trans <| hpush r₁ r₂ t hrc fun _ hp => by
        simp only [Finset.mem_product, Finset.mem_filter, C, Finset.mem_univ, true_and] at hp
        exact ⟨hp.1, hp.2, fun h => hne (Prod.mk.inj (e.injective h)).1⟩)
  have harith : ∀ c₀ c₁ c₂ : Fin 4, 2 ≤ c₀.val + c₁.val + c₂.val →
      min 9 (2 * (c₀.val + c₁.val + c₂.val) - 3) ≤ max (fd c₀.val) (fc c₁.val c₂.val) +
        max (fd c₂.val) (fc c₀.val c₁.val) + max (fd c₁.val) (fc c₀.val c₂.val) := by decide
  have hle r : (C r).card < 4 := (Finset.card_le_univ (C r)).trans_lt (by decide)
  rw [hcard A, hcard (restrictedSumset A A), Fin.sum_univ_three, Fin.sum_univ_three]
  refine (harith ⟨_, hle 0⟩ ⟨_, hle 1⟩ ⟨_, hle 2⟩
    (by simpa [hcard A, Fin.sum_univ_three] using hA)).trans (add_le_add (add_le_add ?_ ?_) ?_)
  all_goals exact hcoset _ _ _ _ rfl (by decide) rfl

end Cslib.Combinatorics.Additive.Internal
