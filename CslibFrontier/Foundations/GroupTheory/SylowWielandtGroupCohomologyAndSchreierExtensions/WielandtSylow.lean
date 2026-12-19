/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Sylow

import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Computable `p`-Adic Valuation, Wielandt Binomials, Sylow Enumeration, and Burnside `pq`/`p²q`

Zero-`Real`, zero-`Complex`, zero-`CategoryTheory`, and zero-`noncomputable` development of
computable prime-power valuation, H. Wielandt's (1959) binomial lemma, computable Sylow
enumeration bridged to Mathlib's `Sylow p G`, and Burnside–Sylow `p * q` / `p ^ 2 * q` structure.

## Main definitions

* `Cslib.GroupTheory.SylowAndGroupCohomology.maxPrimePowExp`, `IsSubgrpCarrierFinset`,
  `sylowFinsets`, `sylowCount`

## Main results

* `Cslib.GroupTheory.SylowAndGroupCohomology.maxPrimePowExp_eq_factorization`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.wielandt_choose_prime_pow_not_dvd`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.wielandt_choose_prime_pow_not_dvd_prime`
* `Cslib.GroupTheory.SylowAndGroupCohomology.mem_sylowFinsets_iff_exists_sylow`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.sylowCount_eq_card_sylow`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.sylowCount_eq_one_iff_normal`
* `Cslib.GroupTheory.SylowAndGroupCohomology.isCyclic_of_card_eq_prime_mul_prime`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.exists_normal_sylow_of_card_pq_or_p2q`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.not_isSimpleGroup_of_card_pq_or_p2q`

## References

* H. Wielandt, *Ein Beweis für die Existenz der Sylowgruppen*, Arch. Math. 10 (1959), 401–402
  (locator not verified offline).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.SylowAndGroupCohomology

open scoped BigOperators

/-- Computable maximal exponent `a` such that `p ^ a ∣ n` (returns `0` if `p < 2` or `n = 0`). -/
@[expose] def maxPrimePowExp (p n : ℕ) : ℕ :=
  if h : 2 ≤ p ∧ 1 ≤ n ∧ p ∣ n then 1 + maxPrimePowExp p (n / p) else 0
termination_by n
decreasing_by exact Nat.div_lt_self h.right.left (by omega)

/-- Bridge from computable `maxPrimePowExp p n` to Mathlib's `n.factorization p`. -/
theorem maxPrimePowExp_eq_factorization {p n : ℕ} (hp : p.Prime) :
    maxPrimePowExp p n = n.factorization p := by
  refine Nat.strongRecOn n fun m ih => ?_
  rw [maxPrimePowExp]
  split_ifs with h
  · rcases h with ⟨_, hm, hd⟩
    rw [ih (m / p) (Nat.div_lt_self hm hp.one_lt)]
    have hdiv_ne : m / p ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd hm hd⟩
    conv_rhs => rw [← Nat.mul_div_cancel' hd]
    rw [Nat.factorization_mul hp.ne_zero hdiv_ne, add_apply, hp.factorization_self]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.factorization_eq_zero_of_not_dvd fun hd => h ⟨hp.two_le, hm, hd⟩).symm

private lemma factorization_pow_mul {p a m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    (p ^ a * m).factorization p = a := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  rw [Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hm0, add_apply,
    Nat.factorization_pow, smul_apply, hp.factorization_self, smul_eq_mul, mul_one,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

private lemma factorization_factorial_pow_mul {p k m : ℕ} (hp : p.Prime) :
    (p ^ k * m).factorial.factorization p = m.factorial.factorization p +
      m * (p ^ k).factorial.factorization p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Nat.factorization_factorial_mul hp, ih,
      Nat.factorization_factorial_mul hp]
    ring

private lemma factorization_choose_prime_pow {p k r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    (Nat.choose (p ^ k * r) (p ^ k)).factorization p = r.factorization p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hle : p ^ k ≤ p ^ k * (r + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
  have hsub : p ^ k * (r + 1) - p ^ k = p ^ k * r := by
    rw [Nat.mul_add, mul_one, Nat.add_sub_cancel]
  have h := congrArg (fun n => n.factorization p) (Nat.choose_mul_factorial_mul_factorial hle)
  rw [hsub, Nat.factorization_mul (mul_ne_zero (Nat.choose_pos hle).ne' (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.choose_pos hle).ne' (Nat.factorial_ne_zero _),
    add_apply, add_apply, factorization_factorial_pow_mul hp, factorization_factorial_pow_mul hp,
    Nat.factorial_succ, Nat.factorization_mul (Nat.add_one_ne_zero r) (Nat.factorial_ne_zero r),
    add_apply, add_one_mul] at h
  omega

/-- H. Wielandt's general prime-power binomial non-divisibility lemma (1959):
`v_p(choose (p^k * p^e * m) (p^k)) = e`, hence `p ^ (e + 1) ∤ choose (p^k * (p^e * m)) (p^k)`. -/
theorem wielandt_choose_prime_pow_not_dvd {p k e m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    ¬ p ^ (e + 1) ∣ Nat.choose (p ^ k * (p ^ e * m)) (p ^ k) := by
  have hr_pos : 1 ≤ p ^ e * m :=
    Nat.mul_pos (pow_pos hp.pos e) (Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero p))
  have hv : (Nat.choose (p ^ k * (p ^ e * m)) (p ^ k)).factorization p = e := by
    rw [factorization_choose_prime_pow hp hr_pos, factorization_pow_mul hp hm]
  have hnd := Nat.pow_succ_factorization_not_dvd
    (Nat.choose_pos (Nat.le_mul_of_pos_right (p ^ k) hr_pos)).ne' hp
  rwa [hv] at hnd

/-- Prime-exponent (`e = 0`) case of Wielandt's binomial lemma: `p ∤ choose (p^a * m) (p^a)`. -/
theorem wielandt_choose_prime_pow_not_dvd_prime {p a m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    ¬ p ∣ Nat.choose (p ^ a * m) (p ^ a) := by
  simpa only [pow_zero, one_mul, zero_add, pow_one] using
    wielandt_choose_prime_pow_not_dvd (k := a) (e := 0) hp hm

/-- Subgroup closure predicate on a finite subset `S : Finset G`. -/
@[expose] def IsSubgrpCarrierFinset {G : Type*} [Group G] (S : Finset G) : Prop :=
  (1 : G) ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ ∀ x ∈ S, x⁻¹ ∈ S

/-- Computable `Decidable` instance for `IsSubgrpCarrierFinset S`. -/
instance instDecidableIsSubgrpCarrierFinset {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) : Decidable (IsSubgrpCarrierFinset S) :=
  inferInstanceAs (Decidable ((1 : G) ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ ∀ x ∈ S, x⁻¹ ∈ S))

/-- Computable `Finset` of carrier finsets of all Sylow `p`-subgroups of a finite group `G`. -/
@[expose] def sylowFinsets (G : Type*) [Group G] [Fintype G] [DecidableEq G] (p : ℕ) :
    Finset (Finset G) :=
  let a := maxPrimePowExp p (Fintype.card G)
  (Finset.univ : Finset G).powerset.filter fun S =>
    S.card = p ^ a ∧ IsSubgrpCarrierFinset S

/-- Computable number `n_p` of Sylow `p`-subgroups of a finite group `G`. -/
@[expose] def sylowCount (G : Type*) [Group G] [Fintype G] [DecidableEq G] (p : ℕ) : ℕ :=
  (sylowFinsets G p).card

private def sylowOfCarrierFinset {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} [hp : Fact p.Prime] (S : Finset G) (hS : S ∈ sylowFinsets G p) : Sylow p G :=
  have hSm := Finset.mem_filter.mp hS
  let H : Subgroup G :=
    { carrier := (S : Set G)
      one_mem' := hSm.right.right.left
      mul_mem' := fun ha hb => hSm.right.right.right.left _ ha _ hb
      inv_mem' := fun ha => hSm.right.right.right.right _ ha }
  Sylow.ofCard H (by
    change Nat.card {x : G // x ∈ S} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hSm.right.left,
      maxPrimePowExp_eq_factorization hp.out, Nat.card_eq_fintype_card])

/-- Bridge from computable `sylowFinsets G p` to Mathlib's `Sylow p G`. -/
theorem mem_sylowFinsets_iff_exists_sylow {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} [hp : Fact p.Prime] {S : Finset G} :
    S ∈ sylowFinsets G p ↔ ∃ P : Sylow p G, (S : Set G) = (P : Set G) := by
  refine ⟨fun hS => ⟨sylowOfCarrierFinset S hS, rfl⟩, fun ⟨P, hSP⟩ => ?_⟩
  simp only [sylowFinsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
    maxPrimePowExp_eq_factorization hp.out]
  have hmem : ∀ x : G, x ∈ S ↔ x ∈ (P : Subgroup G) := fun x => by
    rw [← Finset.mem_coe, hSP]
    rfl
  have hcard : S.card = p ^ (Fintype.card G).factorization p := by
    have : Fintype P := Fintype.ofFinite P
    have hEq := Fintype.card_congr (Equiv.subtypeEquivRight hmem)
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card, P.card_eq_multiplicity,
      Nat.card_eq_fintype_card] at hEq
    exact hEq
  exact ⟨hcard, (hmem 1).mpr P.one_mem,
    fun x hx y hy => (hmem (x * y)).mpr (P.mul_mem ((hmem x).mp hx) ((hmem y).mp hy)),
    fun x hx => (hmem x⁻¹).mpr (P.inv_mem ((hmem x).mp hx))⟩

/-- Computable `sylowCount G p` agrees with Mathlib's `Nat.card (Sylow p G)`. -/
theorem sylowCount_eq_card_sylow (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (p : ℕ) [hp : Fact p.Prime] :
    sylowCount G p = Nat.card (Sylow p G) := by
  classical
  rw [sylowCount, ← Fintype.card_coe (sylowFinsets G p), ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun S => sylowOfCarrierFinset S.val S.property
      invFun := fun P =>
        ⟨Finset.univ.filter fun g => g ∈ (P : Subgroup G),
          mem_sylowFinsets_iff_exists_sylow.mpr ⟨P, by
            ext x
            simp⟩⟩
      left_inv := fun S => by
        apply Subtype.ext
        ext x
        simp [sylowOfCarrierFinset, Sylow.coe_ofCard]
      right_inv := fun P => by
        apply Sylow.ext
        ext x
        change x ∈ (Finset.univ.filter fun g => g ∈ (P : Subgroup G)) ↔ x ∈ (P : Subgroup G)
        simp }

/-- A Mathlib Sylow `p`-subgroup `P : Sylow p G` is normal iff computable `sylowCount G p = 1`. -/
theorem sylowCount_eq_one_iff_normal {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    sylowCount G p = 1 ↔ (P : Subgroup G).Normal := by
  rw [sylowCount_eq_card_sylow G p, P.card_eq_index_normalizer, Subgroup.index_eq_one]
  exact Subgroup.normalizer_eq_top_iff (H := (P : Subgroup G))

section BurnsideSylow

variable {G : Type*} [Group G]

private lemma ne_bot_top_of_card {N : Subgroup G}
    (h1 : 1 < Nat.card N) (h2 : Nat.card N < Nat.card G) : N ≠ ⊥ ∧ N ≠ ⊤ :=
  ⟨fun hbot => by
    rw [hbot, Subgroup.card_bot] at h1
    omega,
   fun htop => by
    rw [htop, Subgroup.card_top] at h2
    omega⟩

private lemma inf_eq_bot_of_coprime_card {H K : Subgroup G}
    (hcop : Nat.Coprime (Nat.card H) (Nat.card K)) : H ⊓ K = ⊥ :=
  Subgroup.eq_bot_of_card_eq _ (Nat.dvd_one.mp (hcop.gcd_eq_one ▸
    Nat.dvd_gcd (Subgroup.card_dvd_of_le (H := H ⊓ K) (K := H) inf_le_left)
      (Subgroup.card_dvd_of_le (H := H ⊓ K) (K := K) inf_le_right)))

variable [Finite G]

private lemma card_sylow_mod_eq_one (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (Sylow p G) % p = 1 := by
  have h := card_sylow_modEq_one p G
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.out.one_lt] at h

private lemma sylow_card_of_factor {p a m : ℕ} [hp : Fact p.Prime] (hm : ¬ p ∣ m)
    (hcard : Nat.card G = p ^ a * m) (P : Sylow p G) :
    Nat.card P = p ^ a ∧ (P : Subgroup G).index = m := by
  have hP : Nat.card P = p ^ a := by
    rw [P.card_eq_multiplicity, hcard, factorization_pow_mul hp.out hm]
  have hmul := Subgroup.card_mul_index (P : Subgroup G)
  rw [hP, hcard] at hmul
  exact ⟨hP, Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos a) hmul⟩

private lemma sylow_normal_of_card_one {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (h1 : Nat.card (Sylow p G) = 1) : (P : Subgroup G).Normal := by
  rw [P.card_eq_index_normalizer, Subgroup.index_eq_one] at h1
  exact (Subgroup.normalizer_eq_top_iff (H := (P : Subgroup G))).mp h1

private lemma exists_elem_orderOf_prime {p : ℕ} [Fact p.Prime] {P : Subgroup G}
    (hP : Nat.card P = p) : ∃ x ∈ P, orderOf x = p := by
  have : Fintype P := Fintype.ofFinite P
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p (G := P)
    (by rw [← Nat.card_eq_fintype_card, hP])
  exact ⟨x.val, x.property, by rwa [← Subgroup.orderOf_coe] at hx⟩

private lemma normal_sylow_of_card_prime_pow_mul {r s a : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hrs : r < s) (ha : 1 ≤ a) (hcard : Nat.card G = s ^ a * r) :
    ∃ Q : Sylow s G, (Q : Subgroup G).Normal ∧ (Q : Subgroup G) ≠ ⊥ ∧ (Q : Subgroup G) ≠ ⊤ := by
  have : Fact s.Prime := ⟨hs⟩
  obtain ⟨Q⟩ := Sylow.nonempty (p := s) (G := G)
  obtain ⟨hQ_card, hQ_idx⟩ := sylow_card_of_factor (Nat.not_dvd_of_pos_of_lt hr.pos hrs) hcard Q
  have hns1 : Nat.card (Sylow s G) = 1 :=
    (hr.eq_one_or_self_of_dvd _ (hQ_idx ▸ Q.card_dvd_index)).resolve_right fun heq => by
      have hm := card_sylow_mod_eq_one (G := G) s
      rw [heq, Nat.mod_eq_of_lt hrs] at hm
      exact hr.ne_one hm
  have hnt := ne_bot_top_of_card
    (hQ_card.symm ▸ Nat.one_lt_pow (by omega : a ≠ 0) hs.one_lt) (by
      rw [hQ_card, hcard]
      exact lt_mul_of_one_lt_right (pow_pos hs.pos a) hr.one_lt)
  exact ⟨Q, sylow_normal_of_card_one Q hns1, hnt.left, hnt.right⟩

private lemma normal_sylow_two_of_card_twelve (hcard : Nat.card G = 12)
    (hnq4 : Nat.card (Sylow 3 G) = 4) (P : Sylow 2 G) : (P : Subgroup G).Normal := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hQcard : ∀ Q : Sylow 3 G, Nat.card Q = 3 := fun Q =>
    (sylow_card_of_factor (p := 3) (a := 1) (m := 4) (by decide) (by omega) Q).left.trans
      (by norm_num)
  have hPcard : ∀ P' : Sylow 2 G, Nat.card P' = 4 := fun P' =>
    (sylow_card_of_factor (p := 2) (a := 2) (m := 3) (by decide) (by omega) P').left.trans
      (by norm_num)
  have hfin_card : ∀ H : Subgroup G, (H : Set G).toFinset.card = Nat.card H := fun H => by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    rfl
  let U : Finset G := (Finset.univ : Finset (Sylow 3 G)).biUnion
    fun Q => ((Q : Subgroup G) : Set G).toFinset.erase 1
  have hU_card : U.card = 8 := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun Q _ => by
          rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr Q.one_mem), hfin_card, hQcard Q],
        Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hnq4]
    · intro Q₁ _ Q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      have hx_inf : x ∈ (Q₁ : Subgroup G) ⊓ (Q₂ : Subgroup G) :=
        ⟨Set.mem_toFinset.mp (Finset.mem_erase.mp hx₁).right,
          Set.mem_toFinset.mp (Finset.mem_erase.mp hx₂).right⟩
      have hinf3 : Nat.card ↥((Q₁ : Subgroup G) ⊓ (Q₂ : Subgroup G)) = 3 :=
        (Nat.prime_three.eq_one_or_self_of_dvd _ (by
          have h := Subgroup.card_dvd_of_le (H := (Q₁ : Subgroup G) ⊓ (Q₂ : Subgroup G))
            (K := (Q₁ : Subgroup G)) inf_le_left
          rwa [hQcard Q₁] at h)).resolve_left fun h1 =>
          (Finset.mem_erase.mp hx₁).left
            (Subgroup.mem_bot.mp (Subgroup.eq_bot_of_card_eq _ h1 ▸ hx_inf))
      exact hne (Sylow.ext (
        (Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hinf3, hQcard Q₁])).symm.trans
        (Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hinf3, hQcard Q₂]))))
  have huniq : ∀ P' : Sylow 2 G, ((P' : Subgroup G) : Set G).toFinset = Finset.univ \ U := fun P' =>
    Finset.eq_of_subset_of_card_le (fun x hxP =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxU => by
        rcases Finset.mem_biUnion.mp hxU with ⟨Q', _, hxQ⟩
        have hbot : (P' : Subgroup G) ⊓ (Q' : Subgroup G) = ⊥ :=
          inf_eq_bot_of_coprime_card (by
            rw [hPcard P', hQcard Q']
            decide)
        exact (Finset.mem_erase.mp hxQ).left (Subgroup.mem_bot.mp (hbot ▸
          ⟨Set.mem_toFinset.mp hxP, Set.mem_toFinset.mp (Finset.mem_erase.mp hxQ).right⟩))⟩) (by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← Nat.card_eq_fintype_card,
        hcard, hU_card, hfin_card, hPcard P'])
  have : Subsingleton (Sylow 2 G) := ⟨fun P₁ P₂ => Sylow.ext (SetLike.ext fun x => by
    simpa only [Set.mem_toFinset, SetLike.mem_coe] using
      Finset.ext_iff.mp ((huniq P₁).trans (huniq P₂).symm) x)⟩
  exact Sylow.normal_of_subsingleton P

end BurnsideSylow

/-- Burnside–Sylow `p * q` cyclicity theorem: every group of order `p * q` (`p < q` primes,
`p ∤ q - 1`) is cyclic. -/
theorem isCyclic_of_card_eq_prime_mul_prime (G : Type*) [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hnd : ¬ p ∣ q - 1)
    (hcard : Nat.card G = p * q) :
    IsCyclic G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_nd_q : ¬ p ∣ q := fun h => (hq.eq_one_or_self_of_dvd p h).elim hp.ne_one (by omega)
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  obtain ⟨Q, hQ_norm, _, _⟩ :=
    normal_sylow_of_card_prime_pow_mul hp hq hpq le_rfl (by rwa [pow_one, mul_comm])
  obtain ⟨hP_card, hP_idx⟩ := sylow_card_of_factor hp_nd_q (a := 1) (by rwa [pow_one]) P
  obtain ⟨hQ_card, _⟩ := sylow_card_of_factor (Nat.not_dvd_of_pos_of_lt hp.pos hpq)
    (a := 1) (by rwa [pow_one, mul_comm]) Q
  rw [pow_one] at hP_card hQ_card
  have hnp1 : Nat.card (Sylow p G) = 1 :=
    (hq.eq_one_or_self_of_dvd _ (hP_idx ▸ P.card_dvd_index)).resolve_right fun heq => by
      have hm := card_sylow_mod_eq_one (G := G) p
      rw [heq] at hm
      have := Nat.div_add_mod q p
      have := hq.pos
      exact hnd ⟨q / p, by omega⟩
  have hP_norm := sylow_normal_of_card_one P hnp1
  have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hp_nd_q
  have hinf_bot : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ :=
    inf_eq_bot_of_coprime_card (by rwa [hP_card, hQ_card])
  obtain ⟨x, hxP, hx_ord⟩ := exists_elem_orderOf_prime (p := p) hP_card
  obtain ⟨y, hyQ, hy_ord⟩ := exists_elem_orderOf_prime (p := q) hQ_card
  have hcomm_mem : x * y * x⁻¹ * y⁻¹ ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) :=
    ⟨(show x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) by group) ▸
        P.mul_mem hxP (hP_norm.conj_mem x⁻¹ (P.inv_mem hxP) y),
      Q.mul_mem (hQ_norm.conj_mem y hyQ x) (Q.inv_mem hyQ)⟩
  rw [hinf_bot, Subgroup.mem_bot] at hcomm_mem
  have hcomm : Commute x y := mul_inv_eq_one.mp (by
    rw [mul_inv_rev, ← mul_assoc]
    exact hcomm_mem)
  exact isCyclic_of_orderOf_eq_card (x * y) (by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hx_ord, hy_ord]),
      hx_ord, hy_ord, hcard])

private lemma eq_two_three_of_sq_mod_eq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hmod : p ^ 2 % q = 1) : p = 2 ∧ q = 3 := by
  have hq_dvd : q ∣ (p - 1) * (p + 1) := by
    have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      simpa only [one_pow, mul_comm] using Nat.sq_sub_sq p 1
    have := Nat.div_add_mod (p ^ 2) q
    have : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    exact hfac ▸ ⟨p ^ 2 / q, by omega⟩
  have hq_le_pp1 : q ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p)
    ((hq.dvd_mul.mp hq_dvd).resolve_left (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
      (by omega)))
  have hp2 : p = 2 := hp.eq_two_or_odd.resolve_right fun hodd => by
    have := hp.two_le
    rcases hq.eq_one_or_self_of_dvd 2 ⟨(p + 1) / 2, by omega⟩ with h1 | h2q <;> omega
  exact ⟨hp2, by omega⟩

/-- Every finite group of order `p * q` or `p ^ 2 * q` (distinct primes `p, q`) has a nontrivial
proper normal Sylow subgroup (`P : Sylow r G` for `r ∈ {p, q}`). -/
theorem exists_normal_sylow_of_card_pq_or_p2q (G : Type*) [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hcard : Nat.card G = p * q ∨ Nat.card G = p ^ 2 * q) :
    ∃ r, (r = p ∨ r = q) ∧
      ∃ P : Sylow r G, (P : Subgroup G).Normal ∧ (P : Subgroup G) ≠ ⊥ ∧ (P : Subgroup G) ≠ ⊤ := by
  rcases hcard with hpq | hp2q
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨q, Or.inr rfl,
        normal_sylow_of_card_prime_pow_mul hp hq hlt le_rfl (by rwa [pow_one, mul_comm])⟩
    · exact ⟨p, Or.inl rfl,
        normal_sylow_of_card_prime_pow_mul hq hp hgt le_rfl (by rwa [pow_one])⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : Fact p.Prime := ⟨hp⟩
      have : Fact q.Prime := ⟨hq⟩
      have hp_nd_q : ¬ p ∣ q := fun h => (hq.eq_one_or_self_of_dvd p h).elim hp.ne_one hne
      have hq_nd_p2 : ¬ q ∣ p ^ 2 := fun h =>
        Nat.not_dvd_of_pos_of_lt hp.pos hlt (hq.dvd_of_dvd_pow h)
      obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
      obtain ⟨Q⟩ := Sylow.nonempty (p := q) (G := G)
      obtain ⟨hP_card, _⟩ := sylow_card_of_factor hp_nd_q hp2q P
      obtain ⟨hQ_card, hQ_idx⟩ :=
        sylow_card_of_factor hq_nd_p2 (a := 1) (by rwa [pow_one, mul_comm]) Q
      rw [pow_one] at hQ_card
      have hnq_mod := card_sylow_mod_eq_one (G := G) q
      rcases (Nat.dvd_prime_pow hp).mp (hQ_idx ▸ Q.card_dvd_index) with ⟨r, hr_le, hr_eq⟩
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · have hnt := ne_bot_top_of_card (hQ_card.symm ▸ hq.one_lt) (by
          rw [hQ_card, hp2q]
          exact lt_mul_of_one_lt_left hq.pos (Nat.one_lt_pow two_ne_zero hp.one_lt))
        exact ⟨q, Or.inr rfl, Q, sylow_normal_of_card_one Q (hr_eq.trans (pow_zero p)),
          hnt.left, hnt.right⟩
      · rw [pow_one] at hr_eq
        rw [hr_eq, Nat.mod_eq_of_lt hlt] at hnq_mod
        exact absurd hnq_mod hp.ne_one
      · obtain ⟨rfl, rfl⟩ := eq_two_three_of_sq_mod_eq_one hp hq hlt (hr_eq ▸ hnq_mod)
        have hG12 : Nat.card G = 12 := hp2q.trans (by norm_num)
        have hP4 : Nat.card P = 4 := hP_card.trans (by norm_num)
        have hnt := ne_bot_top_of_card (N := (P : Subgroup G)) (by omega) (by omega)
        exact ⟨2, Or.inl rfl, P,
          normal_sylow_two_of_card_twelve hG12 (hr_eq.trans (by norm_num)) P, hnt.left, hnt.right⟩
    · exact ⟨p, Or.inl rfl, normal_sylow_of_card_prime_pow_mul hq hp hgt (by omega) hp2q⟩

/-- No finite group of order `p * q` or `p ^ 2 * q` (distinct primes `p, q`) is simple. -/
theorem not_isSimpleGroup_of_card_pq_or_p2q (G : Type*) [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hcard : Nat.card G = p * q ∨ Nat.card G = p ^ 2 * q) :
    ¬ IsSimpleGroup G := by
  intro hsimp
  obtain ⟨_, _, P, hN_norm, hN_bot, hN_top⟩ :=
    exists_normal_sylow_of_card_pq_or_p2q G hp hq hne hcard
  exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G)).elim hN_bot hN_top

end Cslib.GroupTheory.SylowAndGroupCohomology
