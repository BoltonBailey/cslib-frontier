/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Ironing.Discrete
public import CslibFrontier.GameTheory.Mechanism.Vickrey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical monopoly pricing, `DOP`, Example 13.23, and single-item `EM`

Empirical Myerson on `F_{b₋ᵢ}` ([HartlineKarlin2007], Definitions 13.19–13.21, Example 13.23, and
Exercise 13.4, pp. 338–340, 360): the `DOP` digital-goods auction and its parametric `k²`-bidder
worst-case family (`dopBadBids`), plus single-item `EM = Vickrey` via discrete ironing on `F_{b₋ᵢ}`.

## Main definitions

* `SingleParameter.empiricalSinglePriceRevenue`, `SingleParameter.empiricalCandidatePrices`,
  `SingleParameter.empiricalMonopolyPriceOn`, `SingleParameter.empiricalMonopolyPrice`: empirical
  single-price revenue and monopoly price `opt(F_{b₋ᵢ})`.
* `SingleParameter.dopMechanism`, `SingleParameter.dopBadBids`: `DOP` auction and `k²`-bidder
  worst-case bid family.
* `SingleParameter.empiricalDiscretePrior`, `SingleParameter.empiricalSingleItemAlloc`,
  `SingleParameter.empiricalSingleItemMechanism`: empirical discrete prior `F_{b₋ᵢ}` and
  single-item `EM`.

## Main results

* `SingleParameter.empiricalSinglePriceRevenue_le_empiricalMonopolyPriceOn`,
  `SingleParameter.empiricalMonopolyPrice_le_highestOtherBid`: optimality and upper bound for
  `empiricalMonopolyPrice`.
* `SingleParameter.dopMechanism_isDSIC`, `SingleParameter.dopMechanism_isIR`,
  `SingleParameter.dopMechanism_isNormalized`: incentive properties of `DOP`.
* `SingleParameter.empiricalSinglePriceRevenue_dopBadBids_opt`,
  `SingleParameter.dopMechanism_sum_payment_dopBadBids`: `DOP` achieves revenue `k` vs. optimal
  single-price revenue `k²` on `dopBadBids k` (`k ≥ 2`).
* `SingleParameter.empiricalDiscretePrior_val_last_eq`,
  `SingleParameter.empiricalSingleItemMechanism_allocation`,
  `SingleParameter.empiricalSingleItemMechanism_payment`: single-item `EM = Vickrey` on all
  nonnegative bid profiles ([HartlineKarlin2007], Exercise 13.4).

## References

* [J. D. Hartline and A. R. Karlin, *Profit Maximization in Mechanism Design*][HartlineKarlin2007]
* [R. B. Myerson, *Optimal Auction Design*][Myerson1981]
-/

public section

namespace Cslib.GameTheory.SingleParameter

section EmpiricalMyerson

open Classical in
/-- Total revenue `p · |{j ∈ S : bⱼ ≥ p}|` at uniform offer price `p`. -/
@[expose] noncomputable def empiricalSinglePriceRevenue {ι : Type*} (S : Finset ι) (b : ι → ℝ)
    (p : ℝ) : ℝ :=
  p * ((S.filter fun j => p ≤ b j).card : ℝ)

open Classical in
/-- Nonnegative candidate prices `{0} ∪ {bⱼ ≥ 0 | j ∈ S}` on `S`. -/
noncomputable def empiricalCandidatePrices {ι : Type*} (S : Finset ι) (b : ι → ℝ) : Finset ℝ :=
  insert 0 ((S.filter fun j => 0 ≤ b j).image b)

private theorem zero_mem_empiricalCandidatePrices {ι : Type*} (S : Finset ι) (b : ι → ℝ) :
    (0 : ℝ) ∈ empiricalCandidatePrices S b := by
  classical
  exact Finset.mem_insert_self 0 _

open Classical in
/-- Optimal single sale price `opt(F_S)` on bid subset `S`, breaking ties to the smallest optimal
nonnegative candidate price ([HartlineKarlin2007], Definitions 13.17 and 13.19). -/
noncomputable def empiricalMonopolyPriceOn {ι : Type*} (S : Finset ι) (b : ι → ℝ) : ℝ :=
  let C := empiricalCandidatePrices S b
  let maxR := C.sup' ⟨0, zero_mem_empiricalCandidatePrices S b⟩ (empiricalSinglePriceRevenue S b)
  let optC := C.filter fun p => empiricalSinglePriceRevenue S b p = maxR
  have hne : optC.Nonempty := by
    obtain ⟨p, hpC, hpmax⟩ :=
      Finset.exists_mem_eq_sup' ⟨0, zero_mem_empiricalCandidatePrices S b⟩
        (empiricalSinglePriceRevenue S b)
    exact ⟨p, Finset.mem_filter.2 ⟨hpC, hpmax.symm⟩⟩
  optC.min' hne

/-- **Empirical monopoly price** `opt(F_{b₋ᵢ})` from the other bids `b₋ᵢ`. -/
@[expose] noncomputable def empiricalMonopolyPrice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (i : ι) : ℝ :=
  empiricalMonopolyPriceOn (Finset.univ.erase i) b

theorem empiricalMonopolyPriceOn_mem_candidates {ι : Type*} (S : Finset ι) (b : ι → ℝ) :
    empiricalMonopolyPriceOn S b ∈ empiricalCandidatePrices S b := by
  classical
  unfold empiricalMonopolyPriceOn
  exact (Finset.mem_filter.1 (Finset.min'_mem _ _)).1

theorem empiricalMonopolyPriceOn_nonneg {ι : Type*} (S : Finset ι) (b : ι → ℝ) :
    0 ≤ empiricalMonopolyPriceOn S b := by
  classical
  have hmem := empiricalMonopolyPriceOn_mem_candidates S b
  simp only [empiricalCandidatePrices, Finset.mem_insert, Finset.mem_image,
    Finset.mem_filter] at hmem
  exact hmem.elim (·.ge) fun ⟨_, ⟨_, hbj⟩, heq⟩ => heq ▸ hbj

/-- `empiricalMonopolyPriceOn S b` maximizes `empiricalSinglePriceRevenue S b p` over all `p`. -/
theorem empiricalSinglePriceRevenue_le_empiricalMonopolyPriceOn {ι : Type*} (S : Finset ι)
    (b : ι → ℝ) (p : ℝ) :
    empiricalSinglePriceRevenue S b p ≤
      empiricalSinglePriceRevenue S b (empiricalMonopolyPriceOn S b) := by
  classical
  let C := empiricalCandidatePrices S b
  let R := empiricalSinglePriceRevenue S b
  have h0C : (0 : ℝ) ∈ C := zero_mem_empiricalCandidatePrices S b
  have hopt_mem : empiricalMonopolyPriceOn S b ∈ C.filter fun q => R q = C.sup' ⟨0, h0C⟩ R := by
    unfold empiricalMonopolyPriceOn
    exact Finset.min'_mem _ _
  change R p ≤ R (empiricalMonopolyPriceOn S b)
  rw [(Finset.mem_filter.1 hopt_mem).2]
  have h0_le : 0 ≤ C.sup' ⟨0, h0C⟩ R := by
    simpa only [R, empiricalSinglePriceRevenue, zero_mul] using Finset.le_sup' R h0C
  rcases le_or_gt p 0 with hp0 | hp_pos
  · exact (mul_nonpos_of_nonpos_of_nonneg hp0 (Nat.cast_nonneg _)).trans h0_le
  · by_cases hW : (S.filter fun j => p ≤ b j).Nonempty
    · obtain ⟨j₀, hj₀, hmin⟩ := (S.filter fun j => p ≤ b j).exists_min_image b hW
      obtain ⟨hj₀S, hp_le_bj₀⟩ := Finset.mem_filter.1 hj₀
      have hbj₀_cand : b j₀ ∈ C := Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨j₀, Finset.mem_filter.2 ⟨hj₀S, hp_pos.le.trans hp_le_bj₀⟩, rfl⟩)
      have hsub : (S.filter fun j => p ≤ b j) ⊆ S.filter fun j => b j₀ ≤ b j := fun j hj =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).1, hmin j hj⟩
      exact (mul_le_mul hp_le_bj₀ (mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)
        (hp_pos.le.trans hp_le_bj₀)).trans (Finset.le_sup' R hbj₀_cand)
    · rw [Finset.not_nonempty_iff_eq_empty] at hW
      simpa only [R, empiricalSinglePriceRevenue, hW, Finset.card_empty, Nat.cast_zero,
        mul_zero] using h0_le

theorem empiricalMonopolyPrice_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℝ)
    (i : ι) : 0 ≤ empiricalMonopolyPrice b i :=
  empiricalMonopolyPriceOn_nonneg _ _

@[simp]
theorem empiricalMonopolyPrice_update {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℝ)
    (i : ι) (z : ℝ) :
    empiricalMonopolyPrice (Function.update b i z) i = empiricalMonopolyPrice b i := by
  classical
  let S := Finset.univ.erase i
  have hb : ∀ j ∈ S, Function.update b i z j = b j :=
    fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  have hcand : empiricalCandidatePrices S (Function.update b i z) =
      empiricalCandidatePrices S b := by
    simp only [empiricalCandidatePrices]
    rw [Finset.filter_congr fun j hj => by rw [hb j hj],
      Finset.image_congr fun j hj => hb j (Finset.mem_filter.1 hj).1]
  have hrev (p : ℝ) : empiricalSinglePriceRevenue S (Function.update b i z) p =
      empiricalSinglePriceRevenue S b p := by
    simp only [empiricalSinglePriceRevenue]
    rw [Finset.filter_congr fun j hj => by rw [hb j hj]]
  unfold empiricalMonopolyPrice
  change empiricalMonopolyPriceOn S (Function.update b i z) = empiricalMonopolyPriceOn S b
  unfold empiricalMonopolyPriceOn
  simp_rw [hcand, hrev]

/-- `empiricalMonopolyPrice b i` never exceeds `Vickrey.highestOtherBid b i`. -/
theorem empiricalMonopolyPrice_le_highestOtherBid {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : ι → ℝ) (i : ι) :
    empiricalMonopolyPrice b i ≤ Vickrey.highestOtherBid b i := by
  classical
  unfold empiricalMonopolyPrice
  have hmem := empiricalMonopolyPriceOn_mem_candidates (Finset.univ.erase i) b
  simp only [empiricalCandidatePrices, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_erase, Finset.mem_univ, and_true] at hmem
  exact hmem.elim (· ▸ Vickrey.highestOtherBid_nonneg b i)
    fun ⟨_, ⟨hji, _⟩, heq⟩ => heq ▸ Vickrey.le_highestOtherBid hji

open Classical in
/-- **Deterministic Optimal Price auction (`DOP`)** ([HartlineKarlin2007], Definition 13.21,
p. 340): offers each bidder `i` the bid-independent price `opt(F_{b₋ᵢ})`. -/
@[expose] noncomputable def dopMechanism {ι : Type*} [Fintype ι] [DecidableEq ι] : Mechanism ι where
  allocation b i := if empiricalMonopolyPrice b i ≤ b i then 1 else 0
  payment b i := if empiricalMonopolyPrice b i ≤ b i then empiricalMonopolyPrice b i else 0

theorem dopMechanism_isDSIC {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (dopMechanism (ι := ι)).IsDSIC := fun i b v _ _ => by
  simp only [Mechanism.utility, dopMechanism, empiricalMonopolyPrice_update, Function.update_self]
  split_ifs <;> linarith

theorem dopMechanism_isIR {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (dopMechanism (ι := ι)).IsIR := fun i b _ => by
  simp only [Mechanism.utility, dopMechanism]
  split_ifs <;> linarith

theorem dopMechanism_isNormalized {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (dopMechanism (ι := ι)).IsNormalized := fun i b _ => by
  simp only [dopMechanism, empiricalMonopolyPrice_update, Function.update_self]
  split_ifs with h
  · exact le_antisymm h (empiricalMonopolyPrice_nonneg b i)
  · rfl

/-- Parametric `k²`-bidder worst-case bid family generalizing [HartlineKarlin2007], Example 13.23
(p. 340, `k = 10`): the first `k` bidders bid `k` and the remaining `k² − k` bid `1`. -/
def dopBadBids (k : ℕ) (i : Fin (k ^ 2)) : ℝ :=
  if i.val < k then k else 1

private theorem mem_empiricalCandidatePrices_dopBadBids {k : ℕ} {S : Finset (Fin (k ^ 2))} {p : ℝ}
    (hp : p ∈ empiricalCandidatePrices S (dopBadBids k)) :
    p = 0 ∨ p = 1 ∨ p = k := by
  classical
  simp only [empiricalCandidatePrices, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hp
  rcases hp with rfl | ⟨j, _, rfl⟩
  · exact Or.inl rfl
  · simp only [dopBadBids]
    split_ifs <;> simp

private theorem filter_univ_coe_le_dopBadBids {k : ℕ} (hk : 2 ≤ k) (hk_sq : k < k ^ 2)
    (inst : DecidablePred fun j : Fin (k ^ 2) => (k : ℝ) ≤ dopBadBids k j) :
    @Finset.filter _ _ inst Finset.univ = Finset.Iio ⟨k, hk_sq⟩ := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  ext j
  rw [@Finset.mem_filter _ _ inst]
  simp only [Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def, dopBadBids]
  split_ifs with hj
  · exact ⟨fun _ => hj, fun _ => le_rfl⟩
  · exact ⟨fun h => absurd h (not_le.2 hk1), fun h => absurd h hj⟩

private theorem empiricalSinglePriceRevenue_dopBadBids_one {k : ℕ} (hk : 1 ≤ k)
    (S : Finset (Fin (k ^ 2))) :
    empiricalSinglePriceRevenue S (dopBadBids k) 1 = (S.card : ℝ) := by
  classical
  have hfilt : (S.filter fun j => (1 : ℝ) ≤ dopBadBids k j) = S :=
    Finset.filter_eq_self.2 fun j _ => by
      simp only [dopBadBids]
      split_ifs <;> simp [hk]
  simp only [empiricalSinglePriceRevenue, hfilt, one_mul]

/-- For every `k ≥ 2`, the optimal single-price revenue on `dopBadBids k` is `k²`. -/
theorem empiricalSinglePriceRevenue_dopBadBids_opt {k : ℕ} (hk : 2 ≤ k) :
    empiricalSinglePriceRevenue Finset.univ (dopBadBids k)
      (empiricalMonopolyPriceOn Finset.univ (dopBadBids k)) = (k : ℝ) ^ 2 := by
  have hrev_k : empiricalSinglePriceRevenue Finset.univ (dopBadBids k) k = (k : ℝ) ^ 2 := by
    simp only [empiricalSinglePriceRevenue, filter_univ_coe_le_dopBadBids hk (by nlinarith),
      Fin.card_Iio]
    ring
  have hrev_1 : empiricalSinglePriceRevenue Finset.univ (dopBadBids k) 1 = (k : ℝ) ^ 2 := by
    simp only [empiricalSinglePriceRevenue_dopBadBids_one (by omega : 1 ≤ k), Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow]
  refine le_antisymm ?_ (by
    simpa only [hrev_1] using
      empiricalSinglePriceRevenue_le_empiricalMonopolyPriceOn Finset.univ (dopBadBids k) 1)
  rcases mem_empiricalCandidatePrices_dopBadBids
      (empiricalMonopolyPriceOn_mem_candidates Finset.univ (dopBadBids k)) with h0 | h1 | hk'
  · rw [h0, empiricalSinglePriceRevenue, zero_mul]
    positivity
  · rw [h1, hrev_1]
  · rw [hk', hrev_k]

private theorem dopBadBids_empiricalMonopolyPrice {k : ℕ} (hk : 2 ≤ k) (i : Fin (k ^ 2)) :
    empiricalMonopolyPrice (dopBadBids k) i = if i.val < k then (1 : ℝ) else (k : ℝ) := by
  have hk_lt_sq : k < k ^ 2 := by nlinarith
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  let cut : Fin (k ^ 2) := ⟨k, hk_lt_sq⟩
  let S := Finset.univ.erase i
  let R := empiricalSinglePriceRevenue S (dopBadBids k)
  have h1_val : R 1 = (k : ℝ) ^ 2 - 1 := by
    simp only [R, S, empiricalSinglePriceRevenue_dopBadBids_one (by omega : 1 ≤ k),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by nlinarith : 1 ≤ k ^ 2), Nat.cast_pow, Nat.cast_one]
  have hk_val : R k = if i.val < k then (k : ℝ) * (k - 1) else (k : ℝ) ^ 2 := by
    simp only [R, S, empiricalSinglePriceRevenue, Finset.filter_erase,
      filter_univ_coe_le_dopBadBids hk hk_lt_sq]
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceIte,
        Finset.card_erase_of_mem (Finset.mem_Iio.2 hi : i ∈ Finset.Iio cut),
        Fin.card_Iio, cut, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    · have hinot : i ∉ Finset.Iio cut := by simpa only [Finset.mem_Iio, Fin.lt_def] using hi
      simp only [hi, ↓reduceIte, Finset.erase_eq_of_notMem hinot, Fin.card_Iio, cut]
      ring
  unfold empiricalMonopolyPrice
  set pStar := empiricalMonopolyPriceOn S (dopBadBids k)
  have hge1 : (k : ℝ) ^ 2 - 1 ≤ R pStar :=
    h1_val.symm.trans_le (empiricalSinglePriceRevenue_le_empiricalMonopolyPriceOn S _ 1)
  have hgek : (if i.val < k then (k : ℝ) * (k - 1) else (k : ℝ) ^ 2) ≤ R pStar :=
    hk_val.symm.trans_le (empiricalSinglePriceRevenue_le_empiricalMonopolyPriceOn S _ k)
  rcases mem_empiricalCandidatePrices_dopBadBids
      (empiricalMonopolyPriceOn_mem_candidates S (dopBadBids k)) with h0 | h1 | hk'
  · rw [show pStar = 0 from h0] at hge1
    simp only [R, empiricalSinglePriceRevenue, zero_mul] at hge1
    nlinarith
  · split_ifs with hi
    · exact h1
    · rw [show pStar = 1 from h1, h1_val, ite_eq_right hi] at hgek
      nlinarith
  · split_ifs with hi
    · rw [show pStar = k from hk', hk_val, ite_eq_left hi] at hge1
      nlinarith
    · exact hk'

/-- **Unbounded worst-case competitive ratio of `DOP`** (parametric generalization of
[HartlineKarlin2007], Example 13.23, p. 340): on `dopBadBids k` (`k ≥ 2`), `DOP` collects total
revenue `k` against optimal single-price revenue `k²`. -/
theorem dopMechanism_sum_payment_dopBadBids {k : ℕ} (hk : 2 ≤ k) :
    ∑ i : Fin (k ^ 2), dopMechanism.payment (dopBadBids k) i = k := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  let cut : Fin (k ^ 2) := ⟨k, by nlinarith⟩
  have hpay (i : Fin (k ^ 2)) :
      dopMechanism.payment (dopBadBids k) i = if i ∈ Finset.Iio cut then 1 else 0 := by
    by_cases hi : i.val < k <;>
      simp [dopMechanism, dopBadBids_empiricalMonopolyPrice hk i, dopBadBids, Finset.mem_Iio,
        cut, Fin.lt_def, hi, hk1.le, not_le.2 hk1]
  simp_rw [hpay]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Fin.card_Iio]
  simp only [cut, nsmul_eq_mul, mul_one]

open Classical in
/-- The **empirical discrete prior `F_{b₋ᵢ}`** on the distinct bid values of bidders `j ≠ i`
([HartlineKarlin2007], Definition 13.20, pp. 338–339). -/
noncomputable def empiricalDiscretePrior {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (i : ι) (hne : (Finset.univ.erase i).Nonempty)
    (hb : ∀ j ∈ Finset.univ.erase i, 0 ≤ b j) :
    DiscretePrior (((Finset.univ.erase i).image b).card - 1) :=
  let E := Finset.univ.erase i
  let S : Finset ℝ := E.image b
  have hScard : S.card = (S.card - 1) + 1 := (Nat.succ_pred_eq_of_pos (hne.image b).card_pos).symm
  let val : Fin (S.card - 1 + 1) → ℝ := fun k => S.orderEmbOfFin hScard k
  { val := val
    prob := fun k => ((E.filter fun j => b j = val k).card : ℝ) / (E.card : ℝ)
    strictMono := (S.orderEmbOfFin hScard).strictMono
    val_zero_nonneg := by
      obtain ⟨j, hj, hbj⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem S hScard 0)
      change 0 ≤ S.orderEmbOfFin hScard 0
      exact hbj ▸ hb j hj
    prob_pos := fun k => by
      obtain ⟨j, hj, hbj⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem S hScard k)
      exact div_pos (by exact_mod_cast Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, hbj⟩⟩)
        (by exact_mod_cast Finset.card_pos.2 hne)
    sum_prob := by
      have hcard_sum :
          ∑ k : Fin (S.card - 1 + 1), (E.filter fun j => b j = val k).card = E.card := by
        convert (Equiv.sum_comp (S.orderIsoOfFin hScard).toEquiv
          fun y : S => (E.filter fun j => b j = y).card).trans
          ((Finset.sum_coe_sort S _).trans (Finset.card_eq_sum_card_image b E).symm) using 2
        simp only [val, OrderIso.coe_toEquiv, Finset.coe_orderIsoOfFin_apply]
        exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
      rw [← Finset.sum_div, show (∑ k : Fin (S.card - 1 + 1),
          ((E.filter fun j => b j = val k).card : ℝ)) = (E.card : ℝ) from by
            exact_mod_cast hcard_sum]
      exact div_self (by exact_mod_cast (Finset.card_pos.2 hne).ne') }

/-- Strict order-embedding value of support point `k` in `empiricalDiscretePrior b i hne hb`. -/
theorem empiricalDiscretePrior_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (i : ι) (hne : (Finset.univ.erase i).Nonempty)
    (hb : ∀ j ∈ Finset.univ.erase i, 0 ≤ b j)
    (k : Fin (((Finset.univ.erase i).image b).card - 1 + 1)) :
    (empiricalDiscretePrior b i hne hb).val k =
      ((Finset.univ.erase i).image b).orderEmbOfFin
        (Nat.succ_pred_eq_of_pos (hne.image b).card_pos).symm k := by
  classical
  rfl

/-- Empirical probability mass of support point `k` in `empiricalDiscretePrior b i hne hb`. -/
theorem empiricalDiscretePrior_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (i : ι) (hne : (Finset.univ.erase i).Nonempty)
    (hb : ∀ j ∈ Finset.univ.erase i, 0 ≤ b j)
    (k : Fin (((Finset.univ.erase i).image b).card - 1 + 1)) :
    (empiricalDiscretePrior b i hne hb).prob k =
      (((Finset.univ.erase i).filter fun j =>
          b j = (empiricalDiscretePrior b i hne hb).val k).card : ℝ) /
        ((Finset.univ.erase i).card : ℝ) := by
  classical
  rfl

/-- The top support value of `empiricalDiscretePrior b i hne hb` equals
`Vickrey.highestOtherBid b i`. -/
theorem empiricalDiscretePrior_val_last_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : ι → ℝ) (i : ι) (hne : (Finset.univ.erase i).Nonempty)
    (hb : ∀ j ∈ Finset.univ.erase i, 0 ≤ b j) :
    (empiricalDiscretePrior b i hne hb).val
        (Fin.last (((Finset.univ.erase i).image b).card - 1)) =
      Vickrey.highestOtherBid b i := by
  classical
  let S : Finset ℝ := (Finset.univ.erase i).image b
  have hScard : S.card = (S.card - 1) + 1 := (Nat.succ_pred_eq_of_pos (hne.image b).card_pos).symm
  let D := empiricalDiscretePrior b i hne hb
  refine le_antisymm ?_ (Vickrey.highestOtherBid_le_iff.2 ⟨D.val_nonneg _, fun j hj => ?_⟩)
  · have hlast_mem : D.val (Fin.last (S.card - 1)) ∈ S :=
      Finset.orderEmbOfFin_mem S hScard (Fin.last _)
    obtain ⟨j, hj, hbj⟩ := Finset.mem_image.1 hlast_mem
    exact hbj ▸ Vickrey.le_highestOtherBid (Finset.ne_of_mem_erase hj)
  · have hmemS : b j ∈ (S : Set ℝ) :=
      Finset.mem_coe.2 (Finset.mem_image_of_mem b (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))
    rw [← Finset.range_orderEmbOfFin S hScard] at hmemS
    obtain ⟨k, hk⟩ := hmemS
    exact (hk : D.val k = b j) ▸ D.strictMono.monotone (Fin.le_last k)

open Classical in
/-- **Single-item Empirical Myerson (`EM`) allocation rule** ([HartlineKarlin2007], Definition 13.20
and Exercise 13.4, pp. 338–339, 360). -/
@[expose] noncomputable def empiricalSingleItemAlloc {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : ι → ℝ) (i : ι) : ℝ :=
  if hne : (Finset.univ.erase i).Nonempty then
    if hb : ∀ j ∈ Finset.univ.erase i, 0 ≤ b j then
      let D := empiricalDiscretePrior b i hne hb
      if 0 ≤ D.ironedVirtualBid (b i) ∧
          ∀ j, j ≠ i → D.ironedVirtualBid (b j) ≤ D.ironedVirtualBid (b i) ∧
            (j < i → D.ironedVirtualBid (b j) < D.ironedVirtualBid (b i)) then 1 else 0
    else Vickrey.allocation b i
  else if 0 ≤ b i then 1 else 0

/-- **Empirical Myerson single-item mechanism (`EM`)** ([HartlineKarlin2007], Definition 13.20 and
Exercise 13.4). -/
@[expose] noncomputable def empiricalSingleItemMechanism {ι : Type*} [Fintype ι] [LinearOrder ι] :
    Mechanism ι :=
  criticalBidMechanism empiricalSingleItemAlloc

/-- **Single-item `EM` has the exact Vickrey allocation** on every nonnegative bid profile `b ≥ 0`
([HartlineKarlin2007], Exercise 13.4, p. 360). -/
theorem empiricalSingleItemMechanism_allocation {ι : Type*} [Fintype ι] [LinearOrder ι]
    {b : ι → ℝ} (hb : 0 ≤ b) :
    empiricalSingleItemMechanism.allocation b = Vickrey.mechanism.allocation b := by
  classical
  funext i
  change empiricalSingleItemAlloc b i = Vickrey.allocation b i
  unfold empiricalSingleItemAlloc
  by_cases hne : (Finset.univ.erase i).Nonempty
  · have hb' : ∀ j ∈ Finset.univ.erase i, 0 ≤ b j := fun j _ => hb j
    rw [dite_eq_left hne, dite_eq_left hb', Vickrey.allocation]
    dsimp only
    let D := empiricalDiscretePrior b i hne hb'
    set M : ℝ := Vickrey.highestOtherBid b i
    have htop : D.val (Fin.last _) = M := empiricalDiscretePrior_val_last_eq b i hne hb'
    have hge {z : ℝ} : M ≤ D.ironedVirtualBid z ↔ M ≤ z := htop ▸ D.ironedVirtualBid_ge_last_iff
    have hgt {z : ℝ} : M < D.ironedVirtualBid z ↔ M < z := htop ▸ D.ironedVirtualBid_gt_last_iff
    have hlast_phi : D.ironedVirtualBid M = M := htop ▸ D.ironedVirtualBid_last
    have hle {j : ι} (hj : j ≠ i) : b j ≤ M := Vickrey.le_highestOtherBid hj
    obtain ⟨j₀, hj₀, hbj₀⟩ := Finset.mem_image.1
      (Finset.orderEmbOfFin_mem ((Finset.univ.erase i).image b)
        (Nat.succ_pred_eq_of_pos (hne.image b).card_pos).symm (Fin.last _))
    have hbj₀M : b j₀ = M := hbj₀.trans htop
    have hj₀_ne : j₀ ≠ i := Finset.ne_of_mem_erase hj₀
    refine ite_congr (propext ⟨?_, ?_⟩) (fun _ => rfl) (fun _ => rfl)
    · rintro ⟨_, hall⟩ j hj
      have hbi_ge : M ≤ b i := hge.1 (hlast_phi ▸ hbj₀M ▸ (hall j₀ hj₀_ne).1)
      refine ⟨(hle hj).trans hbi_ge, fun hji => (hle hj).eq_or_lt.elim
        (fun hjeq => hjeq.symm ▸ hgt.1 (hlast_phi ▸ hjeq ▸ (hall j hj).2 hji))
        (·.trans_le hbi_ge)⟩
    · intro hwin
      have hphi_ge : M ≤ D.ironedVirtualBid (b i) := hge.2 (hbj₀M ▸ (hwin j₀ hj₀_ne).1)
      refine ⟨(Vickrey.highestOtherBid_nonneg b i).trans hphi_ge, fun j hj => ?_⟩
      rcases (hle hj).eq_or_lt with hjeq | hjlt
      · rw [hjeq, hlast_phi]
        exact ⟨hphi_ge, fun hji => hgt.2 (hjeq ▸ (hwin j hj).2 hji)⟩
      · have hlt := htop ▸ D.ironedVirtualBid_lt_last_of_lt (htop.symm ▸ hjlt)
        exact ⟨hlt.le.trans hphi_ge, fun _ => hlt.trans_le hphi_ge⟩
  · have hbi : (0 : ℝ) ≤ b i := hb i
    have hwin : Vickrey.Wins b i := fun j hj =>
      False.elim (hne ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩)
    rw [dite_eq_right hne, ite_eq_left hbi, Vickrey.allocation, ite_eq_left hwin]

/-- **Single-item `EM` has the exact Vickrey payment** on every nonnegative bid profile `b ≥ 0`
([HartlineKarlin2007], Exercise 13.4, p. 360). -/
theorem empiricalSingleItemMechanism_payment {ι : Type*} [Fintype ι] [LinearOrder ι]
    {b : ι → ℝ} (hb : 0 ≤ b) :
    empiricalSingleItemMechanism.payment b = Vickrey.mechanism.payment b := by
  funext i
  have hcrit : criticalBid empiricalSingleItemAlloc b i = criticalBid Vickrey.allocation b i :=
    congrArg sInf <| Set.ext fun z => and_congr_right fun hz => by
      rw [show empiricalSingleItemAlloc (Function.update b i z) i =
          Vickrey.allocation (Function.update b i z) i from
        congrFun (empiricalSingleItemMechanism_allocation (update_nonneg hb i hz)) i]
  change criticalBid empiricalSingleItemAlloc b i * empiricalSingleItemMechanism.allocation b i =
    Vickrey.highestOtherBid b i * Vickrey.mechanism.allocation b i
  rw [hcrit, Vickrey.criticalBid_allocation,
    congrFun (empiricalSingleItemMechanism_allocation hb) i]

theorem empiricalSingleItemMechanism_isDSIC {ι : Type*} [Fintype ι] [LinearOrder ι] :
    (empiricalSingleItemMechanism (ι := ι)).IsDSIC :=
  Vickrey.mechanism_isDSIC.congr fun _ hb =>
    ⟨(empiricalSingleItemMechanism_allocation hb).symm,
      (empiricalSingleItemMechanism_payment hb).symm⟩

theorem empiricalSingleItemMechanism_isIR {ι : Type*} [Fintype ι] [LinearOrder ι] :
    (empiricalSingleItemMechanism (ι := ι)).IsIR :=
  Vickrey.mechanism_isIR.congr fun _ hb =>
    ⟨(empiricalSingleItemMechanism_allocation hb).symm,
      (empiricalSingleItemMechanism_payment hb).symm⟩

end EmpiricalMyerson

end Cslib.GameTheory.SingleParameter
