/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Cooperative.MulticastCostSharing.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import CslibFrontier.Foundations.NumberTheory.Harmonic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Link Multicast Public Good: Impossibility, GSP Failure, and `(H_n - 1) C` Welfare Loss

Canonical single-link excludable public-good instance (`singleLinkMulticast`) and sharp mechanism
separations ([MoulinShenker2001]; [FeigenbaumPapadimitriouShenker2001];
[FeigenbaumSchapiraShenker2007], Exercise 14.4).

## Main definitions

* `Cslib.GameTheory.singleLinkMulticast`: canonical single-link excludable public good of cost `C`.

## Main results

* `Cslib.GameTheory.exists_beneficial_deviation_mcMechanism_singleLink`: constructed
  nonnegative-domain beneficial coalition deviation solving the `MC` half of
  [FeigenbaumSchapiraShenker2007], Exercise 14.4 (Cambridge 2007, printed p. 384, PDF p. 405),
  under the rooted-tree multicast model and `MC`/`SH` definitions of
  [FeigenbaumPapadimitriouShenker2001], §§2.1–2.2, pp. 24–26.
* `Cslib.GameTheory.not_mcMechanism_isGroupStrategyproof_singleLink`: all-real negation corollary
  refuting `CostSharingMechanism.IsGroupStrategyproof` for `mcMechanism`.
* `Cslib.GameTheory.not_exists_dsic_budgetBalanced_welfareMaximizing_singleLink`: impossibility of
  DSIC + voluntary participation + no positive transfers + `1`-budget balance + efficiency.
* `Cslib.GameTheory.netWelfare_sub_shMechanism_le_harmonic_sub_one`,
  `Cslib.GameTheory.exists_welfareLoss_gt_harmonic_sub_one`: tight `(H_n - 1) C` minimax welfare
  loss of `SH` among `1`-budget-balanced cross-monotonic Moulin mechanisms.

## References

* [H. Moulin, S. Shenker, *Strategyproof Sharing of Submodular Costs: Budget Balance versus
  Efficiency*][MoulinShenker2001]
* [J. Feigenbaum, C. H. Papadimitriou, S. Shenker, *Sharing the Cost of Multicast
  Transmissions*][FeigenbaumPapadimitriouShenker2001]
* [J. Feigenbaum, M. Schapira, S. Shenker, *Distributed Algorithmic Mechanism
  Design*][FeigenbaumSchapiraShenker2007]
-/

public section

namespace Cslib.GameTheory

open Finset

/-- Canonical **single-link multicast instance** (an excludable public good of cost `C ≥ 0`): root
`false`, link `(false, true)` of cost `C`, with all receivers `A` located at `true`. -/
def singleLinkMulticast (A : Type*) (C : ℝ) (hC : 0 ≤ C) : MulticastInstance Bool A where
  tree :=
    { root := false
      parent := fun _ => false
      parent_root := rfl
      reaches_root := fun _ => ⟨1, rfl⟩ }
  edgeCost b := if b then C else 0
  edgeCost_root := rfl
  edgeCost_nonneg b := by cases b <;> [exact le_rfl; exact hC]
  loc _ := true

@[simp]
theorem singleLinkMulticast_cost {A : Type*} (C : ℝ) (hC : 0 ≤ C) (R : Finset A) :
    (singleLinkMulticast A C hC).toCostSharingGame.cost R = if R.Nonempty then C else 0 := by
  rw [MulticastInstance.toCostSharingGame_cost_eq_sum, Fintype.sum_bool]
  have hex : (∃ i ∈ R, (singleLinkMulticast A C hC).tree.IsAncestor true
      ((singleLinkMulticast A C hC).loc i)) ↔ R.Nonempty :=
    ⟨fun ⟨i, hi, _⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi, 0, rfl⟩⟩
  simp only [hex]
  simp only [singleLinkMulticast, ↓reduceIte, Bool.false_eq_true, ite_self, add_zero]

theorem singleLinkMulticast_shShare {A : Type*} [DecidableEq A] (C : ℝ) (hC : 0 ≤ C)
    (R : Finset A) (i : A) :
    (singleLinkMulticast A C hC).shShare R i = if i ∈ R then C / (R.card : ℝ) else 0 := by
  rw [MulticastInstance.shShare_apply]
  by_cases hi : i ∈ R
  · have hanc (j : A) : (singleLinkMulticast A C hC).tree.IsAncestor true
        ((singleLinkMulticast A C hC).loc j) := ⟨0, rfl⟩
    simp only [hi, ↓reduceIte, Finset.sum_filter, Fintype.sum_bool]
    rw [ite_eq_left (hanc i), Finset.filter_true_of_mem fun j _ => hanc j]
    simp [singleLinkMulticast]
  · simp [hi]

private theorem sum_le_of_eq_zero_outside {α : Type*} {S T : Finset α}
    {f : α → ℝ} (h0 : ∀ x ∈ S, x ∉ T → f x = 0) (hnn : ∀ x ∈ T, 0 ≤ f x) :
    ∑ x ∈ S, f x ≤ ∑ x ∈ T, f x := by
  classical
  exact (Finset.sum_subset Finset.inter_subset_left fun x hx h =>
      h0 x hx fun hxT => h (Finset.mem_inter.mpr ⟨hx, hxT⟩)).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun x hx _ => hnn x hx)

private theorem singleLinkMulticast_netWelfare {A : Type*} (C : ℝ) (hC : 0 ≤ C) (b : A → ℝ)
    (R : Finset A) :
    (singleLinkMulticast A C hC).netWelfare b R =
      (∑ i ∈ R, b i) - if R.Nonempty then C else 0 := by
  rw [MulticastInstance.netWelfare_apply, singleLinkMulticast_cost]

private theorem exists_other_in_pair {A : Type*} [DecidableEq A] {i₀ i₁ k : A} (hne : i₀ ≠ i₁)
    (hk : k ∈ ({i₀, i₁} : Finset A)) :
    ∃ j ∈ ({i₀, i₁} : Finset A), j ≠ k ∧ ({i₀, i₁} : Finset A) = {k, j} := by
  rcases Finset.mem_insert.mp hk with rfl | h1
  · exact ⟨i₁, by simp, hne.symm, rfl⟩
  · rw [Finset.mem_singleton.mp h1]
    exact ⟨i₀, by simp, hne, Finset.pair_comm i₀ i₁⟩

private theorem singleLinkMulticast_netWelfare_le {A : Type*} {C : ℝ} (hC : 0 ≤ C)
    {b : A → ℝ} {S T : Finset A} {M : ℝ} (h0 : ∀ x ∈ S, x ∉ T → b x = 0)
    (hnn : ∀ x ∈ T, 0 ≤ b x) (hM0 : 0 ≤ M) (hMT : (∑ x ∈ T, b x) - C ≤ M) :
    (singleLinkMulticast A C hC).netWelfare b S ≤ M := by
  rw [singleLinkMulticast_netWelfare]
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp only [Finset.sum_empty, Finset.not_nonempty_empty, ↓reduceIte, sub_self, hM0]
  · rw [ite_eq_left hSne]
    linarith [sum_le_of_eq_zero_outside h0 hnn]

private theorem singleLinkMulticast_netWelfare_pair {A : Type*} [DecidableEq A]
    {C : ℝ} (hC : 0 ≤ C) (b : A → ℝ) {x y : A} (hne : x ≠ y) :
    (singleLinkMulticast A C hC).netWelfare b {x, y} = b x + b y - C := by
  rw [singleLinkMulticast_netWelfare, Finset.sum_pair hne, ite_eq_left ⟨x, by simp⟩]

private theorem singleLinkMulticast_netWelfare_le_of_notMem {A : Type*}
    {C : ℝ} (hC : 0 ≤ C) {b : A → ℝ} {m j : A} {R : Finset A}
    (h0 : ∀ x, x ≠ m → x ≠ j → b x = 0) (hbj : 0 ≤ b j) (hmR : m ∉ R) :
    (singleLinkMulticast A C hC).netWelfare b R ≤ max 0 (b j - C) :=
  singleLinkMulticast_netWelfare_le hC (T := {j})
    (fun x hxR hxj => h0 x (fun h => hmR (h ▸ hxR)) (Finset.mem_singleton.not.mp hxj))
    (fun _ hx => Finset.mem_singleton.mp hx ▸ hbj) (le_max_left _ _)
    ((Finset.sum_singleton b j).symm ▸ le_max_right _ _)

/-- **Nonnegative-domain beneficial coalition deviation against `mcMechanism`**: on
`singleLinkMulticast A C hC.le` with at least two receivers (`2 ≤ Fintype.card A`) and positive
link cost (`0 < C`), there exist a nonnegative true valuation profile `u` (`∀ i, 0 ≤ u i`), a
nonnegative misreport profile `z` (`∀ i, 0 ≤ z i`), and a coalition `S : Finset A` such that under
`mcMechanism` and the joint deviation `S.piecewise z u`, every member of `S` is weakly better off
and at least one member of `S` is strictly better off.

This is a constructed solution to the `MC` half of [FeigenbaumSchapiraShenker2007], Exercise 14.4
(Cambridge University Press 2007, printed p. 384, PDF p. 405), which asks for a counterexample
showing that `MC` is not group-strategyproof; [FeigenbaumPapadimitriouShenker2001], §§2.1–2.2,
pp. 24–26, supplies the rooted-tree multicast model and `MC`/`SH` definitions. The particular
witness constructed in the proof takes a two-receiver coalition `S = {i₀, i₁}` with equal true
valuations `C / 3` (`0` outside `S`) jointly bidding `2 * C`: both members of `S` obtain truthful
utility `0` (since `2 * (C / 3) < C`) and strictly positive utility `C / 3 > 0` at VCG payment `0`
under the joint misreport (these `C / 3` and `2 * C` values come from this Lean construction). -/
theorem exists_beneficial_deviation_mcMechanism_singleLink {A : Type*} [Fintype A] [DecidableEq A]
    (hcard : 2 ≤ Fintype.card A) {C : ℝ} (hC : 0 < C) :
    ∃ (u z : A → ℝ) (S : Finset A),
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ z i) ∧
      (∀ i ∈ S, (singleLinkMulticast A C hC.le).mcMechanism.utility u u i ≤
        (singleLinkMulticast A C hC.le).mcMechanism.utility u (S.piecewise z u) i) ∧
      ∃ i ∈ S, (singleLinkMulticast A C hC.le).mcMechanism.utility u u i <
        (singleLinkMulticast A C hC.le).mcMechanism.utility u (S.piecewise z u) i := by
  obtain ⟨i₀, i₁, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card A)
  let I := singleLinkMulticast A C hC.le
  let pair : Finset A := {i₀, i₁}
  have hp0 : i₀ ∈ pair := Finset.mem_insert_self i₀ _
  have hp1 : i₁ ∈ pair := Finset.mem_insert_of_mem (Finset.mem_singleton_self i₁)
  let u : A → ℝ := fun k => if k ∈ pair then C / 3 else 0
  let b' := pair.piecewise (fun _ => 2 * C) u
  have hb' (k : A) : b' k = if k ∈ pair then 2 * C else 0 := by
    by_cases hk : k ∈ pair <;> simp only [b', u, Finset.piecewise, hk, ↓reduceIte]
  have hb'_nn (k : A) : 0 ≤ b' k := (hb' k).symm ▸ by split_ifs <;> linarith
  have hserv_u : I.mcReceivers u = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hRne => by
    have hle := sum_le_of_eq_zero_outside (S := I.mcReceivers u) (T := pair) (f := u)
      (fun _ _ hk => ite_eq_right hk)
      (fun _ hk => (show u _ = C / 3 from ite_eq_left hk).symm ▸ by linarith)
    simp only [pair, Finset.sum_pair hne, u, Finset.mem_insert_self, Finset.mem_insert_of_mem,
      Finset.mem_singleton_self, ↓reduceIte] at hle
    have hge := I.maxNetWelfare_nonneg u
    rw [← I.netWelfare_mcReceivers u, singleLinkMulticast_netWelfare, ite_eq_left hRne] at hge
    linarith
  have hnw_pair : I.netWelfare b' pair = 3 * C := by
    rw [singleLinkMulticast_netWelfare_pair hC.le b' hne, hb', hb', ite_eq_left hp0,
      ite_eq_left hp1]
    ring
  have hpair_max : I.IsWelfareMaximizingSet b' pair := fun _ => hnw_pair.symm ▸
    singleLinkMulticast_netWelfare_le hC.le (T := pair)
      (fun k _ hk => (hb' k).trans (ite_eq_right hk)) (fun k _ => hb'_nn k) (by linarith) (by
        rw [Finset.sum_pair hne, hb', hb', ite_eq_left hp0, ite_eq_left hp1]
        linarith)
  have hpair_sub : pair ⊆ I.mcReceivers b' :=
    (I.isGreatest_isWelfareMaximizingSet_mcReceivers b').2 hpair_max
  have hpay_zero : ∀ k ∈ pair, I.mcMechanism.payment b' k = 0 := fun k hk => by
    obtain ⟨j, (hjp : j ∈ pair), hjk, (hpair_eq : pair = {k, j})⟩ := exists_other_in_pair hne hk
    have hbj : b' j = 2 * C := (hb' j).trans (ite_eq_left hjp)
    have hge : C ≤ I.maxNetWelfareWithout b' k := le_trans (by
        rw [singleLinkMulticast_netWelfare, Finset.sum_singleton, hbj,
          ite_eq_left (Finset.singleton_nonempty j)]
        linarith) (I.netWelfare_le_maxNetWelfareWithout (by simp [hjk.symm]))
    have hle : I.maxNetWelfareWithout b' k ≤ C := Finset.sup'_le _ _ fun R hR =>
      (singleLinkMulticast_netWelfare_le_of_notMem hC.le (m := k) (j := j)
        (fun x hxk hxj => (hb' x).trans (ite_eq_right (by simp [hpair_eq, hxk, hxj])))
        (hb'_nn j) (Finset.mem_filter.mp hR).2).trans
        (hbj.symm ▸ max_le hC.le (by linarith))
    rw [I.mcMechanism_payment_of_mem (hpair_sub hk), I.netWelfare_mcReceivers,
      ← I.isWelfareMaximizingSet_iff_eq_maxNetWelfare.mp hpair_max, hnw_pair, hb', ite_eq_left hk]
    linarith [le_antisymm hle hge]
  have hutil (k : A) (hk : k ∈ pair) :
      I.mcMechanism.utility u u k = 0 ∧ I.mcMechanism.utility u b' k = C / 3 := by
    have hk_not : k ∉ I.mcReceivers u := hserv_u ▸ Finset.notMem_empty k
    exact ⟨by simp [CostSharingMechanism.utility_eq, hk_not, I.mcMechanism_payment_of_notMem],
      by simp [CostSharingMechanism.utility_eq, hpair_sub hk, hpay_zero k hk, u, hk]⟩
  have hu_nn (k : A) : 0 ≤ u k := by
    dsimp only [u]
    split_ifs <;> linarith
  exact ⟨u, fun _ => 2 * C, pair, hu_nn, fun _ => by linarith,
    fun k hk => by linarith [(hutil k hk).1, (hutil k hk).2],
    i₀, hp0, by linarith [(hutil i₀ hp0).1, (hutil i₀ hp0).2]⟩

/-- **`mcMechanism` is NOT group-strategyproof** ([FeigenbaumSchapiraShenker2007], Exercise 14.4,
printed p. 384, PDF p. 405; [FeigenbaumPapadimitriouShenker2001], §§2.1–2.2, pp. 24–26): all-real
negation corollary of the constructed nonnegative-domain coalition deviation
`exists_beneficial_deviation_mcMechanism_singleLink`, derived via
`CostSharingMechanism.isGroupStrategyproof_iff_not_beneficial`. -/
theorem not_mcMechanism_isGroupStrategyproof_singleLink {A : Type*} [Fintype A] [DecidableEq A]
    (hcard : 2 ≤ Fintype.card A) {C : ℝ} (hC : 0 < C) :
    ¬ (singleLinkMulticast A C hC.le).mcMechanism.IsGroupStrategyproof := by
  rw [CostSharingMechanism.isGroupStrategyproof_iff_not_beneficial]
  obtain ⟨u, z, S, _, _, hle, i, hi, hlt⟩ :=
    exists_beneficial_deviation_mcMechanism_singleLink hcard hC
  exact fun h => h u z S ⟨hle, i, hi, hlt⟩

/-- **Impossibility of DSIC + exact budget balance + welfare maximization** ([MoulinShenker2001];
Green–Laffont): on `singleLinkMulticast` with `|A| ≥ 2` receivers and link cost `C > 0`, no
mechanism `M` satisfies `IsDSIC`, `VoluntaryParticipation`, `NoPositiveTransfers`,
`1`-budget balance, and net-welfare maximization on nonnegative bid profiles. -/
theorem not_exists_dsic_budgetBalanced_welfareMaximizing_singleLink
    {A : Type*} [Fintype A] [DecidableEq A] (hcard : 2 ≤ Fintype.card A) {C : ℝ} (hC : 0 < C) :
    ¬ ∃ M : CostSharingMechanism A,
      M.toSingleParameterMechanism.IsDSIC ∧
      M.VoluntaryParticipation ∧
      M.NoPositiveTransfers ∧
      M.IsBudgetBalanced (singleLinkMulticast A C hC.le).toCostSharingGame 1 ∧
      ∀ b : A → ℝ, (∀ k, 0 ≤ b k) →
        (singleLinkMulticast A C hC.le).IsWelfareMaximizingSet b (M.serviced b) := by
  rintro ⟨M, hdsic, hvp, hnpt, hbb, heff⟩
  obtain ⟨i₀, i₁, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card A)
  let I := singleLinkMulticast A C hC.le
  let pair : Finset A := {i₀, i₁}
  have hp0 : i₀ ∈ pair := Finset.mem_insert_self i₀ _
  have hp1 : i₁ ∈ pair := Finset.mem_insert_of_mem (Finset.mem_singleton_self i₁)
  let bHigh : A → ℝ := fun k => if k ∈ pair then 3 * C / 4 else 0
  have hbHigh_nn (k : A) : 0 ≤ bHigh k := by
    by_cases hk : k ∈ pair <;> simp only [bHigh, hk, ↓reduceIte] <;> linarith
  have hserv_ne : (M.serviced bHigh).Nonempty := by_contra fun hemp => by
    have h := heff bHigh hbHigh_nn pair
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, I.netWelfare_empty,
      singleLinkMulticast_netWelfare_pair hC.le bHigh hne] at h
    simp only [bHigh, hp0, hp1, ↓reduceIte] at h
    linarith
  have hpay_le_third : ∀ m ∈ pair, M.payment bHigh m ≤ C / 3 := fun m hm => by
    obtain ⟨j, (hjp : j ∈ pair), hjm, (hpair_eq : pair = {m, j})⟩ := exists_other_in_pair hne hm
    let bLow : A → ℝ := Function.update bHigh m (C / 3)
    have hbLow_nn (k : A) : 0 ≤ bLow k := by
      rcases eq_or_ne k m with rfl | hkm
      · simpa only [bLow, Function.update_self] using by linarith
      · simpa only [bLow, Function.update_of_ne hkm] using hbHigh_nn k
    have hbj : bLow j = 3 * C / 4 := by simp [bLow, Function.update_of_ne hjm, bHigh, hjp]
    have hm_in_low : m ∈ M.serviced bLow := by_contra fun hm_not => by
      have hmax := heff bLow hbLow_nn pair
      rw [hpair_eq, singleLinkMulticast_netWelfare_pair hC.le bLow hjm.symm, hbj] at hmax
      simp only [bLow, Function.update_self] at hmax
      have hle : I.netWelfare bLow (M.serviced bLow) ≤ 0 :=
        (singleLinkMulticast_netWelfare_le_of_notMem hC.le (m := m) (j := j)
          (fun k hkm hkj => by simp [bLow, bHigh, hpair_eq, hkm, hkj])
          (hbLow_nn j) hm_not).trans (hbj.symm ▸ max_le le_rfl (by linarith))
      linarith
    have hpay_low : M.payment bLow m ≤ C / 3 :=
      (hvp.2 bLow m hm_in_low).trans_eq (Function.update_self m (C / 3) bHigh)
    by_cases hm_in_high : m ∈ M.serviced bHigh
    · have hdsic_step := hdsic m bLow (3 * C / 4) hbLow_nn (by linarith)
      have hupd : Function.update bLow m (3 * C / 4) = bHigh := by
        simp only [bLow, Function.update_idem, Function.update_eq_self_iff, bHigh, hm, ↓reduceIte]
      simp only [hupd, SingleParameter.Mechanism.utility, M.toSingleParameterMechanism_allocation,
        M.toSingleParameterMechanism_payment, hm_in_low, hm_in_high, ↓reduceIte, mul_one]
        at hdsic_step
      linarith
    · exact (hvp.1 bHigh m hm_in_high).trans_le (by linarith)
  have hbb_ge : C ≤ ∑ k ∈ M.serviced bHigh, M.payment bHigh k := by
    simpa only [singleLinkMulticast_cost, hserv_ne, ↓reduceIte, one_mul,
      hvp.sum_payment_eq_sum_serviced bHigh] using (hbb bHigh).1
  have hsum_le : ∑ k ∈ M.serviced bHigh, M.payment bHigh k ≤
      M.payment bHigh i₀ + M.payment bHigh i₁ :=
    (sum_le_of_eq_zero_outside (T := pair) (fun k _ hk =>
      if hks : k ∈ M.serviced bHigh then
        le_antisymm ((hvp.2 bHigh k hks).trans_eq (ite_eq_right hk)) (hnpt bHigh k)
      else hvp.1 bHigh k hks) fun k _ => hnpt bHigh k).trans_eq (Finset.sum_pair hne)
  linarith [hpay_le_third i₀ hp0, hpay_le_third i₁ hp1]

private theorem sum_le_harmonic_sub_mul {A : Type*} {b : A → ℝ} {C : ℝ} (s : ℕ) (T : Finset A)
    (hpeel : ∀ U : Finset A, U.Nonempty → U ⊆ T → ∃ x ∈ U, b x ≤ C / ((s + U.card : ℕ) : ℝ)) :
    ∑ x ∈ T, b x ≤ ((harmonic (s + T.card) : ℝ) - (harmonic s : ℝ)) * C := by
  classical
  induction hm : T.card generalizing T with
  | zero => simp [Finset.card_eq_zero.mp hm]
  | succ m ih =>
    obtain ⟨x, hxT, hbx⟩ := hpeel T (Finset.card_pos.mp (by omega)) Subset.rfl
    have ih_er := ih (T.erase x) (fun U hU hUT => hpeel U hU (hUT.trans (Finset.erase_subset x T)))
      (by simp [Finset.card_erase_of_mem hxT, hm])
    have hh : (harmonic (s + (m + 1)) : ℝ) = (harmonic (s + m) : ℝ) + ((s + m + 1 : ℕ) : ℝ)⁻¹ := by
      rw [show s + (m + 1) = (s + m) + 1 by omega, harmonic_succ]
      push_cast
      ring
    rw [hm, show s + (m + 1) = s + m + 1 by omega, div_eq_mul_inv, mul_comm] at hbx
    rw [← Finset.sum_erase_add _ _ hxT, hh]
    linarith

/-- **Moulin–Shenker `(H_n - 1) C` welfare-loss upper bound** ([MoulinShenker2001]): on a single
excludable link of cost `C ≥ 0` with `n = Fintype.card A ≥ 1` receivers, `shMechanism` incurs
additive net-welfare loss at most `(H_n - 1) * C` relative to any coalition `R` on every
nonnegative bid profile `b`. -/
theorem netWelfare_sub_shMechanism_le_harmonic_sub_one
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {C : ℝ} (hC : 0 ≤ C) {b : A → ℝ} (hb : ∀ i, 0 ≤ b i) (R : Finset A) :
    let I := singleLinkMulticast A C hC
    I.netWelfare b R - I.netWelfare b (I.shMechanism.serviced b) ≤
      ((harmonic (Fintype.card A) : ℝ) - 1) * C := by
  dsimp only
  set I := singleLinkMulticast A C hC
  rw [I.shMechanism_serviced]
  set S := I.shScheme.moulinServiced b
  have h1_le_hn : (1 : ℝ) ≤ (harmonic (Fintype.card A) : ℝ) := by
    exact_mod_cast one_le_harmonic Fintype.card_ne_zero
  have hgreat := I.shScheme.isGreatest_isWilling_moulinServiced I.shScheme_isCrossMonotone b
  rcases R.eq_empty_or_nonempty with rfl | hRne
  · have hnw_S_nn : 0 ≤ I.netWelfare b S := by
      rw [MulticastInstance.netWelfare_apply]
      have hbb := (I.shScheme.isBudgetBalanced_one_iff _).mp I.shScheme_isBudgetBalanced S
      linarith [Finset.sum_le_sum fun i hi => hgreat.1 i hi]
    rw [I.netWelfare_empty]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (harmonic (Fintype.card A) : ℝ) - 1) hC]
  · have hpeel : ∀ U : Finset A, U.Nonempty → U ⊆ R \ S →
        ∃ x ∈ U, b x ≤ C / ((S.card + U.card : ℕ) : ℝ) := fun U ⟨u, huU⟩ hU_sub => by
      have hdisj : Disjoint S U :=
        Finset.disjoint_left.mpr fun x hxS hxU => (Finset.mem_sdiff.mp (hU_sub hxU)).2 hxS
      by_contra hall
      push Not at hall
      have hwSU : I.shScheme.IsWilling b (S ∪ U) := fun x hx =>
        (Finset.mem_union.mp hx).elim
          (fun hxS => (I.shScheme_isCrossMonotone Finset.subset_union_left hxS).trans
            (hgreat.1 x hxS))
          (fun hxU => by
            rw [MulticastInstance.shScheme_share, singleLinkMulticast_shShare]
            simp only [hx, ↓reduceIte, Finset.card_union_of_disjoint hdisj]
            exact (hall x hxU).le)
      exact (Finset.mem_sdiff.mp (hU_sub huU)).2 (hgreat.2 hwSU (Finset.mem_union_right S huU))
    have hsum_diff := sum_le_harmonic_sub_mul (b := b) (C := C) S.card (R \ S) hpeel
    have hmono_SR : (harmonic (S.card + (R \ S).card) : ℝ) ≤ (harmonic (Fintype.card A) : ℝ) := by
      exact_mod_cast harmonic_mono <| by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff]
        exact Finset.card_le_univ _
    rcases S.eq_empty_or_nonempty with hSemp | hSne
    · simp only [hSemp, Finset.sdiff_empty, Finset.card_empty, zero_add, harmonic_zero,
        Rat.cast_zero, sub_zero] at hsum_diff hmono_SR
      rw [hSemp, I.netWelfare_empty, sub_zero, singleLinkMulticast_netWelfare, ite_eq_left hRne]
      linarith [mul_le_mul_of_nonneg_right hmono_SR hC]
    · have h1_le_hS : (1 : ℝ) ≤ (harmonic S.card : ℝ) := by
        exact_mod_cast one_le_harmonic hSne.card_pos.ne'
      have hdiff_nw : I.netWelfare b R - I.netWelfare b S ≤ ∑ x ∈ R \ S, b x := by
        rw [singleLinkMulticast_netWelfare, singleLinkMulticast_netWelfare,
          ite_eq_left hRne, ite_eq_left hSne]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := b)
          (Finset.subset_union_left (s₁ := R) (s₂ := S)) fun x _ _ => hb x
        rw [← Finset.sdiff_union_self_eq_union, Finset.sum_union Finset.sdiff_disjoint] at hle
        linarith
      linarith [mul_le_mul_of_nonneg_right (by linarith :
        (harmonic (S.card + (R \ S).card) : ℝ) - (harmonic S.card : ℝ) ≤
          (harmonic (Fintype.card A) : ℝ) - 1) hC]

/-- Greedy top-down peeling order for a `1`-budget-balanced scheme on a single link of cost `C`. -/
private theorem exists_peeling_order {A : Type*} [DecidableEq A] {C : ℝ} {ξ : CostSharingScheme A}
    (hbb : ∀ S : Finset A, ∑ x ∈ S, ξ.share S x = if S.Nonempty then C else 0) :
    ∀ m (S : Finset A), S.card = m →
      ∃ seq : Fin m → A, Function.Injective seq ∧ Finset.univ.image seq = S ∧
        ∀ t : Fin m, C / ((m - t.val : ℕ) : ℝ) ≤
          ξ.share ((Finset.univ.filter fun s : Fin m => t ≤ s).image seq) (seq t) := by
  intro m
  induction m with
  | zero =>
    exact fun S hc => ⟨Fin.elim0, fun x => Fin.elim0 x, by simp [Finset.card_eq_zero.mp hc],
      fun x => Fin.elim0 x⟩
  | succ m ih =>
    intro S hc
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haS, ha_ge⟩ : ∃ a ∈ S, C / (S.card : ℝ) ≤ ξ.share S a :=
      Finset.exists_le_of_sum_le hSne <| le_of_eq <| by
        rw [hbb S, ite_eq_left hSne, Finset.sum_const, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_pos.mpr hSne.card_pos).ne']
    obtain ⟨seq₀, hinj₀, himg₀, hshare₀⟩ :=
      ih (S.erase a) (by simp [Finset.card_erase_of_mem haS, hc])
    let seq : Fin (m + 1) → A := Fin.cons a seq₀
    have hnot : ∀ j : Fin m, seq₀ j ≠ a := fun j h =>
      have hmem : seq₀ j ∈ S.erase a := himg₀ ▸ Finset.mem_image_of_mem seq₀ (Finset.mem_univ j)
      Finset.notMem_erase a S (h ▸ hmem)
    have himg : Finset.univ.image seq = S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, seq,
        Fin.cons_zero, Fin.cons_succ]
      rw [show (∃ i : Fin m, seq₀ i = x) ↔ x ∈ S.erase a from by simp [← himg₀]]
      simp only [Finset.mem_erase]
      grind
    refine ⟨seq, ?_, himg, Fin.cases ?_ fun t' => ?_⟩
    · simp only [Function.Injective, Fin.forall_fin_succ, seq, Fin.cons_zero, Fin.cons_succ]
      exact ⟨⟨id, fun j h => absurd h.symm (hnot j)⟩,
        fun i => ⟨fun h => absurd h (hnot i), fun j h => congrArg Fin.succ (hinj₀ h)⟩⟩
    · rw [Finset.filter_true_of_mem fun s _ => Fin.zero_le s, himg]
      simpa [seq, hc] using ha_ge
    · have hsuf : (Finset.univ.filter fun s : Fin (m + 1) => t'.succ ≤ s).image seq =
          (Finset.univ.filter fun s : Fin m => t' ≤ s).image seq₀ := by
        ext x
        simp [seq, Fin.exists_fin_succ, Fin.succ_le_succ_iff, (Fin.succ_pos t').not_ge]
      rw [hsuf]
      simpa [seq, show m + 1 - (t'.val + 1) = m - t'.val by omega] using hshare₀ t'

/-- **Moulin–Shenker minimax welfare-loss lower bound** ([MoulinShenker2001]): for **every**
`1`-budget-balanced cross-monotonic cost-sharing scheme `ξ` on `singleLinkMulticast` (`C > 0`,
`n = Fintype.card A ≥ 1`) and every `ε > 0`, there exists a nonnegative bid profile `b` on which
`ξ.moulinMechanism` suffers additive welfare loss strictly greater than `(H_n - 1) * C - ε`
(in fact returning `serviced b = ∅` while `netWelfare b univ > (H_n - 1) * C - ε`). -/
theorem exists_welfareLoss_gt_harmonic_sub_one
    {A : Type*} [Fintype A] [Nonempty A]
    {C : ℝ} (hC : 0 < C) {ξ : CostSharingScheme A}
    (hbb : ξ.IsBudgetBalanced (singleLinkMulticast A C hC.le).toCostSharingGame 1)
    (hcm : ξ.IsCrossMonotone) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : A → ℝ, (∀ i, 0 ≤ b i) ∧
      ((harmonic (Fintype.card A) : ℝ) - 1) * C - ε <
        (singleLinkMulticast A C hC.le).netWelfare b Finset.univ -
          (singleLinkMulticast A C hC.le).netWelfare b (ξ.moulinMechanism.serviced b) := by
  classical
  set n := Fintype.card A
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨seq, hinj, _, hshare⟩ := exists_peeling_order (C := C)
    (fun S => by simpa [singleLinkMulticast_cost] using (ξ.isBudgetBalanced_one_iff _).mp hbb S)
    n Finset.univ Finset.card_univ
  let eqv : Fin n ≃ A := Equiv.ofBijective seq
    ((Fintype.bijective_iff_injective_and_card seq).mpr ⟨hinj, Fintype.card_fin n⟩)
  let δ : ℝ := min (C / (2 * (n : ℝ))) (ε / (2 * (n : ℝ)))
  have hδ_pos : 0 < δ := lt_min (div_pos hC (by positivity)) (div_pos hε (by positivity))
  have hnδ_lt_ε : (n : ℝ) * δ < ε := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right _ _ : δ ≤ ε / (2 * (n : ℝ))) hn_rpos.le
    have : (n : ℝ) * (ε / (2 * (n : ℝ))) = ε / 2 := by field_simp
    linarith
  let b : A → ℝ := fun x => C / ((n - (eqv.symm x).val : ℕ) : ℝ) - δ
  have hb_nn : ∀ x : A, 0 ≤ b x := fun x => by
    have hk_le : ((n - (eqv.symm x).val : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n _)
    have hk_pos : (0 : ℝ) < ((n - (eqv.symm x).val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have := div_le_div_of_nonneg_left hC.le hk_pos (by linarith : _ ≤ 2 * (n : ℝ))
    linarith [min_le_left (C / (2 * (n : ℝ))) (ε / (2 * (n : ℝ)))]
  have hserv_emp : ξ.moulinServiced b = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp fun hSne => by
      set S := ξ.moulinServiced b
      let t₀ := (S.image eqv.symm).min' (hSne.image _)
      have ha_in_S : seq t₀ ∈ S := by
        obtain ⟨x, hxS, hxt⟩ :=
          Finset.mem_image.mp (Finset.min'_mem (S.image eqv.symm) (hSne.image _))
        have hx : seq t₀ = x := (eqv.symm_apply_eq.mp hxt).symm
        exact hx.symm ▸ hxS
      have hS_sub : S ⊆ (Finset.univ.filter fun s : Fin n => t₀ ≤ s).image seq := fun x hxS =>
        Finset.mem_image.mpr ⟨eqv.symm x, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.min'_le _ _ (Finset.mem_image_of_mem _ hxS)⟩,
          eqv.apply_symm_apply x⟩
      have hb_t₀ : b (seq t₀) = C / ((n - t₀.val : ℕ) : ℝ) - δ := by simp [b, eqv]
      linarith [hcm hS_sub ha_in_S, hshare t₀,
        (ξ.isGreatest_isWilling_moulinServiced hcm b).1 (seq t₀) ha_in_S]
  have hsum_b : ∑ x : A, b x = (harmonic n : ℝ) * C - (n : ℝ) * δ := by
    rw [← Equiv.sum_comp eqv]
    simp only [b, Equiv.symm_apply_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun r => C / ((n - r : ℕ) : ℝ)), ← Finset.sum_range_reflect]
    conv_rhs => rw [cast_harmonic, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m < n := Finset.mem_range.mp hm
    rw [show n - (n - 1 - m) = m + 1 by omega, div_eq_mul_inv, mul_comm]
    push_cast
    rfl
  refine ⟨b, hb_nn, ?_⟩
  rw [ξ.moulinMechanism_serviced, hserv_emp, (singleLinkMulticast A C hC.le).netWelfare_empty,
    sub_zero, singleLinkMulticast_netWelfare, hsum_b, ite_eq_left Finset.univ_nonempty]
  linarith

end Cslib.GameTheory
