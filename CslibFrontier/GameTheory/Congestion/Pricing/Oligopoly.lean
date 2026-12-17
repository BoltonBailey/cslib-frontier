/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Pricing.ElasticOligopoly
public import CslibFrontier.GameTheory.Congestion.Pricing.ElasticTightness
public import CslibFrontier.GameTheory.Congestion.Pricing.PricedWardrop
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.GameTheory.Congestion.Pricing.SurplusEnvelope
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Oligopoly pricing and tight efficiency bounds in parallel networks

When competing profit-maximizing service providers `s : Provider` own disjoint portfolios of
parallel links (`owner : Link → Provider`), each provider sets per-unit bandwidth prices on its
links anticipating end-user Wardrop routing ([Ozdaglar and Srikant, Section 22.2.4, Eq. (22.26),
p. 583][OzdaglarSrikant2007]; [Acemoglu and Ozdaglar, Definition 4.1,
p. 8][AcemogluOzdaglar2007MOR]).

Unlike a monopolist—who internalizes congestion across the entire network and extracts `100%` of
the optimal social surplus—oligopolistic providers add a strategic congestion markup on top of their
Pigovian marginal-congestion cost (`price_eq_min_markup`, `price_eq_two_link_markup`,
[OzdaglarSrikant2007], Eq. (22.27), p. 583). Nevertheless, the worst-case efficiency loss is
strictly bounded independent of the number of links and portfolio structure:

1. **Inelastic reservation-utility parallel networks** ([Ozdaglar and Srikant, Theorem 22.3,
   p. 584][OzdaglarSrikant2007]; [Acemoglu and Ozdaglar, Theorem 5.2,
   p. 20][AcemogluOzdaglar2007MOR]): every pure-strategy Oligopoly Equilibrium achieves at least
   `5 / 6` of the optimal social surplus (`oligopoly_surplus_five_sixths`), and **Example 22.2**
   achieves `5 / 6` exactly for every `I = n + 2 ≥ 2` (`oligopolyTightness_surplus_eq_five_sixths`).
2. **Elastic traffic with concave marginal utility** (re-exported from `Pricing.ElasticOligopoly`
   and `Pricing.ElasticTightness`, [OzdaglarSrikant2007], Theorem 22.4, p. 585; [Ozdaglar2008]):
   every pure-strategy Oligopoly Equilibrium on parallel links achieves at least `2 / 3` of the
   optimal elastic social surplus (`elastic_oligopoly_surplus_two_thirds`), and this `2 / 3` bound
   is asymptotically tight even on a single link (`elasticTightness_surplus_lt_two_thirds_add`).

## Main definitions

* `Cslib.GameTheory.providerProfit`, `IsOligopolyEquilibrium`, `ZeroLatencySingleton`:
  multi-provider portfolio profit, pure-strategy Oligopoly Equilibrium ([OzdaglarSrikant2007],
  Eq. (22.26), p. 583), and [AcemogluOzdaglar2007MOR] Assumption 4.1 (automatic under injective
  ownership or positive latencies on `(0, ∞)`).
* `Cslib.GameTheory.oligopolyTightnessLatency`, `oligopolyTightnessPrice`, `oligopolyTightnessFlow`:
  `I`-link exact `5 / 6` tightness witness ([OzdaglarSrikant2007], Example 22.2, p. 584).

## Main results

* `Cslib.GameTheory.IsOligopolyEquilibrium.price_pos_and_flow_pos`,
  `Cslib.GameTheory.IsOligopolyEquilibrium.price_eq_min_markup`,
  `Cslib.GameTheory.IsOligopolyEquilibrium.price_eq_two_link_markup`: interior positivity and
  explicit OE price formulas ([AcemogluOzdaglar2007MOR], Lemma 4.2 and Corollary 4.1, pp. 10–12;
  [OzdaglarSrikant2007], Eq. (22.27), p. 583).
* `Cslib.GameTheory.oligopoly_surplus_five_sixths`,
  `Cslib.GameTheory.oligopoly_surplus_five_sixths_of_injective`,
  `Cslib.GameTheory.oligopoly_efficiency_ge_five_sixths`: tight `5 / 6` social-surplus bound
  ([OzdaglarSrikant2007], Theorem 22.3, p. 584; [AcemogluOzdaglar2007MOR], Theorem 5.2, p. 20).
* `Cslib.GameTheory.oligopolyTightness_isOligopolyEquilibrium`,
  `Cslib.GameTheory.oligopolyTightness_surplus_eq_five_sixths`: checked `I`-link `5 / 6` witness
  ([OzdaglarSrikant2007], Example 22.2, p. 584).

## References

* [AcemogluOzdaglar2007MOR]
* [Ozdaglar2008]
* [OzdaglarSrikant2007]
-/

public section

namespace Cslib.GameTheory

section Definitions

variable {Link Provider : Type*}

/-- Portfolio profit `∑ i with owner i = s, p i * x i` of service provider `s` ([Ozdaglar and
Srikant, Section 22.2.4, p. 582][OzdaglarSrikant2007]). -/
@[expose] def providerProfit [Fintype Link] [DecidableEq Provider] (owner : Link → Provider)
    (s : Provider) (p x : Link → ℝ) : ℝ :=
  ∑ i with owner i = s, p i * x i

/-- A pure-strategy **Oligopoly Equilibrium** `(p, x)` on parallel links partitioned among
service providers via `owner : Link → Provider` ([Ozdaglar and Srikant, Section 22.2.4, Eq. (22.26),
p. 583][OzdaglarSrikant2007]; [Acemoglu and Ozdaglar, Definition 4.1,
p. 8][AcemogluOzdaglar2007MOR]): prices are nonnegative, `x` is a priced Wardrop equilibrium at
`p`, and no provider `s` can increase its portfolio profit by changing prices on its own links. -/
@[expose] def IsOligopolyEquilibrium [Fintype Link] [DecidableEq Provider] (d R : ℝ)
    (latency : Link → ℝ → ℝ) (owner : Link → Provider) (p x : Link → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧
    IsPricedWardrop d R latency p x ∧
    ∀ s p' x', (∀ i, 0 ≤ p' i) → (∀ j, owner j ≠ s → p' j = p j) →
      IsPricedWardrop d R latency p' x' →
      providerProfit owner s p' x' ≤ providerProfit owner s p x

/-- Multi-link zero-latency portfolio condition ([Acemoglu and Ozdaglar, Assumption 4.1, p. 10, and
Section 5.1, Footnote 11, p. 13][AcemogluOzdaglar2007MOR]): any link carrying positive flow with
zero latency is the unique link owned by its provider. Automatically satisfied when each provider
owns a single link (`zeroLatencySingleton_of_injective`) or when latencies are positive at positive
flow (`zeroLatencySingleton_of_latency_pos`). -/
@[expose] def ZeroLatencySingleton (latency : Link → ℝ → ℝ) (owner : Link → Provider)
    (x : Link → ℝ) : Prop :=
  ∀ i, 0 < x i → latency i (x i) = 0 → ∀ j, owner j = owner i → j = i

theorem zeroLatencySingleton_of_injective {latency : Link → ℝ → ℝ} {owner : Link → Provider}
    (hinj : Function.Injective owner) (x : Link → ℝ) :
    ZeroLatencySingleton latency owner x :=
  fun _ _ _ _ hj => hinj hj

theorem zeroLatencySingleton_of_latency_pos {latency : Link → ℝ → ℝ}
    (hpos : ∀ i u, 0 < u → 0 < latency i u) (owner : Link → Provider) (x : Link → ℝ) :
    ZeroLatencySingleton latency owner x :=
  fun i hxi hz => False.elim ((hpos i (x i) hxi).ne' hz)

end Definitions

section PriceCharacterization

variable {Link Provider : Type*} [Fintype Link] [DecidableEq Provider]

/-- An oligopoly equilibrium routes nonnegative flow on each link. -/
theorem IsOligopolyEquilibrium.flow_nonneg {d R : ℝ} {latency : Link → ℝ → ℝ}
    {owner : Link → Provider} {p x : Link → ℝ}
    (h : IsOligopolyEquilibrium d R latency owner p x) : ∀ i, 0 ≤ x i :=
  h.2.1.flow_nonneg

/-- At any pure-strategy Oligopoly Equilibrium, every link's price is at least its Pigovian
marginal-congestion cost `x i * latencyDeriv i (x i)`. -/
theorem IsOligopolyEquilibrium.mul_latencyDeriv_le_price {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x) (i : Link) :
    x i * latencyDeriv i (x i) ≤ p i :=
  markup_ge_mul_deriv_of_wardrop_bestResponse (fun k => owner k = owner i) rfl hoe.1 hoe.2.1
    (h.monotoneOn i) (h.hasDerivAt i (x i) (hoe.flow_nonneg i))
    (fun q _ => h.monotoneOn q) (fun q _ => h.continuousOn q)
    (fun p' x' hp'0 hp'comp _ hw' => hoe.2.2 (owner i) p' x' hp'0 hp'comp hw')

private theorem IsOligopolyEquilibrium.providerProfit_pos_of_bound {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hd_pos : 0 < d) {K : ℝ} (hK_pos : 0 < K) (hK_le_R : K ≤ R) {s : Provider}
    (hge_K : ∀ q, owner q ≠ s → K ≤ latency q (x q) + p q) (hs : ∃ k, owner k = s) :
    0 < providerProfit owner s p x := by
  obtain ⟨k₀, hk₀⟩ := hs
  refine lt_of_le_of_ne
    (Finset.sum_nonneg fun k _ => mul_nonneg (hoe.1 k) (hoe.flow_nonneg k)) fun hzero => ?_
  let p' : Link → ℝ := fun k => if owner k = s then K / 2 else p k
  have hp'0 : ∀ k, 0 ≤ p' k := fun k => by
    simp only [p']
    split_ifs
    · linarith
    · exact hoe.1 k
  obtain ⟨x', hw'⟩ :=
    exists_isPricedWardrop (R := R) (fun k => h.continuousOn k) hd_pos.le p'
  obtain ⟨m, hms, hxm⟩ : ∃ m, owner m = s ∧ 0 < x' m := by
    by_contra! hnone
    have hm0 : ∀ m, owner m = s → x' m = 0 := fun m hm => le_antisymm (hnone m hm) (hw'.1.1 m)
    have hcost_k₀ : latency k₀ (x' k₀) + p' k₀ = K / 2 := by
      simp [hm0 k₀ hk₀, h.zero_at_zero k₀, p', hk₀]
    have hsum_d : ∑ k, x' k = d := hw'.2.2.2 ⟨k₀, by linarith⟩
    obtain ⟨q₁, hxq₁⟩ : ∃ q, 0 < x' q := by
      by_contra! hall
      have h0 : ∀ q, x' q = 0 := fun q => le_antisymm (hall q) (hw'.1.1 q)
      simp only [h0, Finset.sum_const_zero] at hsum_d
      linarith
    have hlt_x : ∀ q, 0 < x' q → x' q < x q := fun q hxq => by
      have hqs : owner q ≠ s := fun hqs => by linarith [hm0 q hqs]
      have hward := hw'.2.1 q k₀ hxq
      simp only [hcost_k₀, p', hqs, ↓reduceIte] at hward
      by_contra! hge_x
      linarith [hge_K q hqs, h.latency_le q (hoe.flow_nonneg q) hge_x]
    have hsum_lt : ∑ k, x' k < ∑ k, x k :=
      Finset.sum_lt_sum (fun k _ => (hw'.1.1 k).eq_or_lt.elim
        (fun h0 => h0 ▸ hoe.flow_nonneg k) fun hpos => (hlt_x k hpos).le)
        ⟨q₁, Finset.mem_univ q₁, hlt_x q₁ hxq₁⟩
    linarith [hoe.2.1.sum_le_demand]
  have hprof_new : 0 < providerProfit owner s p' x' := by
    have hm_pos : 0 < p' m * x' m := by
      simp only [p', hms, ↓reduceIte]
      exact mul_pos (half_pos hK_pos) hxm
    exact hm_pos.trans_le (Finset.single_le_sum (fun k _ => mul_nonneg (hp'0 k) (hw'.1.1 k))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hms⟩))
  linarith [hoe.2.2 s p' x' hp'0 (fun q hq => by simp [p', hq]) hw']

/-- **Zero-revenue OE optimality** ([Acemoglu and Ozdaglar, Lemma 5.1,
p. 13][AcemogluOzdaglar2007MOR]): if `p i * x i = 0` on every link at an Oligopoly Equilibrium, then
`x` is a social optimum. -/
theorem IsOligopolyEquilibrium.isSocialOptimum_of_forall_mul_eq_zero {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x) (hzero : ∀ i, p i * x i = 0) :
    IsSocialOptimum d R latency x := by
  refine ⟨hoe.2.1.feasible, fun y hy => ?_⟩
  by_cases hne : Nonempty Link
  · rcases le_or_gt d 0 with hd0 | hd_pos
    · have h0 : ∀ {z : Link → ℝ}, IsFeasiblePricedFlow d z → ∀ i, z i = 0 := fun hz i =>
        le_antisymm ((Finset.single_le_sum (fun k _ => hz.1 k) (Finset.mem_univ i)).trans
          (hz.2.trans hd0)) (hz.1 i)
      simp [socialSurplus, h0 hy, h0 hoe.2.1.feasible]
    rcases le_or_gt R 0 with hR0 | hR_pos
    · exact (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg
        (by linarith [h.latency_nonneg i (hy.1 i)]) (hy.1 i)).trans
        (hoe.2.1.socialSurplus_nonneg hoe.1)
    have hlat_zero : ∀ j, latency j (x j) = 0 := fun j =>
      (h.latency_nonneg j (hoe.flow_nonneg j)).eq_or_lt.elim Eq.symm fun hpos => by
        obtain ⟨hxj, hdj⟩ := h.deriv_pos_of_latency_pos j (hoe.flow_nonneg j) hpos
        linarith [mul_pos ((mul_pos hxj hdj).trans_le (hoe.mul_latencyDeriv_le_price h j)) hxj,
          hzero j]
    obtain ⟨j₀, hxj₀⟩ : ∃ j₀, 0 < x j₀ := by
      by_contra! hall
      have hx_all0 : ∀ k, x k = 0 := fun k => le_antisymm (hall k) (hoe.flow_nonneg k)
      obtain ⟨i₀⟩ := hne
      have hpos_prof := hoe.providerProfit_pos_of_bound h hd_pos hR_pos le_rfl
        (fun q _ => hoe.2.1.le_effectiveCost_of_sum_lt (by simp [hx_all0, hd_pos]) q) ⟨i₀, rfl⟩
      have hprof_old : providerProfit owner (owner i₀) p x = 0 :=
        Finset.sum_eq_zero fun k _ => hzero k
      linarith
    have hpj₀ : p j₀ = 0 := (mul_eq_zero.mp (hzero j₀)).resolve_right hxj₀.ne'
    have hsum_d : ∑ k, x k = d :=
      hoe.2.1.saturated ⟨j₀, by
        rw [hlat_zero j₀, hpj₀, add_zero]
        exact hR_pos⟩
    have hx_surp : socialSurplus R latency x = R * d := by
      simp only [socialSurplus, hlat_zero, sub_zero, ← Finset.mul_sum, hsum_d]
    rw [hx_surp]
    have hle1 : socialSurplus R latency y ≤ R * ∑ i, y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [h.latency_nonneg i (hy.1 i), hy.1 i]
    exact hle1.trans (mul_le_mul_of_nonneg_left hy.2 hR_pos.le)
  · rw [not_nonempty_iff] at hne
    simp [socialSurplus]

/-- **Positive provider profits** ([Acemoglu and Ozdaglar, Lemma 4.2(a),
p. 10][AcemogluOzdaglar2007MOR]): if some link has `0 < p i₀ * x i₀` at an Oligopoly Equilibrium,
every provider owning at least one link earns strictly positive profit. -/
theorem IsOligopolyEquilibrium.providerProfit_pos {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) {s : Provider} (hs : ∃ k, owner k = s) :
    0 < providerProfit owner s p x := by
  obtain ⟨i₀, hi₀⟩ := hpos
  have hpi₀ : 0 < p i₀ := pos_of_mul_pos_left hi₀ (hoe.flow_nonneg i₀)
  have hxi₀ : 0 < x i₀ := pos_of_mul_pos_right hi₀ (hoe.1 i₀)
  have hd_pos : 0 < d :=
    (hxi₀.trans_le (Finset.single_le_sum (fun k _ => hoe.flow_nonneg k)
      (Finset.mem_univ i₀))).trans_le
      hoe.2.1.sum_le_demand
  exact hoe.providerProfit_pos_of_bound h hd_pos
    (by linarith [h.latency_nonneg i₀ hxi₀.le]) (hoe.2.1.used_le_reservation i₀ hxi₀)
    (fun q _ => hoe.2.1.used_le i₀ q hxi₀) hs

/-- Shifting `t ∈ (0, x b)` units of flow from link `b` to another link `a` of the same provider
while holding effective cost at `K = latency b (x b) + p b` cannot increase the two links'
combined revenue. -/
private theorem IsOligopolyEquilibrium.swap_owned_revenue_le {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x) {a b : Link} {t : ℝ}
    (hab : owner a = owner b) (hne : a ≠ b) (hxb : 0 < x b) (ht0 : 0 < t) (htxb : t < x b)
    (hlat_a : latency a (x a + t) ≤ latency b (x b) + p b) :
    (latency b (x b) + p b - latency a (x a + t)) * (x a + t) +
      (latency b (x b) + p b - latency b (x b - t)) * (x b - t) ≤
        p a * x a + p b * x b := by
  classical
  let K : ℝ := latency b (x b) + p b
  have hlat_b : latency b (x b - t) ≤ latency b (x b) := h.latency_le b (by linarith) (by linarith)
  let x' : Link → ℝ := Function.update (Function.update x b (x b - t)) a (x a + t)
  let p' : Link → ℝ :=
    Function.update (Function.update p b (K - latency b (x b - t))) a (K - latency a (x a + t))
  have hp'0 : ∀ k, 0 ≤ p' k := fun k => by
    simp only [p', Function.update_apply]
    split_ifs <;> linarith [hoe.1 k, hoe.1 b]
  have hp'comp : ∀ q, owner q ≠ owner a → p' q = p q := fun q hq => by
    simp [p', show q ≠ a from fun e => hq (e ▸ rfl), show q ≠ b from fun e => hq (e ▸ hab.symm)]
  have hx'sum : ∑ k, x' k = ∑ k, x k := Fintype.sum_update_sub_add_eq x hne.symm t
  have hcost : ∀ k, K ≤ latency k (x' k) + p' k ∧
      (0 < x' k → latency k (x' k) + p' k = K) := fun k => by
    rcases eq_or_ne k a with rfl | hka
    · simp [x', p']
    rcases eq_or_ne k b with rfl | hkb
    · simp [x', p', hka]
    simp only [x', p', Function.update_of_ne hka, Function.update_of_ne hkb]
    exact ⟨hoe.2.1.used_le b k hxb, fun hxk => hoe.2.1.effectiveCost_eq_of_pos hxk hxb⟩
  have hw' : IsPricedWardrop d R latency p' x' :=
    ⟨⟨nonneg_update_sub_add hoe.flow_nonneg ht0.le htxb.le,
      hx'sum.trans_le hoe.2.1.sum_le_demand⟩,
      fun u v hu => ((hcost u).2 hu).trans_le (hcost v).1,
      fun u hu => ((hcost u).2 hu).trans_le (hoe.2.1.used_le_reservation b hxb),
      fun ⟨u, hu⟩ => hx'sum.trans (hoe.2.1.saturated ⟨b, by linarith [(hcost u).1]⟩)⟩
  have hbest := hoe.2.2 (owner a) p' x' hp'0 hp'comp hw'
  have ha_mem : a ∈ Finset.univ.filter (fun k => owner k = owner a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hb_mem : b ∈ Finset.univ.filter (fun k => owner k = owner a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
  have hdiff : providerProfit owner (owner a) p' x' - providerProfit owner (owner a) p x =
      (K - latency a (x a + t)) * (x a + t) - p a * x a +
        ((K - latency b (x b - t)) * (x b - t) - p b * x b) := by
    rw [providerProfit, providerProfit, ← Finset.sum_sub_distrib, Finset.sum_eq_add_of_mem a b
      ha_mem hb_mem hne fun k _ hk => by simp [x', p', hk.1, hk.2]]
    simp [x', p', hne.symm]
  linarith

/-- **Interior positivity on every link** ([Acemoglu and Ozdaglar, Lemma 4.2(b),
p. 10][AcemogluOzdaglar2007MOR]): under `ZeroLatencySingleton`, if some link has `0 < p i₀ * x i₀`
at an Oligopoly Equilibrium, then `0 < p j` and `0 < x j` on **every** link `j`. -/
theorem IsOligopolyEquilibrium.price_pos_and_flow_pos {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) (j : Link) :
    0 < p j ∧ 0 < x j := by
  have hs_pos : 0 < providerProfit owner (owner j) p x := hoe.providerProfit_pos h hpos ⟨j, rfl⟩
  obtain ⟨m, hms, hm_pos⟩ : ∃ m, owner m = owner j ∧ 0 < p m * x m := by
    by_contra! hnone
    have hz : providerProfit owner (owner j) p x = 0 := Finset.sum_eq_zero fun m hm =>
      le_antisymm (hnone m (Finset.mem_filter.mp hm).2) (mul_nonneg (hoe.1 m) (hoe.flow_nonneg m))
    linarith
  have hpm : 0 < p m := pos_of_mul_pos_left hm_pos (hoe.flow_nonneg m)
  have hxm : 0 < x m := pos_of_mul_pos_right hm_pos (hoe.1 m)
  by_cases hjm : j = m
  · subst hjm
    exact ⟨hpm, hxm⟩
  have hprod_pos : 0 < p j * x j := by
    refine lt_of_le_of_ne (mul_nonneg (hoe.1 j) (hoe.flow_nonneg j)) fun hzero_j => ?_
    have hlat_m_pos : 0 < latency m (x m) :=
      (h.latency_nonneg m hxm.le).lt_of_ne fun hz => hjm (hzs m hxm hz.symm j hms.symm)
    have hxj0 : x j = 0 := ((hoe.flow_nonneg j).eq_or_lt.resolve_right fun hxj_pos => by
      have hpj0 : p j = 0 := (mul_eq_zero.mp hzero_j.symm).resolve_right hxj_pos.ne'
      have heff := hoe.2.1.effectiveCost_eq_of_pos hxj_pos hxm
      obtain ⟨_, hdj_pos⟩ := h.deriv_pos_of_latency_pos j hxj_pos.le (by linarith)
      linarith [(mul_pos hxj_pos hdj_pos).trans_le (hoe.mul_latencyDeriv_le_price h j)]).symm
    obtain ⟨ε, hε0, _, hε_xm, hlat_j_lt⟩ :=
      h.exists_step_lt j le_rfl hxm ((h.zero_at_zero j).trans_lt hlat_m_pos) one_pos
    rw [zero_add] at hlat_j_lt
    have hswap := hoe.swap_owned_revenue_le h hms.symm hjm hxm hε0 hε_xm
      (by rw [hxj0, zero_add]; linarith)
    rw [hxj0, zero_add, mul_zero, zero_add] at hswap
    have hlat_m_le := h.latency_le m (by linarith) (by linarith : x m - ε ≤ x m)
    nlinarith [mul_nonneg (sub_nonneg.2 hlat_m_le) (sub_nonneg.2 hε_xm.le),
      mul_pos hε0 (sub_pos.2 hlat_j_lt)]
  exact ⟨pos_of_mul_pos_left hprod_pos (hoe.flow_nonneg j),
    pos_of_mul_pos_right hprod_pos (hoe.1 j)⟩

/-- Changing only link `i`'s price to `K - latency i (x i + δ)` under a uniform effective cost `K`
that leaves all other links of `owner i` untouched gives
`p i * δ ≤ (latency i (x i + δ) - latency i (x i)) * (x i + δ)`. -/
private theorem IsOligopolyEquilibrium.inc_revenue_le_of_uniform_cost {d R : ℝ}
    {latency : Link → ℝ → ℝ} {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x) {i : Link} {K δ : ℝ}
    (hi_eff : latency i (x i) + p i = K) (hKR : K ≤ R) (hlat_le : latency i (x i + δ) ≤ K)
    (x' : Link → ℝ) (hx'feas : IsFeasiblePricedFlow d x')
    (hx'i : x' i = x i + δ) (hx'own : ∀ m, owner m = owner i → m ≠ i → x' m = x m)
    (hcost_other : ∀ k, k ≠ i → latency k (x' k) + p k = K)
    (hd : K < R → ∑ k, x' k = d) :
    p i * δ ≤ (latency i (x i + δ) - latency i (x i)) * (x i + δ) := by
  classical
  let p' : Link → ℝ := Function.update p i (K - latency i (x i + δ))
  have hp'0 : ∀ k, 0 ≤ p' k := fun k => by
    simp only [p', Function.update_apply]
    split_ifs <;> linarith [hoe.1 k]
  have hp'comp : ∀ q, owner q ≠ owner i → p' q = p q := fun q hq =>
    Function.update_of_ne (by rintro rfl; exact hq rfl) _ _
  have hcost : ∀ k, latency k (x' k) + p' k = K := fun k => by
    rcases eq_or_ne k i with rfl | hki
    · simp [p', hx'i]
    · simp only [p', Function.update_of_ne hki]
      exact hcost_other k hki
  have hbest := hoe.2.2 (owner i) p' x' hp'0 hp'comp
    (isPricedWardrop_of_effectiveCost_eq hx'feas hcost hKR hd)
  simp only [providerProfit] at hbest
  rw [sum_filter_eq_add_erase (fun k => owner k = owner i) rfl
      (fun m => p' m * x' m) (fun m => p m * x m)
      (fun m hm hmi => by simp [p', hmi, hx'own m hm hmi]),
    sum_filter_eq_add_erase (fun k => owner k = owner i) rfl
      (fun m => p m * x m) (fun m => p m * x m) (fun _ _ _ => rfl)] at hbest
  simp only [p', Function.update_self, hx'i, ← hi_eff] at hbest
  nlinarith

/-- **Partial-demand OE optimality** ([Acemoglu and Ozdaglar, Lemma 5.2(ii),
p. 14][AcemogluOzdaglar2007MOR]): under `ZeroLatencySingleton`, if an Oligopoly Equilibrium routes
strictly less than `d` units of traffic (`∑ i, x i < d`), then `x` is a social optimum. -/
theorem IsOligopolyEquilibrium.isSocialOptimum_of_sum_lt {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x) (hlt : ∑ i, x i < d) :
    IsSocialOptimum d R latency x := by
  classical
  by_cases hpos : ∃ i₀, 0 < p i₀ * x i₀
  · have hmarg_zero : ∀ i, R - latency i (x i) - x i * latencyDeriv i (x i) = 0 := fun i => by
      obtain ⟨hpi, hxi⟩ := hoe.price_pos_and_flow_pos h hzs hpos i
      have heff_R : latency i (x i) + p i = R := hoe.2.1.effectiveCost_eq_R_of_sum_lt hlt hxi
      have hp_ge : x i * latencyDeriv i (x i) ≤ p i := hoe.mul_latencyDeriv_le_price h i
      have hp_le : p i ≤ x i * latencyDeriv i (x i) + 0 := by
        refine le_mul_deriv_add_of_forall_pos_add (h.hasDerivAt i (x i) hxi.le) fun ε η hε hη => ?_
        obtain ⟨δ, hδ0, hδη, hδ_sum, hlat_lt_R⟩ :=
          h.exists_step_lt i hxi.le (sub_pos.mpr hlt) (by linarith : latency i (x i) < R) hη
        have hmul := hoe.inc_revenue_le_of_uniform_cost heff_R le_rfl hlat_lt_R.le
          (Function.update x i (x i + δ))
          (isFeasiblePricedFlow_update_add hoe.2.1.feasible hδ0.le (by linarith))
          (Function.update_self i _ x) (fun m _ hmi => Function.update_of_ne hmi _ x)
          (fun k hki => by
            rw [Function.update_of_ne hki]
            exact hoe.2.1.effectiveCost_eq_R_of_sum_lt hlt
              (hoe.price_pos_and_flow_pos h hzs hpos k).2)
          fun hlt' => (lt_irrefl _ hlt').elim
        exact ⟨δ, hδ0, hδη, (zero_add ε).symm ▸ le_div_mul_add_of_mul_le hδ0 hε.le hmul⟩
      linarith
    exact h.isSocialOptimum_iff_kkt.mpr
      ⟨hoe.2.1.feasible, 0, le_rfl, zero_mul _, fun i => (hmarg_zero i).le, fun i _ => hmarg_zero i⟩
  · push Not at hpos
    exact hoe.isSocialOptimum_of_forall_mul_eq_zero h fun i =>
      le_antisymm (hpos i) (mul_nonneg (hoe.1 i) (hoe.flow_nonneg i))

/-- **Intra-portfolio marginal-cost equalization**: at any positive-revenue Oligopoly Equilibrium
satisfying `ZeroLatencySingleton`, any two links `i` and `j` owned by the same provider equalize
marginal social cost `latency i (x i) + x i * latencyDeriv i (x i)`. -/
theorem IsOligopolyEquilibrium.marginalCost_eq_of_owner_eq {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) {i j : Link} (hij_own : owner i = owner j) :
    latency i (x i) + x i * latencyDeriv i (x i) =
      latency j (x j) + x j * latencyDeriv j (x j) := by
  have hle : ∀ a b : Link, owner a = owner b →
      latency b (x b) + x b * latencyDeriv b (x b) ≤
        latency a (x a) + x a * latencyDeriv a (x a) := by
    intro a b hab
    by_cases heq : a = b
    · subst heq
      exact le_rfl
    obtain ⟨hpa, hxa⟩ := hoe.price_pos_and_flow_pos h hzs hpos a
    obtain ⟨_, hxb⟩ := hoe.price_pos_and_flow_pos h hzs hpos b
    let K : ℝ := latency b (x b) + p b
    have hKa : latency a (x a) + p a = K := hoe.2.1.effectiveCost_eq_of_pos hxa hxb
    obtain ⟨η, hη, hlt_a⟩ := h.exists_radius_add_lt a hxa.le (by linarith : latency a (x a) < K)
    let g : ℝ → ℝ := fun t =>
      -((K - latency a (x a + t)) * (x a + t) + (K - latency b (x b - t)) * (x b - t))
    have hg_deriv : HasDerivAt g
        ((latency a (x a) + x a * latencyDeriv a (x a)) -
          (latency b (x b) + x b * latencyDeriv b (x b))) 0 := by
      have hrev : ∀ k : Link, HasDerivAt (fun u => (K - latency k u) * u)
          (K - latency k (x k) - x k * latencyDeriv k (x k)) (x k) := fun k => by
        convert (((hasDerivAt_const (x k) K).sub (h.hasDerivAt k (x k) (hoe.flow_nonneg k))).mul
          (hasDerivAt_id' (x k))) using 1
        simp only [Pi.sub_apply]
        ring
      convert ((HasDerivAt.comp_const_add (x a) 0 (by simpa using hrev a)).add
        (HasDerivAt.comp_const_sub (x b) 0 (by simpa using hrev b))).neg using 1
      ring
    have h0 : 0 ≤ (latency a (x a) + x a * latencyDeriv a (x a)) -
        (latency b (x b) + x b * latencyDeriv b (x b)) := by
      refine nonneg_of_hasDerivAt_of_forall_pos (lt_min hη hxb) hg_deriv fun t ht0 htm => ?_
      have hswap := hoe.swap_owned_revenue_le h hab heq hxb ht0 (htm.trans_le (min_le_right _ _))
        (hlt_a t ht0 (htm.trans_le (min_le_left _ _))).le
      simp only [g, add_zero, sub_zero, neg_le_neg_iff]
      rw [show K - latency a (x a) = p a by linarith, show K - latency b (x b) = p b by simp [K]]
      exact hswap
    linarith
  exact le_antisymm (hle j i hij_own.symm) (hle i j hij_own)

/-- **Zero-derivative competitor markup bound**: if full demand `d` is routed and some competitor
link `q` (`owner q ≠ owner i`) has `latencyDeriv q (x q) = 0`, then `p i = x i * latencyDeriv i
(x i)`. -/
theorem IsOligopolyEquilibrium.price_eq_mul_deriv_of_comp_deriv_zero {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) {i q : Link}
    (hq_comp : owner q ≠ owner i) (hq_deriv : latencyDeriv q (x q) = 0) :
    p i = x i * latencyDeriv i (x i) := by
  classical
  refine le_antisymm ?_ (hoe.mul_latencyDeriv_le_price h i)
  obtain ⟨hpi, hxi⟩ := hoe.price_pos_and_flow_pos h hzs hpos i
  obtain ⟨_, hxq⟩ := hoe.price_pos_and_flow_pos h hzs hpos q
  have hqi : q ≠ i := fun heq => hq_comp (heq ▸ rfl)
  have hlat_q0 : latency q (x q) = 0 := (h.latency_eq_zero_iff_deriv_eq_zero q hxq).mpr hq_deriv
  let K : ℝ := latency i (x i) + p i
  have hKq : latency q (x q) + p q = K := hoe.2.1.effectiveCost_eq_of_pos hxq hxi
  have hp_le : p i ≤ x i * latencyDeriv i (x i) + 0 := by
    refine le_mul_deriv_add_of_forall_pos_add (h.hasDerivAt i (x i) hxi.le) fun ε η hε hη => ?_
    obtain ⟨δ, hδ0, hδη, hδxq, hlat_i_lt, hlat_q_sub⟩ :=
      h.exists_zero_swap_step (K := K) i hxi.le hxq hlat_q0 (by simp only [K]; linarith) hη
    let x' : Link → ℝ := Function.update (Function.update x q (x q - δ)) i (x i + δ)
    have hx'sum : ∑ k, x' k = ∑ k, x k := Fintype.sum_update_sub_add_eq x hqi δ
    have hmul := hoe.inc_revenue_le_of_uniform_cost (K := K) rfl (hoe.2.1.used_le_reservation i hxi)
      hlat_i_lt.le x' ⟨nonneg_update_sub_add hoe.flow_nonneg hδ0.le hδxq.le,
        hx'sum.trans_le hoe.2.1.sum_le_demand⟩
      (Function.update_self i _ _)
      (fun m hm hmi => by simp [x', hmi, show m ≠ q from fun e => hq_comp (e ▸ hm)])
      (fun k hki => by
        rcases eq_or_ne k q with rfl | hkq
        · simp only [x', Function.update_of_ne hqi, Function.update_self, hlat_q_sub]
          linarith
        · simp only [x', Function.update_of_ne hki, Function.update_of_ne hkq]
          exact hoe.2.1.effectiveCost_eq_of_pos (hoe.price_pos_and_flow_pos h hzs hpos k).2 hxi)
      fun hK => hx'sum.trans (hoe.2.1.saturated ⟨i, hK⟩)
    exact ⟨δ, hδ0, hδη, (zero_add ε).symm ▸ le_div_mul_add_of_mul_le hδ0 hε.le hmul⟩
  linarith

/-- Shared portfolio-profit inequality under a signed flow redistribution `sStep` across
competitor links `owner q ≠ owner i` that shifts the uniform effective cost `cStar` by `δc`. -/
private theorem IsOligopolyEquilibrium.profit_flowShift_bound {d R : ℝ}
    {latency : Link → ℝ → ℝ} {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hsum_d : ∑ k, x k = d) {i : Link}
    (heff : ∀ k, latency k (x k) + p k = latency i (x i) + p i)
    (δc : ℝ) (sStep : Link → ℝ)
    (hi_le : ∑ q with owner q ≠ owner i, sStep q ≤ x i)
    (hcomp_nn : ∀ q, owner q ≠ owner i → 0 ≤ x q + sStep q)
    (hcomp_lat : ∀ q, owner q ≠ owner i → latency q (x q + sStep q) - latency q (x q) = δc)
    (hcR : latency i (x i) + p i + δc ≤ R)
    (hpi' : 0 ≤ latency i (x i) + p i + δc -
      latency i (x i - ∑ q with owner q ≠ owner i, sStep q))
    (hp_own : ∀ m, owner m = owner i → m ≠ i → 0 ≤ p m + δc) :
    δc * (∑ m with owner m = owner i, x m) +
      (latency i (x i) - latency i (x i - ∑ q with owner q ≠ owner i, sStep q)) *
        (x i - ∑ q with owner q ≠ owner i, sStep q) ≤
      (p i + δc) * ∑ q with owner q ≠ owner i, sStep q := by
  classical
  let ownSet : Finset Link := Finset.univ.filter fun m => owner m = owner i
  let compSet : Finset Link := Finset.univ.filter fun q => owner q ≠ owner i
  let Δs : ℝ := ∑ q ∈ compSet, sStep q
  let cStar : ℝ := latency i (x i) + p i
  let x' : Link → ℝ := flowShift i compSet sStep x
  let p' : Link → ℝ := fun k =>
    if k = i then cStar + δc - latency i (x i - Δs)
    else if owner k = owner i then p k + δc else p k
  have hi_not_comp : i ∉ compSet := fun hc => (Finset.mem_filter.mp hc).2 rfl
  have hp'0 : ∀ k, 0 ≤ p' k := fun k => by
    by_cases hki : k = i
    · subst hki
      simpa [p', cStar, Δs, compSet] using hpi'
    · by_cases hko : owner k = owner i <;> simp only [p', hki, hko, ↓reduceIte]
      · exact hp_own k hko hki
      · exact hoe.1 k
  have hx'sum : ∑ k, x' k = d := (sum_flowShift_eq hi_not_comp sStep x).trans hsum_d
  have hcost_eq : ∀ k, latency k (x' k) + p' k = cStar + δc := fun k => by
    by_cases hki : k = i
    · subst hki
      simp [x', flowShift, Δs, p']
    · by_cases hko : owner k = owner i
      · have hkc : k ∉ compSet := fun hc => (Finset.mem_filter.mp hc).2 hko
        simp only [x', flowShift, p', hki, hkc, hko, ↓reduceIte]
        linarith [heff k]
      · have hkc : k ∈ compSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hko⟩
        simp only [x', flowShift, p', hki, hkc, hko, ↓reduceIte]
        linarith [heff k, hcomp_lat k hko]
  have hbest := hoe.2.2 (owner i) p' x' hp'0
    (fun q hq => by simp [p', show q ≠ i from fun e => hq (e ▸ rfl), hq])
    (isPricedWardrop_of_effectiveCost_eq ⟨nonneg_flowShift hoe.flow_nonneg hi_le
      (fun q hq => hcomp_nn q (Finset.mem_filter.mp hq).2), hx'sum.le⟩ hcost_eq hcR fun _ => hx'sum)
  have hi_mem : i ∈ ownSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  change ∑ m ∈ ownSet, p' m * x' m ≤ ∑ m ∈ ownSet, p m * x m at hbest
  rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ (fun m => p m * x m) hi_mem]
    at hbest
  have hrest : ∑ m ∈ ownSet.erase i, p' m * x' m =
      (∑ m ∈ ownSet.erase i, p m * x m) + δc * ∑ m ∈ ownSet.erase i, x m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
    have hmo : owner m = owner i := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
    have hmc : m ∉ compSet := fun hc => (Finset.mem_filter.mp hc).2 hmo
    simp only [p', x', flowShift, hmi, hmo, hmc, ↓reduceIte]
    ring
  have hi_prod : p' i * x' i = p i * x i + δc * x i - (p i + δc) * Δs +
      (latency i (x i) - latency i (x i - Δs)) * (x i - Δs) := by
    simp only [p', x', flowShift, Δs, ↓reduceIte, cStar]
    ring
  have hXs_split : δc * ∑ m ∈ ownSet, x m = δc * x i + δc * ∑ m ∈ ownSet.erase i, x m := by
    rw [← Finset.add_sum_erase _ _ hi_mem, mul_add]
  change δc * ∑ m ∈ ownSet, x m +
      (latency i (x i) - latency i (x i - Δs)) * (x i - Δs) ≤ (p i + δc) * Δs
  linarith

private theorem firmFlow_and_compInvDerivSum_pos
    {owner : Link → Provider} {x : Link → ℝ} {latencyDeriv : Link → ℝ → ℝ}
    (hx_nn : ∀ m, 0 ≤ x m) {i : Link} (hxi : 0 < x i)
    (hcomp_ne : ∃ q, owner q ≠ owner i)
    (hcomp_pos : ∀ q, owner q ≠ owner i → 0 < latencyDeriv q (x q)) :
    0 < (∑ m ∈ Finset.univ.filter (fun m => owner m = owner i), x m) ∧
      0 < ∑ q ∈ Finset.univ.filter (fun q => owner q ≠ owner i), (latencyDeriv q (x q))⁻¹ := by
  obtain ⟨q₀, hq₀_comp⟩ := hcomp_ne
  exact ⟨hxi.trans_le (Finset.single_le_sum (fun m _ => hx_nn m)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)),
    Finset.sum_pos (fun q hq => inv_pos.mpr (hcomp_pos q (Finset.mem_filter.mp hq).2))
      ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀_comp⟩⟩⟩

/-- **Positive-derivative competitor markup upper bound**: when every competitor link `q`
(`owner q ≠ owner i`) has `0 < latencyDeriv q (x q)` and at least one competitor link exists,
`p i ≤ x i * latencyDeriv i (x i) + (∑ m with owner m = owner i, x m) /
(∑ q with owner q ≠ owner i, (latencyDeriv q (x q))⁻¹)`. -/
theorem IsOligopolyEquilibrium.price_le_mul_deriv_add_markup {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) (hsum : ∑ k, x k = d) {i : Link}
    (hcomp_ne : ∃ q, owner q ≠ owner i)
    (hcomp_pos : ∀ q, owner q ≠ owner i → 0 < latencyDeriv q (x q)) :
    p i ≤ x i * latencyDeriv i (x i) +
      (∑ m with owner m = owner i, x m) /
        (∑ q with owner q ≠ owner i, (latencyDeriv q (x q))⁻¹) := by
  classical
  let ownSet : Finset Link := Finset.univ.filter fun m => owner m = owner i
  let compSet : Finset Link := Finset.univ.filter fun q => owner q ≠ owner i
  obtain ⟨q₀, hq₀_comp⟩ := hcomp_ne
  have hcomp_ne' : compSet.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀_comp⟩⟩
  have hall_pos := hoe.price_pos_and_flow_pos h hzs hpos
  obtain ⟨hpi, hxi⟩ := hall_pos i
  let Xs : ℝ := ∑ m ∈ ownSet, x m
  let Sinv : ℝ := ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹
  obtain ⟨hXs_pos, hSinv_pos⟩ :=
    firmFlow_and_compInvDerivSum_pos hoe.flow_nonneg hxi ⟨q₀, hq₀_comp⟩ hcomp_pos
  refine le_mul_deriv_add_of_forall_pos_add (h.hasDerivAt i (x i) hxi.le) fun ε η hε hη => ?_
  obtain ⟨η₁, hη₁, hlt_i⟩ :=
    h.exists_radius_add_lt i hxi.le (by linarith : latency i (x i) < latency i (x i) + p i / 2)
  obtain ⟨b_sub, hb_sub, hsub⟩ := h.exists_sub_steps_of_deriv_pos compSet
    (fun q _ => (hall_pos q).2) (fun q hq => hcomp_pos q (Finset.mem_filter.mp hq).2)
    (lt_min hη hη₁)
  obtain ⟨b_own, hb_own, hown_lt⟩ := exists_pos_lt_finset ownSet fun m _ => (hall_pos m).1
  let μ : ℝ := min (min b_sub b_own) (min (p i / 4) ε) / 2
  have hμ0 : 0 < μ := half_pos (lt_min (lt_min hb_sub hb_own) (lt_min (by positivity) hε))
  have hμlt : μ < min (min b_sub b_own) (min (p i / 4) ε) :=
    half_lt_self (lt_min (lt_min hb_sub hb_own) (lt_min (by positivity) hε))
  have hμ_sub : μ < b_sub := hμlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hμ_own : ∀ m ∈ ownSet, μ < p m := fun m hm =>
    (hμlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))).trans (hown_lt m hm)
  have hμ_pi4 : μ ≤ p i / 4 := hμlt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμ_ε : μ < ε := hμlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨step, hstep, hΔ_lt, hΔ_ge⟩ := hsub μ hμ0 hμ_sub
  let Δ : ℝ := ∑ q ∈ compSet, step q
  have hΔ0 : 0 < Δ := Finset.sum_pos (fun q hq => (hstep q hq).1) hcomp_ne'
  have hlat_i_inc : latency i (x i + Δ) < latency i (x i) + p i / 2 :=
    hlt_i Δ hΔ0 (hΔ_lt.trans_le (min_le_right _ _))
  have hneg_sum : ∑ q ∈ compSet, (-step q) = -Δ := by simp [Δ, Finset.sum_neg_distrib]
  have hpΔ_raw := hoe.profit_flowShift_bound hsum
    (fun k => hoe.2.1.effectiveCost_eq_of_pos (hall_pos k).2 hxi) (-μ) (fun q => -step q)
    (by
      change ∑ q ∈ compSet, (-step q) ≤ x i
      rw [hneg_sum]
      linarith)
    (fun q hq => by linarith [(hstep q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)).2.1])
    (fun q hq => by
      rw [← sub_eq_add_neg]
      linarith [(hstep q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)).2.2])
    (by linarith [hoe.2.1.used_le_reservation i hxi])
    (by
      change 0 ≤ latency i (x i) + p i + -μ - latency i (x i - ∑ q ∈ compSet, (-step q))
      rw [hneg_sum, sub_neg_eq_add]
      linarith)
    (fun m hm _ => by linarith [hμ_own m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)])
  change -μ * Xs + (latency i (x i) - latency i (x i - ∑ q ∈ compSet, (-step q))) *
      (x i - ∑ q ∈ compSet, (-step q)) ≤ (p i + -μ) * ∑ q ∈ compSet, (-step q) at hpΔ_raw
  rw [hneg_sum, sub_neg_eq_add] at hpΔ_raw
  have hμXs : μ * Xs ≤ (Xs / Sinv) * Δ := by
    rw [div_mul_eq_mul_div Xs Sinv Δ, le_div_iff₀ hSinv_pos]
    nlinarith [mul_le_mul_of_nonneg_right hΔ_ge hXs_pos.le]
  refine ⟨Δ, hΔ0, hΔ_lt.trans_le (min_le_left _ _), ?_⟩
  rw [div_mul_eq_mul_div]
  have hdiv : p i - (Xs / Sinv + ε) ≤ (latency i (x i + Δ) - latency i (x i)) * (x i + Δ) / Δ :=
    (le_div_iff₀ hΔ0).2 (by nlinarith)
  linarith

/-- Complementary markup lower bound when equilibrium effective cost is strictly below `R`. -/
private theorem IsOligopolyEquilibrium.mul_deriv_add_markup_le_price {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) {i : Link} (hc_lt_R : latency i (x i) + p i < R)
    (hcomp_ne : ∃ q, owner q ≠ owner i)
    (hcomp_pos : ∀ q, owner q ≠ owner i → 0 < latencyDeriv q (x q)) :
    x i * latencyDeriv i (x i) +
        (∑ m with owner m = owner i, x m) /
          (∑ q with owner q ≠ owner i, (latencyDeriv q (x q))⁻¹) ≤ p i := by
  classical
  have hall_pos := hoe.price_pos_and_flow_pos h hzs hpos
  obtain ⟨_, hxi⟩ := hall_pos i
  have hsum_d : ∑ k, x k = d := hoe.2.1.saturated ⟨i, hc_lt_R⟩
  let ownSet : Finset Link := Finset.univ.filter fun m => owner m = owner i
  let compSet : Finset Link := Finset.univ.filter fun q => owner q ≠ owner i
  obtain ⟨q₀, hq₀_comp⟩ := hcomp_ne
  have hcomp_ne' : compSet.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀_comp⟩⟩
  let Xs : ℝ := ∑ m ∈ ownSet, x m
  let Sinv : ℝ := ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹
  obtain ⟨hXs_pos, hSinv_pos⟩ :=
    firmFlow_and_compInvDerivSum_pos hoe.flow_nonneg hxi ⟨q₀, hq₀_comp⟩ hcomp_pos
  by_contra hlt_lb
  have hlt_lb' : p i < x i * latencyDeriv i (x i) + Xs / Sinv := not_le.mp hlt_lb
  set ε : ℝ := (x i * latencyDeriv i (x i) + Xs / Sinv - p i) / 2 with hε_def
  have hε : 0 < ε := by linarith
  have hm_le : x i * latencyDeriv i (x i) ≤ p i - Xs / Sinv + ε := by
    refine mul_deriv_le_of_forall_pos_sub hxi (h.hasDerivAt i (x i) hxi.le) fun η hη => ?_
    obtain ⟨b_add, hb_add, hadd⟩ := exists_add_steps_of_monotoneOn compSet
      (fun q _ => hoe.flow_nonneg q) (fun q _ => h.monotoneOn q) (fun q _ => h.continuousOn q)
      (fun q hq t ht => by
        linarith [h.add_deriv_mul_le q (hoe.flow_nonneg q)
          (show 0 ≤ x q + t by linarith [hoe.flow_nonneg q]),
          mul_pos (hcomp_pos q (Finset.mem_filter.mp hq).2) ht]) (lt_min hη hxi)
    let μ : ℝ := min (min (R - (latency i (x i) + p i)) b_add) ε / 2
    have hμ0 : 0 < μ := half_pos (lt_min (lt_min (by linarith) hb_add) hε)
    have hμlt : μ < min (min (R - (latency i (x i) + p i)) b_add) ε :=
      half_lt_self (lt_min (lt_min (by linarith) hb_add) hε)
    obtain ⟨step, hstep, hΔ_lt⟩ :=
      hadd μ hμ0 (hμlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    let Δ : ℝ := ∑ q ∈ compSet, step q
    have hΔ0 : 0 < Δ := Finset.sum_pos (fun q hq => (hstep q hq).1) hcomp_ne'
    have hΔx : Δ < x i := hΔ_lt.trans_le (min_le_right _ _)
    have hΔ_le : Δ ≤ μ * Sinv := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hdq := hcomp_pos q (Finset.mem_filter.mp hq).2
      rw [← div_eq_mul_inv, le_div_iff₀ hdq]
      linarith [h.add_deriv_mul_le q (hoe.flow_nonneg q)
        (show 0 ≤ x q + step q by linarith [hoe.flow_nonneg q, (hstep q hq).1]), (hstep q hq).2]
    have hpΔ_raw := hoe.profit_flowShift_bound hsum_d
      (fun k => hoe.2.1.effectiveCost_eq_of_pos (hall_pos k).2 hxi) μ step hΔx.le
      (fun q hq => by
        linarith [hoe.flow_nonneg q, (hstep q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)).1])
      (fun q hq => (hstep q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)).2)
      (by linarith [hμlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))])
      (by
        change 0 ≤ latency i (x i) + p i + μ - latency i (x i - Δ)
        linarith [h.latency_le i (by linarith) (by linarith : x i - Δ ≤ x i)])
      (fun m _ _ => by linarith [hoe.1 m])
    change μ * Xs + (latency i (x i) - latency i (x i - Δ)) * (x i - Δ) ≤ (p i + μ) * Δ
      at hpΔ_raw
    have hμXs : (Xs / Sinv) * Δ ≤ μ * Xs := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hSinv_pos]
      nlinarith [mul_le_mul_of_nonneg_left hΔ_le hXs_pos.le]
    exact ⟨Δ, hΔ0, hΔ_lt.trans_le (min_le_left _ _), hΔx,
      div_mul_le_of_mul_le hΔ0 (by nlinarith [hμlt.trans_le (min_le_right _ _)])⟩
  linarith

/-- **Explicit OE price formula** ([Acemoglu and Ozdaglar, Corollary 4.1,
p. 12][AcemogluOzdaglar2007MOR]; [Ozdaglar and Srikant, Section 22.2.4,
p. 583][OzdaglarSrikant2007]): at any positive-revenue Oligopoly Equilibrium satisfying
`ZeroLatencySingleton` with at least two active providers (`∃ q, owner q ≠ owner i`),
* if `latencyDeriv q (x q) = 0` for some `q` with `owner q ≠ owner i`, then
  `p i = x i * latencyDeriv i (x i)`;
* otherwise,
  `p i = min (R - latency i (x i)) (x i * latencyDeriv i (x i) +
    (∑ m with owner m = owner i, x m) / (∑ q with owner q ≠ owner i, (latencyDeriv q (x q))⁻¹))`. -/
theorem IsOligopolyEquilibrium.price_eq_min_markup {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) {i : Link}
    (hcomp_ne : ∃ q, owner q ≠ owner i)
    (hcomp_pos : ∀ q, owner q ≠ owner i → 0 < latencyDeriv q (x q)) :
    p i = min (R - latency i (x i))
      (x i * latencyDeriv i (x i) +
        (∑ m with owner m = owner i, x m) /
          (∑ q with owner q ≠ owner i, (latencyDeriv q (x q))⁻¹)) := by
  classical
  obtain ⟨_, hxi⟩ := hoe.price_pos_and_flow_pos h hzs hpos i
  rcases (hoe.2.1.used_le_reservation i hxi).eq_or_lt with hc_eq_R | hc_lt_R
  · have hpR : p i = R - latency i (x i) := by linarith
    rcases hoe.2.1.sum_le_demand.lt_or_eq with hlt_d | hsum_d
    · obtain ⟨_, μ, _, hcomp_μ, _, heq_μ⟩ :=
        h.isSocialOptimum_iff_kkt.mp (hoe.isSocialOptimum_of_sum_lt h hzs hlt_d)
      have hμ_zero : μ = 0 := (mul_eq_zero.mp hcomp_μ).resolve_right (by linarith)
      have heq_i := heq_μ i hxi
      rw [hμ_zero] at heq_i
      have hdiv_nn : 0 ≤ (∑ m with owner m = owner i, x m) /
          (∑ q with owner q ≠ owner i, (latencyDeriv q (x q))⁻¹) :=
        div_nonneg (Finset.sum_nonneg fun m _ => hoe.flow_nonneg m) (Finset.sum_nonneg fun q hq =>
          inv_nonneg.mpr (hcomp_pos q (Finset.mem_filter.mp hq).2).le)
      rw [hpR, min_eq_left (by linarith)]
    · have hub := hoe.price_le_mul_deriv_add_markup h hzs hpos hsum_d hcomp_ne hcomp_pos
      rw [hpR, min_eq_left (by linarith)]
  · have hsum_d : ∑ k, x k = d := hoe.2.1.saturated ⟨i, hc_lt_R⟩
    have hub := hoe.price_le_mul_deriv_add_markup h hzs hpos hsum_d hcomp_ne hcomp_pos
    have hlb := hoe.mul_deriv_add_markup_le_price h hzs hpos hc_lt_R hcomp_ne hcomp_pos
    rw [le_antisymm hub hlb, min_eq_right (by linarith)]

/-- **Two-link duopoly markup formula** ([Ozdaglar and Srikant, Section 22.2.4, Eq. (22.27),
p. 583][OzdaglarSrikant2007]): in a two-link network where each link is owned by a distinct
provider (`owner = id`), if the equilibrium effective cost is strictly below the reservation
utility `R`, then `p i = x i * (latencyDeriv 0 (x 0) + latencyDeriv 1 (x 1))`. -/
theorem IsOligopolyEquilibrium.price_eq_two_link_markup {d R : ℝ}
    {latency latencyDeriv : Fin 2 → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {p x : Fin 2 → ℝ} (hoe : IsOligopolyEquilibrium d R latency id p x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) {i : Fin 2}
    (heff_lt : latency i (x i) + p i < R) :
    p i = x i * (latencyDeriv 0 (x 0) + latencyDeriv 1 (x 1)) := by
  have hzs : ZeroLatencySingleton latency id x :=
    zeroLatencySingleton_of_injective Function.injective_id x
  have hpair : ∀ (a b : Fin 2), a ≠ b → latency a (x a) + p a < R →
      p a = x a * (latencyDeriv a (x a) + latencyDeriv b (x b)) := fun a b hab hlt => by
    rcases (h.latencyDeriv_nonneg b (hoe.flow_nonneg b)).eq_or_lt with hb0 | hb_pos
    · rw [hoe.price_eq_mul_deriv_of_comp_deriv_zero h hzs hpos hab.symm hb0.symm, ← hb0, add_zero]
    · have hcomp_pos : ∀ r : Fin 2, id r ≠ id a → 0 < latencyDeriv r (x r) := fun r hr => by
        have hrb : r = b := by fin_cases a <;> fin_cases b <;> fin_cases r <;> simp_all
        exact hrb ▸ hb_pos
      have hmin := hoe.price_eq_min_markup h hzs hpos ⟨b, hab.symm⟩ hcomp_pos
      have hne_R : p a ≠ R - latency a (x a) := by linarith
      rcases min_cases (R - latency a (x a))
        (x a * latencyDeriv a (x a) +
          (∑ m with id m = id a, x m) / (∑ r with id r ≠ id a, (latencyDeriv r (x r))⁻¹)) with
        ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd (hmin.trans h1) hne_R
      · rw [h1] at hmin
        rw [hmin]
        fin_cases a <;> fin_cases b <;>
          simp_all [Finset.sum_filter, Fin.sum_univ_two, div_inv_eq_mul] <;> ring
  fin_cases i
  · exact hpair 0 1 (by decide) heff_lt
  · rw [add_comm]
    exact hpair 1 0 (by decide) heff_lt

end PriceCharacterization

section FiveSixthsBound

private theorem socialSurplus_eq_add_mul_sum {Link : Type*} [Fintype Link] (R₁ R₂ : ℝ)
    (latency : Link → ℝ → ℝ) (z : Link → ℝ) :
    socialSurplus R₁ latency z = socialSurplus R₂ latency z + (R₁ - R₂) * ∑ k, z k := by
  sum_ring [socialSurplus]

/-- **Acemoglu–Ozdaglar `5 / 6` Oligopoly Efficiency Bound** ([Ozdaglar and Srikant, Theorem 22.3,
p. 584][OzdaglarSrikant2007]; [Acemoglu and Ozdaglar, Theorem 5.2,
p. 20][AcemogluOzdaglar2007MOR]): for any multi-provider parallel-link network with smooth convex
latencies (`latency i 0 = 0`) and any pure-strategy Oligopoly Equilibrium `(p, x)` satisfying
`ZeroLatencySingleton`, `5 * socialSurplus R latency y ≤ 6 * socialSurplus R latency x` for every
feasible flow `y`. -/
theorem oligopoly_surplus_five_sixths {Link Provider : Type*} [Fintype Link] [DecidableEq Provider]
    {d R : ℝ} {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x y : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hy : IsFeasiblePricedFlow d y) :
    5 * socialSurplus R latency y ≤ 6 * socialSurplus R latency x := by
  classical
  by_cases hne : Nonempty Link
  · have of_opt (hopt : IsSocialOptimum d R latency x) :
        5 * socialSurplus R latency y ≤ 6 * socialSurplus R latency x := by
      linarith [hopt.2 y hy, hoe.2.1.socialSurplus_nonneg hoe.1]
    by_cases hpos : ∃ i₀, 0 < p i₀ * x i₀
    · rcases hoe.2.1.sum_le_demand.lt_or_eq with hlt_d | hsum_d
      · exact of_opt (hoe.isSocialOptimum_of_sum_lt h hzs hlt_d)
      · have hall_pos := hoe.price_pos_and_flow_pos h hzs hpos
        let mc : Link → ℝ := fun k => latency k (x k) + x k * latencyDeriv k (x k)
        obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ mc Finset.univ_nonempty
        let m : ℝ := mc i₀
        let s₀ : Provider := owner i₀
        let cStar : ℝ := latency i₀ (x i₀) + p i₀
        have hcR : cStar ≤ R := hoe.2.1.used_le_reservation i₀ (hall_pos i₀).2
        have hm0 : 0 ≤ m := add_nonneg (h.latency_nonneg i₀ (hoe.flow_nonneg i₀))
          (mul_nonneg (hoe.flow_nonneg i₀) (h.latencyDeriv_nonneg i₀ (hoe.flow_nonneg i₀)))
        have heff_all : ∀ k, latency k (x k) + p k = cStar := fun k =>
          hoe.2.1.effectiveCost_eq_of_pos (hall_pos k).2 (hall_pos i₀).2
        have hmc_le_c : ∀ k, mc k ≤ cStar := fun k => by
          rw [← heff_all k]
          linarith [hoe.mul_latencyDeriv_le_price h k]
        let dU : ℝ := cStar - m
        have hdU0 : 0 ≤ dU := sub_nonneg.mpr (hmc_le_c i₀)
        have hd_pos : 0 < d := hsum_d ▸ (hall_pos i₀).2.trans_le
          (Finset.single_le_sum (fun k _ => hoe.flow_nonneg k) (Finset.mem_univ i₀))
        have hy_shift : socialSurplus R latency y ≤
            socialSurplus cStar latency y + (R - cStar) * d := by
          rw [socialSurplus_eq_add_mul_sum R cStar latency y]
          linarith [mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr hcR)]
        have hx_shift : socialSurplus R latency x =
            socialSurplus cStar latency x + (R - cStar) * d := by
          rw [socialSurplus_eq_add_mul_sum R cStar latency x, hsum_d]
        suffices hc_bound : 5 * socialSurplus cStar latency y ≤
            6 * socialSurplus cStar latency x by
          linarith [mul_nonneg (sub_nonneg.mpr hcR) hd_pos.le]
        have hbound_of_opt (hopt_c : IsSocialOptimum d cStar latency x) :
            5 * socialSurplus cStar latency y ≤ 6 * socialSurplus cStar latency x := by
          have h0_feas : IsFeasiblePricedFlow d (0 : Link → ℝ) :=
            ⟨fun _ => le_rfl, by simp [hd_pos.le]⟩
          have h0_val : socialSurplus cStar latency (0 : Link → ℝ) = 0 := by simp [socialSurplus]
          linarith [hopt_c.2 y hy, hopt_c.2 0 h0_feas]
        by_cases hcomp_ne : ∃ q, owner q ≠ s₀
        · by_cases hcomp_z : ∃ q, owner q ≠ s₀ ∧ latencyDeriv q (x q) = 0
          · obtain ⟨q, hq_comp, hq_z⟩ := hcomp_z
            have hdU_zero : cStar = m := by
              simp only [cStar, m, mc,
                hoe.price_eq_mul_deriv_of_comp_deriv_zero h hzs hpos hq_comp hq_z]
            have hmc_eq : ∀ k, mc k = cStar := fun k =>
              le_antisymm (hmc_le_c k) (hdU_zero ▸ hi₀_min k (Finset.mem_univ k))
            exact hbound_of_opt (h.isSocialOptimum_iff_kkt.mpr
              ⟨hoe.2.1.feasible, 0, le_rfl, zero_mul _, fun k => by linarith [hmc_eq k],
                fun k _ => by linarith [hmc_eq k]⟩)
          · push Not at hcomp_z
            have hcomp_pos : ∀ q, owner q ≠ s₀ → 0 < latencyDeriv q (x q) := fun q hq =>
              lt_of_le_of_ne (h.latencyDeriv_nonneg q (hoe.flow_nonneg q)) (Ne.symm (hcomp_z q hq))
            have hy_env : socialSurplus cStar latency y ≤
                dU * d + ∑ k, linkSurplusEnvelope m (latency k (x k))
                  (x k * latencyDeriv k (x k)) (latencyDeriv k (x k)) := by
              rw [socialSurplus_eq_add_mul_sum cStar m latency y]
              have h1 : dU * ∑ k, y k ≤ dU * d := mul_le_mul_of_nonneg_left hy.2 hdU0
              have h2 : socialSurplus m latency y ≤
                  ∑ k, linkSurplusEnvelope m (latency k (x k))
                    (x k * latencyDeriv k (x k)) (latencyDeriv k (x k)) :=
                Finset.sum_le_sum fun k _ => by
                  simpa only [sub_mul, mul_comm (latency k (y k))] using
                    linkSurplusEnvelope_ge h k (hoe.flow_nonneg k) (hy.1 k) hm0
                      (hi₀_min k (Finset.mem_univ k))
              linarith
            have hx_decomp : socialSurplus cStar latency x =
                dU * d + socialSurplus m latency x := by
              rw [socialSurplus_eq_add_mul_sum cStar m latency x, hsum_d]
              ring
            let ownSet : Finset Link := Finset.univ.filter fun k => owner k = s₀
            let compSet : Finset Link := Finset.univ.filter fun q => owner q ≠ s₀
            have hub_i₀ :=
              hoe.price_le_mul_deriv_add_markup h hzs hpos hsum_d hcomp_ne hcomp_pos
            have hSinv_pos :=
              (firmFlow_and_compInvDerivSum_pos hoe.flow_nonneg (hall_pos i₀).2
                hcomp_ne hcomp_pos).2
            have hdU_Xs : dU * ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹ ≤ ∑ r ∈ ownSet, x r :=
              (le_div_iff₀ hSinv_pos).mp (by
                simp only [dU, cStar, m, mc, ownSet]
                linarith [hub_i₀])
            have hdU_d_ge : ∑ q ∈ compSet, (dU ^ 2 / latencyDeriv q (x q) + dU * x q) ≤
                dU * d := by
              have hsum1 : dU * (dU * ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹) =
                  ∑ q ∈ compSet, dU ^ 2 / latencyDeriv q (x q) := by
                sum_ring
              have hd_split : d = (∑ r ∈ ownSet, x r) + ∑ q ∈ compSet, x q :=
                hsum_d ▸ (Finset.sum_filter_add_sum_filter_not Finset.univ _ x).symm
              rw [hd_split, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
              linarith [mul_le_mul_of_nonneg_left hdU_Xs hdU0]
            have hsum_bound := sum_linkSurplusEnvelope_bound (dU := dU) h hoe.flow_nonneg hm0
              (le_refl 5) compSet (fun k => hi₀_min k (Finset.mem_univ k))
              (fun k hk => hoe.marginalCost_eq_of_owner_eq h hzs hpos (by simpa [compSet] using hk))
              (fun q hq => hcomp_pos q (Finset.mem_filter.mp hq).2)
              (fun q _ => by linarith [hmc_le_c q])
            have hsurp_m : socialSurplus m latency x = ∑ k, (m * x k - x k * latency k (x k)) := by
              sum_ring [socialSurplus]
            linarith
        · push Not at hcomp_ne
          have hmc_eq : ∀ k, mc k = m := fun k =>
            hoe.marginalCost_eq_of_owner_eq h hzs hpos (hcomp_ne k)
          exact hbound_of_opt (h.isSocialOptimum_iff_kkt.mpr
            ⟨hoe.2.1.feasible, dU, hdU0, by rw [hsum_d, sub_self, mul_zero],
              fun k => by linarith [hmc_eq k], fun k _ => by linarith [hmc_eq k]⟩)
    · push Not at hpos
      exact of_opt (hoe.isSocialOptimum_of_forall_mul_eq_zero h fun i =>
        le_antisymm (hpos i) (mul_nonneg (hoe.1 i) (hoe.flow_nonneg i)))
  · rw [not_nonempty_iff] at hne
    simp [socialSurplus]

/-- Single-link-per-provider corollary of **Theorem 22.3** (requiring no `ZeroLatencySingleton`
hypothesis when `Function.Injective owner`). -/
theorem oligopoly_surplus_five_sixths_of_injective {Link Provider : Type*} [Fintype Link]
    [DecidableEq Provider] {d R : ℝ} {latency latencyDeriv : Link → ℝ → ℝ}
    (h : SmoothConvexLatencies latency latencyDeriv) {owner : Link → Provider}
    (hinj : Function.Injective owner) {p x y : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x) (hy : IsFeasiblePricedFlow d y) :
    5 * socialSurplus R latency y ≤ 6 * socialSurplus R latency x :=
  oligopoly_surplus_five_sixths h hoe (zeroLatencySingleton_of_injective hinj x) hy

/-- Ratio form of **Theorem 22.3** ([Ozdaglar and Srikant, Eq. (22.28) and Theorem 22.3,
pp. 583–584][OzdaglarSrikant2007]): `5 / 6 ≤ S(x) / S(xS)` whenever `0 < S(xS)`. -/
theorem oligopoly_efficiency_ge_five_sixths {Link Provider : Type*} [Fintype Link]
    [DecidableEq Provider] {d R : ℝ} {latency latencyDeriv : Link → ℝ → ℝ}
    (h : SmoothConvexLatencies latency latencyDeriv) {owner : Link → Provider} {p x xS : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hopt : IsSocialOptimum d R latency xS) (hpos : 0 < socialSurplus R latency xS) :
    (5 : ℝ) / 6 ≤ socialSurplus R latency x / socialSurplus R latency xS := by
  rw [div_le_div_iff₀ (by positivity) hpos]
  linarith [oligopoly_surplus_five_sixths h hoe hzs hopt.1]

end FiveSixthsBound

section OligopolyTightnessFamily

/-!
### Exact `5 / 6` witness on `I = n + 2` links ([OzdaglarSrikant2007], Example 22.2, p. 584)
-/

private theorem sum_fin_succ_ite {n : ℕ} (a b : ℝ) :
    ∑ i : Fin (n + 2), (if i = 0 then a else b) = a + ((n : ℝ) + 1) * b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 2))), ite_eq_left rfl,
    Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Latency functions of **Example 22.2** on `Fin (n + 2)` links: `0` on link `0` and
`(3 / 2) * (n + 1) * u` on links `i ≠ 0` ([Ozdaglar and Srikant, Example 22.2,
p. 584][OzdaglarSrikant2007]; [Acemoglu and Ozdaglar, Example 5.2,
p. 18][AcemogluOzdaglar2007MOR]). -/
@[expose] noncomputable def oligopolyTightnessLatency (n : ℕ) (i : Fin (n + 2)) (u : ℝ) : ℝ :=
  if i = 0 then 0 else (3 / 2) * ((n : ℝ) + 1) * u

/-- Latency derivatives of `oligopolyTightnessLatency`. -/
@[expose] noncomputable def oligopolyTightnessLatencyDeriv (n : ℕ) (i : Fin (n + 2))
    (_ : ℝ) : ℝ :=
  if i = 0 then 0 else (3 / 2) * ((n : ℝ) + 1)

/-- Equilibrium prices `(1, 1 / 2, ..., 1 / 2)` of **Example 22.2**. -/
@[expose] noncomputable def oligopolyTightnessPrice (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  if i = 0 then 1 else 1 / 2

/-- Equilibrium flows `(2 / 3, 1 / (3 * (n + 1)), ..., 1 / (3 * (n + 1)))` of **Example 22.2**. -/
@[expose] noncomputable def oligopolyTightnessFlow (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  if i = 0 then 2 / 3 else 1 / (3 * ((n : ℝ) + 1))

/-- Socially optimal flow `(1, 0, ..., 0)` of **Example 22.2**. -/
@[expose] def oligopolyTightnessOptFlow (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  if i = 0 then 1 else 0

theorem oligopolyTightness_smoothConvex (n : ℕ) :
    SmoothConvexLatencies (oligopolyTightnessLatency n) (oligopolyTightnessLatencyDeriv n) := by
  let a : Fin (n + 2) → ℝ := fun i => if i = 0 then 0 else (3 / 2) * ((n : ℝ) + 1)
  have hlat : oligopolyTightnessLatency n = fun i u => a i * u := by
    funext i u
    by_cases hi : i = 0 <;> simp [oligopolyTightnessLatency, a, hi]
  rw [hlat]
  exact SmoothConvexLatencies.linear fun i => by
    by_cases hi : i = 0 <;> simp only [a, hi, ↓reduceIte] <;> positivity

/-- `(oligopolyTightnessPrice n, oligopolyTightnessFlow n)` is a pure-strategy Oligopoly Equilibrium
on `Fin (n + 2)` under single-link ownership `id` ([Ozdaglar and Srikant, Example 22.2,
p. 584][OzdaglarSrikant2007]). -/
theorem oligopolyTightness_isOligopolyEquilibrium (n : ℕ) :
    IsOligopolyEquilibrium 1 1 (oligopolyTightnessLatency n) id
      (oligopolyTightnessPrice n) (oligopolyTightnessFlow n) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum : ∑ i : Fin (n + 2), oligopolyTightnessFlow n i = 1 := by
    simp only [oligopolyTightnessFlow, sum_fin_succ_ite]
    field_simp
    ring
  have heff_one : ∀ i : Fin (n + 2),
      oligopolyTightnessLatency n i (oligopolyTightnessFlow n i) +
        oligopolyTightnessPrice n i = 1 := fun i => by
    by_cases hi : i = 0
    · simp [oligopolyTightnessLatency, oligopolyTightnessPrice, hi]
    · simp only [oligopolyTightnessLatency, oligopolyTightnessFlow, oligopolyTightnessPrice, hi,
        ↓reduceIte]
      field_simp
      ring
  refine ⟨fun i => by
      by_cases hi : i = 0 <;> simp only [oligopolyTightnessPrice, hi, ↓reduceIte] <;> positivity,
    isPricedWardrop_of_effectiveCost_eq ⟨fun i => by
      by_cases hi : i = 0 <;> simp only [oligopolyTightnessFlow, hi, ↓reduceIte] <;> positivity,
      hsum.le⟩ heff_one le_rfl fun _ => hsum,
    fun s p' x' hp'0 hp'comp hw' => ?_⟩
  simp only [providerProfit, id_eq, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_singleton]
  by_cases hs : s = 0
  · subst hs
    simp only [oligopolyTightnessPrice, oligopolyTightnessFlow, ↓reduceIte, one_mul]
    rcases (hw'.1.1 0).eq_or_lt with hx0_z | hx0_pos
    · rw [← hx0_z, mul_zero]
      positivity
    rcases le_or_gt (p' 0) (1 / 2) with hp_le | hp_gt
    · have hx0_le : x' 0 ≤ 1 :=
        (Finset.single_le_sum (fun k _ => hw'.1.1 k) (Finset.mem_univ 0)).trans hw'.1.2
      nlinarith [hp'0 0, hw'.1.1 0]
    · have hj_lb : ∀ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0,
          (2 / (3 * ((n : ℝ) + 1))) * (p' 0 - 1 / 2) ≤ x' j := fun j hj => by
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        have hward := hw'.2.1 0 j hx0_pos
        have hpj : p' j = 1 / 2 := by
          rw [hp'comp j hj0]
          simp [oligopolyTightnessPrice, hj0]
        simp only [oligopolyTightnessLatency, ↓reduceIte, hj0, hpj, zero_add] at hward
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      have hsum_er : (2 / 3) * (p' 0 - 1 / 2) ≤
          ∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0, x' j := by
        have h1 := Finset.sum_le_sum hj_lb
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at h1
        have hl : ((n + 2 - 1 : ℕ) : ℝ) * ((2 / (3 * ((n : ℝ) + 1))) * (p' 0 - 1 / 2)) =
            (2 / 3) * (p' 0 - 1 / 2) := by
          push_cast
          field_simp
        linarith
      have htot_le : x' 0 + ∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0, x' j ≤ 1 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).trans_le hw'.1.2
      linarith [mul_le_mul_of_nonneg_left (by linarith : x' 0 ≤ 4 / 3 - 2 / 3 * p' 0) (hp'0 0),
        sq_nonneg (p' 0 - 1)]
  · have hprod_s : oligopolyTightnessPrice n s * oligopolyTightnessFlow n s =
        1 / (6 * ((n : ℝ) + 1)) := by
      simp only [oligopolyTightnessPrice, oligopolyTightnessFlow, hs, ↓reduceIte]
      field_simp
      ring
    rw [hprod_s]
    rcases (hw'.1.1 s).eq_or_lt with hxs_z | hxs_pos
    · rw [← hxs_z, mul_zero]
      positivity
    have hward_s0 := hw'.2.1 s 0 hxs_pos
    have hp'0_eq : p' 0 = 1 := by
      rw [hp'comp 0 (Ne.symm hs)]
      simp [oligopolyTightnessPrice]
    simp only [oligopolyTightnessLatency, hs, ↓reduceIte, hp'0_eq, zero_add] at hward_s0
    have hxs_ub : x' s ≤ (1 - p' s) * (2 / (3 * ((n : ℝ) + 1))) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith
    have hquad : p' s * ((1 - p' s) * (2 / (3 * ((n : ℝ) + 1)))) =
        1 / (6 * ((n : ℝ) + 1)) - (p' s - 1 / 2) ^ 2 * (2 / (3 * ((n : ℝ) + 1))) := by
      field_simp
      ring
    linarith [mul_le_mul_of_nonneg_left hxs_ub (hp'0 s),
      mul_nonneg (sq_nonneg (p' s - 1 / 2)) (by positivity : (0 : ℝ) ≤ 2 / (3 * ((n : ℝ) + 1)))]

/-- `oligopolyTightnessOptFlow n` (`(1, 0, ..., 0)`) is a social optimum with social surplus `1`. -/
theorem oligopolyTightness_isSocialOptimum (n : ℕ) :
    IsSocialOptimum 1 1 (oligopolyTightnessLatency n) (oligopolyTightnessOptFlow n) ∧
      socialSurplus 1 (oligopolyTightnessLatency n) (oligopolyTightnessOptFlow n) = 1 :=
  isSocialOptimum_unit_zero (0 : Fin (n + 2)) (by simp [oligopolyTightnessLatency])
    fun i _ hu => (oligopolyTightness_smoothConvex n).latency_nonneg i hu

/-- Exact social surplus `5 / 6` at the Oligopoly Equilibrium of **Example 22.2** for every `n : ℕ`
([Ozdaglar and Srikant, Example 22.2, p. 584][OzdaglarSrikant2007]). -/
theorem oligopolyTightness_surplus_eq_five_sixths (n : ℕ) :
    socialSurplus 1 (oligopolyTightnessLatency n) (oligopolyTightnessFlow n) =
      (5 / 6) * socialSurplus 1 (oligopolyTightnessLatency n) (oligopolyTightnessOptFlow n) := by
  rw [(oligopolyTightness_isSocialOptimum n).2, mul_one]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hterm : ∀ i : Fin (n + 2),
      (1 - oligopolyTightnessLatency n i (oligopolyTightnessFlow n i)) *
        oligopolyTightnessFlow n i = if i = 0 then 2 / 3 else 1 / (6 * ((n : ℝ) + 1)) := fun i => by
    by_cases hi : i = 0
    · simp [oligopolyTightnessLatency, oligopolyTightnessFlow, hi]
    · simp only [oligopolyTightnessLatency, oligopolyTightnessFlow, hi, ↓reduceIte]
      field_simp
      ring
  simp only [socialSurplus, hterm, sum_fin_succ_ite]
  field_simp
  ring

end OligopolyTightnessFamily

end Cslib.GameTheory
