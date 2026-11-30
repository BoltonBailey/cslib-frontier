/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Mechanism.Bayesian
public import CslibFrontier.GameTheory.Mechanism.FirstPrice
public import CslibFrontier.GameTheory.Mechanism.LinearValuation
public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.EnvyFree
public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.VCG
public import CslibFrontier.GameTheory.Mechanism.VCG
import CslibFrontier.Foundations.MeasureTheory.Integral.IntervalPrimitive
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generalized first price (GFP) sponsored search auction

The unit-weight generalized first price (GFP) auction ("rank by bid, pay own bid per click") in
the static position-auction model with bidder-independent click-through rates `μ : Fin k → ℝ`
([LahaiePennockSaberiVohra2007], Chapter 28, §§28.2–28.3, pp. 702, 704–705, and Exercise 28.5,
p. 716).

## Full-information instability and Exercise 28.5

Under full information, bidders are ranked by bid (`IsAssortative b (alloc b)`) and each assigned
bidder `j` in slot `i` pays its own bid per click (`gfpSlotPrice μ b σ i = μ i * b (σ i)`),
receiving quasilinear utility `gfpUtility μ v b σ j = slotAlloc μ σ j * (v j - b j)`.
We formalize equilibrium on an arbitrary allowable bid set `S : Set ℝ` (`IsGFPEquilibriumOn`),
covering both continuous bids `Set.Ici 0` and discretized bid grids (Exercise 28.5, p. 716):

* **Non-truthfulness (§28.3.1, p. 704):** truthful bidding is not a GFP equilibrium whenever the
  unique top bidder has strictly positive value above all other values
  (`not_isGFPEquilibriumOn_truthful`).
* **Continuous pure-equilibrium non-existence (§28.3.2, p. 705):** for `k ≥ 2` strictly decreasing
  positive CTRs and *any* assortative tie-breaking rule `alloc`:
  - when `Fintype.card ι = k` and all values are strictly positive, **no** pure GFP equilibrium
    exists at all (without assuming no-overbidding: `not_exists_isGFPEquilibrium_of_card_eq`);
  - for general `n ≥ k`, whenever a threshold `c ≥ 0` separates at least two high-value bidders
    from at most `k` bidders above `c`, **no** no-overbidding (`∀ j, b j ≤ v j`) pure GFP
    equilibrium exists (`not_exists_isGFPEquilibrium_noOverbid`). When `n > k` and overbidding is
    permitted, an unassigned bidder's weakly dominated overbid can support a pure Nash equilibrium
    (checked in `CslibFrontierTests.GameTheory.SponsoredSearchFirstPrice`).
* **Discretized-grid pure-equilibrium non-existence (Exercise 28.5, p. 716):** on two slots and
  two bidders with `μ 0 > μ 1 > 0` and grid step `δ > 0` satisfying
  `2 * δ * μ 0 < (μ 0 - μ 1) * v j`, no pure GFP equilibrium exists on the discrete grid
  `{m * δ | m : ℕ}` under *any* assortative tie-breaking rule
  (`not_exists_isGFPEquilibriumOn_grid`).
* **Dynamic sawtooth instability and inefficiency (§28.3.2, p. 705):** on `μ = ![2, 1]`,
  `v = ![11, 9]`, and integer bids `ℕ` with smallest-index tie-breaking, alternating unique myopic
  best responses form a tie-free period-10 cycle (`sawtoothBid`) that never converges and assigns
  the top slot to the lower-value bidder (strictly suboptimal welfare `29 < 31`) in 4 of every 10
  periods (`sawtoothBid_periodic`, `sawtoothBid_strictBestResponse`, `sawtoothBid_inefficient`).

## Symmetric Bayes–Nash equilibrium, efficiency, and revenue equivalence

Modeling the deterministic tie-broken GFP auction as a single-parameter mechanism
`gfpMechanism μ : SingleParameter.Mechanism ι` (ranking bidders by `(b j, toDual j)` via `bidRank`,
specializing to `SingleParameter.FirstPrice.mechanism` when `k = 1` and `μ = ![1]`):

* For `n` i.i.d. bidders with common valuation distribution `ν` having a density positive on
  `(0, h)` (`HasValueDensity ν f h`), any strictly increasing symmetric strategy induces the
  Bernstein interim CTR polynomial `interimCtrPoly μ n (ν.real (Iic v))`
  (`interimAllocation_gfp_of_strictMonoOn`).
* Under weakly decreasing nonnegative CTRs with `0 < slotCtr μ 0` and a strict drop among the top
  `n` ranks (`k < n ∨ (2 ≤ k ∧ StrictAnti μ)` when `n ≥ 2`), the explicit bid function
  `gfpEquilibriumBid μ ν n` is continuous and strictly increasing on `[0, h]`, forms a pure
  symmetric Bayes–Nash equilibrium (`isBayesNash_gfpEquilibriumBid`, §28.3.2, p. 705), is unique
  among strictly increasing symmetric equilibria (`eq_gfpEquilibriumBid_of_isBayesNash`), implements
  the ex-post welfare-optimal assignment on `[0, h]^n` (`gfpEquilibriumBid_isOptimal`), and earns
  the exact same expected revenue as both the DSIC Myerson slot auction
  (`integral_sum_payment_gfpEquilibriumBid_eq_myerson`) and any welfare-maximizing VCG mechanism
  `Cslib.GameTheory.Mechanism.vcg f` (`integral_sum_payment_gfpEquilibriumBid_eq_vcg`).
* Truthful bidding is not a Bayes–Nash equilibrium when `n ≥ 2` and `0 < slotCtr μ 0`
  (`not_isBayesNash_gfp_id`).

No running-time claim is made.

## Main definitions

* `Cslib.GameTheory.SponsoredSearch.gfpSlotPrice`, `gfpUtility`, `IsGFPEquilibriumOn`:
  full-information GFP payments, quasilinear utility, and pure Nash equilibrium on a bid set `S`.
* `Cslib.GameTheory.SponsoredSearch.sawtoothBid`: explicit period-10 myopic best-response cycle.
* `Cslib.GameTheory.SponsoredSearch.slotCtr`, `bidRank`, `gfpAssign`, `gfpAllocation`,
  `gfpMechanism`: deterministic single-parameter multi-slot GFP mechanism.
* `Cslib.GameTheory.SponsoredSearch.interimCtrPoly`: Bernstein polynomial giving the interim
  expected CTR of a strictly increasing symmetric strategy.
* `Cslib.GameTheory.SponsoredSearch.gfpEquilibriumBid`: symmetric i.i.d. Bayes–Nash equilibrium
  bid function for multi-slot GFP.

## Main results

* `Cslib.GameTheory.SponsoredSearch.not_isGFPEquilibriumOn_truthful`: GFP is not truthful (§28.3.1).
* `Cslib.GameTheory.SponsoredSearch.not_exists_isGFPEquilibrium_of_card_eq`,
  `not_exists_isGFPEquilibrium_noOverbid`: non-existence of continuous pure GFP equilibria
  (§28.3.2, p. 705).
* `Cslib.GameTheory.SponsoredSearch.not_exists_isGFPEquilibriumOn_grid`: **Exercise 28.5**
  ([LahaiePennockSaberiVohra2007], p. 716), non-existence on discretized bid grids.
* `Cslib.GameTheory.SponsoredSearch.sawtoothBid_strictBestResponse`, `sawtoothBid_periodic`,
  `sawtoothBid_inefficient`: dynamic best-response cycling and allocative inefficiency (§28.3.2).
* `Cslib.GameTheory.SponsoredSearch.isBayesNash_gfpEquilibriumBid`,
  `eq_gfpEquilibriumBid_of_isBayesNash`, `gfpEquilibriumBid_isOptimal`: existence, uniqueness, and
  ex-post efficiency of the symmetric i.i.d. Bayes–Nash equilibrium (§28.3.2, p. 705).
* `Cslib.GameTheory.SponsoredSearch.integral_sum_payment_gfpEquilibriumBid_eq_myerson`,
  `integral_sum_payment_gfpEquilibriumBid_eq_vcg`: revenue equivalence of GFP in its symmetric BNE
  with Myerson's DSIC slot auction and with VCG (§28.3.2, p. 705).
* `Cslib.GameTheory.SponsoredSearch.not_isBayesNash_gfp_id`: truthful bidding is not a BNE.

## References

* [S. Lahaie, D. M. Pennock, A. Saberi, and R. V. Vohra, *Sponsored Search Auctions*, Ch. 28 in
  *Algorithmic Game Theory*][LahaiePennockSaberiVohra2007]
-/

open MeasureTheory Set

public section

namespace Cslib.GameTheory.SponsoredSearch

open Cslib.GameTheory.SingleParameter

/-! ### Full-information GFP model and pure-equilibrium non-existence -/

section FullInfo

variable {k : ℕ} {ι : Type*}

/-- Total expected payment per impression for slot `i : Fin k` under the generalized first price
(GFP) auction: bidder `σ i` pays its own bid per click ([LahaiePennockSaberiVohra2007], §28.2,
p. 702). -/
@[expose] def gfpSlotPrice (μ : Fin k → ℝ) (b : ι → ℝ) (σ : Fin k ↪ ι) (i : Fin k) : ℝ :=
  μ i * b (σ i)

/-- Quasilinear expected utility per impression of bidder `j` in the GFP auction with CTRs `μ`,
per-click values `v`, bids `b`, and assignment `σ`: `μ i * (v j - b j)` if `j` sits in slot `i`,
and `0` if `j` is unassigned. -/
@[expose] def gfpUtility [DecidableEq ι] (μ : Fin k → ℝ) (v b : ι → ℝ) (σ : Fin k ↪ ι) (j : ι) :
    ℝ :=
  slotAlloc μ σ j * (v j - b j)

/-- Quasilinear utility of the assigned bidder `σ i` under GFP. -/
@[simp]
theorem gfpUtility_apply_slot [DecidableEq ι] (μ : Fin k → ℝ) (v b : ι → ℝ) (σ : Fin k ↪ ι)
    (i : Fin k) :
    gfpUtility μ v b σ (σ i) = μ i * (v (σ i) - b (σ i)) := by
  simp only [gfpUtility, slotAlloc_apply_slot]

/-- An unassigned bidder receives utility `0` under GFP. -/
theorem gfpUtility_of_not_mem_range [DecidableEq ι] (μ : Fin k → ℝ) (v b : ι → ℝ) (σ : Fin k ↪ ι)
    {j : ι} (hj : j ∉ Set.range σ) :
    gfpUtility μ v b σ j = 0 := by
  simp only [gfpUtility, slotAlloc_of_not_mem_range μ σ hj, zero_mul]

/-- A bid profile `b : ι → ℝ` is a **pure-strategy full-information Nash equilibrium** of the GFP
auction on allowable bid set `S : Set ℝ` under tie-breaking rule `alloc : (ι → ℝ) → Fin k ↪ ι`
([LahaiePennockSaberiVohra2007], §28.3.2, p. 705; Exercise 28.5, p. 716) if every bid lies in `S`
and no bidder can strictly increase its utility by deviating to any `z ∈ S`. -/
structure IsGFPEquilibriumOn [DecidableEq ι] (S : Set ℝ) (alloc : (ι → ℝ) → Fin k ↪ ι)
    (μ : Fin k → ℝ) (v b : ι → ℝ) : Prop where
  /-- Every bid belongs to the allowable bid set `S`. -/
  mem_bids : ∀ j, b j ∈ S
  /-- No unilateral deviation to an allowable bid `z ∈ S` strictly increases utility. -/
  noDeviation : ∀ (j : ι) (z : ℝ), z ∈ S →
    gfpUtility μ v (Function.update b j z) (alloc (Function.update b j z)) j ≤
      gfpUtility μ v b (alloc b) j

/-- If bidder `x` strictly outbids every other bidder in `b'`, then every assortative assignment
places `x` in slot `0`. -/
private theorem eq_slot_zero_of_strict_max {b' : ι → ℝ} {σ' : Fin k ↪ ι}
    (hσ' : IsAssortative b' σ') (hk : 0 < k) {x : ι} (hmax : ∀ y, y ≠ x → b' y < b' x) :
    σ' ⟨0, hk⟩ = x := by
  by_contra hne
  by_cases hx : x ∈ Set.range σ'
  · obtain ⟨r, hr⟩ := hx
    have hle : b' (σ' r) ≤ b' (σ' ⟨0, hk⟩) := hσ'.antitone (Nat.zero_le r.val)
    rw [hr] at hle
    exact (hmax (σ' ⟨0, hk⟩) hne).not_ge hle
  · exact (hmax (σ' ⟨0, hk⟩) hne).not_ge (hσ'.unassigned_le ⟨0, hk⟩ x hx)

/-- Pigeonhole slot upper bound: if `σ'` is assortative for `b'` and at most `r` bidders other than
`x` bid at least `b' x`, then `x` cannot be placed strictly below slot `r` (nor left unassigned when
`r < k`). -/
private theorem exists_slot_le_of_card_gt_le [Fintype ι] [DecidableEq ι] {b' : ι → ℝ}
    {σ' : Fin k ↪ ι} (hσ' : IsAssortative b' σ') {x : ι} {r : Fin k}
    (hcard : (Finset.univ.filter fun y : ι => y ≠ x ∧ b' x ≤ b' y).card ≤ r.val) :
    ∃ s : Fin k, s ≤ r ∧ σ' s = x := by
  let H : Finset ι := Finset.univ.filter fun y : ι => y ≠ x ∧ b' x ≤ b' y
  have hH_le : H.card ≤ r.val := hcard
  by_cases hx : x ∈ Set.range σ'
  · obtain ⟨s, hs⟩ := hx
    refine ⟨s, ?_, hs⟩
    by_contra hgt
    have hrs : r.val < s.val := Nat.lt_of_not_le hgt
    let U : Finset ι := (Finset.Iio s).map σ'
    have hsub : U ⊆ H := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hy
      have hts : t < s := Finset.mem_Iio.mp ht
      have hle : b' (σ' s) ≤ b' (σ' t) := hσ'.antitone hts.le
      rw [hs] at hle
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun heq => hts.ne (σ'.injective (heq.trans hs.symm)), hle⟩
    have hUcard : s.val ≤ H.card := by
      simpa only [U, Finset.card_map, Fin.card_Iio] using Finset.card_le_card hsub
    omega
  · exfalso
    let U : Finset ι := Finset.univ.map σ'
    have hsub : U ⊆ H := by
      intro y hy
      obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => hx ⟨t, heq⟩,
        hσ'.unassigned_le t x hx⟩
    have hUcard : k ≤ H.card := by
      simpa only [U, Finset.card_map, Finset.card_fin] using Finset.card_le_card hsub
    have hrlt : r.val < k := r.isLt
    omega

/-- **Non-truthfulness of GFP** ([LahaiePennockSaberiVohra2007], §28.3.1, p. 704): when there is at
least one slot with positive CTR and a unique highest-value bidder with strictly positive value,
truthful bidding `b = v` is not a continuous-bid GFP equilibrium under any assortative tie-breaking
rule. -/
theorem not_isGFPEquilibriumOn_truthful [Finite ι] [DecidableEq ι]
    {alloc : (ι → ℝ) → Fin k ↪ ι} {μ : Fin k → ℝ} {v : ι → ℝ} (hk : 0 < k)
    (halloc : ∀ b, (∀ j, 0 ≤ b j) → IsAssortative b (alloc b))
    (hμ0 : 0 < μ ⟨0, hk⟩) (hv : ∀ j, 0 ≤ v j)
    {j₀ : ι} (hv0 : 0 < v j₀) (hstrict : ∀ j, j ≠ j₀ → v j < v j₀) :
    ¬ IsGFPEquilibriumOn (Set.Ici 0) alloc μ v v := by
  have := Fintype.ofFinite ι
  intro heq
  let m : ℝ := (Finset.univ.erase j₀).fold max 0 v
  have hm_nonneg : 0 ≤ m := (Finset.le_fold_max _).2 (Or.inl le_rfl)
  have hm_lt : m < v j₀ := by
    by_cases hne : (Finset.univ.erase j₀).Nonempty
    · obtain ⟨j, hjmem, hj⟩ := Finset.exists_mem_eq_sup' hne v
      have hm_le : m ≤ max 0 (v j) := by
        refine (Finset.fold_max_le (b := 0) (f := v) (s := Finset.univ.erase j₀)
          (c := max 0 (v j))).2 ⟨le_max_left _ _, fun y hy => ?_⟩
        exact (Finset.le_sup' v hy).trans (hj.symm ▸ le_max_right _ _)
      exact hm_le.trans_lt (max_lt hv0 (hstrict j (Finset.ne_of_mem_erase hjmem)))
    · have hemp : Finset.univ.erase j₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simpa only [m, hemp, Finset.fold_empty] using hv0
  let z : ℝ := (m + v j₀) / 2
  have hz_nonneg : 0 ≤ z := by dsimp only [z]; linarith
  have hz_gt : ∀ y, y ≠ j₀ → Function.update v j₀ z y < Function.update v j₀ z j₀ := fun y hy => by
    rw [Function.update_self, Function.update_of_ne hy]
    have hy_le : v y ≤ m :=
      (Finset.le_fold_max _).2 (Or.inr ⟨y, Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩, le_rfl⟩)
    dsimp only [z]; linarith
  have hdev := heq.noDeviation j₀ z hz_nonneg
  have hupd_nn : ∀ y, 0 ≤ Function.update v j₀ z y :=
    (Function.forall_update_iff v fun _ a => 0 ≤ a).2 ⟨hz_nonneg, fun y _ => hv y⟩
  have htop : alloc (Function.update v j₀ z) ⟨0, hk⟩ = j₀ :=
    eq_slot_zero_of_strict_max (halloc _ hupd_nn) hk hz_gt
  have hnew := gfpUtility_apply_slot μ v (Function.update v j₀ z)
    (alloc (Function.update v j₀ z)) ⟨0, hk⟩
  rw [htop, Function.update_self] at hnew
  have hold : gfpUtility μ v v (alloc v) j₀ = 0 := by
    simp only [gfpUtility, sub_self, mul_zero]
  rw [hnew, hold] at hdev
  have hpos : 0 < μ ⟨0, hk⟩ * (v j₀ - z) := mul_pos hμ0 (by dsimp only [z]; linarith)
  linarith

/-- Shared core of continuous pure-equilibrium non-existence for GFP: if every bidder's bid is at
most its value (and `≥ 0`), and a threshold `c ≥ 0` leaves at most `k` bidders with `c < v j` while
at least two bidders strictly prefer slot `0` at price `c` over slot `1` at price `0`, then no pure
GFP equilibrium exists under any assortative tie-breaking rule. -/
theorem not_exists_isGFPEquilibrium_noOverbid [Fintype ι] [DecidableEq ι]
    {alloc : (ι → ℝ) → Fin k ↪ ι} {μ : Fin k → ℝ} {v : ι → ℝ} (hk : 2 ≤ k)
    (halloc : ∀ b, (∀ j, 0 ≤ b j) → IsAssortative b (alloc b))
    (hμ : StrictAnti μ) (hμ_pos : ∀ i, 0 < μ i) (hv : ∀ j, 0 ≤ v j)
    {c : ℝ} (hc : 0 ≤ c)
    (hhi : 2 ≤ (Finset.univ.filter fun j : ι =>
      μ ⟨1, by omega⟩ * v j < μ ⟨0, by omega⟩ * (v j - c)).card)
    (hcap : (Finset.univ.filter fun j : ι => c < v j).card ≤ k) :
    ¬ ∃ b : ι → ℝ, (∀ j, b j ≤ v j) ∧ IsGFPEquilibriumOn (Set.Ici 0) alloc μ v b := by
  rintro ⟨b, hnoOver, heq⟩
  let σ : Fin k ↪ ι := alloc b
  have hσ : IsAssortative b σ := halloc b heq.mem_bids
  have hb_le_c : ∀ i : Fin k, b (σ i) ≤ c := by
    by_contra hnot
    push Not at hnot
    have hne : (Finset.univ.filter fun i : Fin k => c < b (σ i)).Nonempty :=
      let ⟨i, hi⟩ := hnot; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let r : Fin k := (Finset.univ.filter fun i : Fin k => c < b (σ i)).max' hne
    have hr_gt : c < b (σ r) := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have hr_max : ∀ i : Fin k, r < i → b (σ i) ≤ c := fun i hri => by
      by_contra hlt
      push Not at hlt
      exact (Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)).not_gt hri
    let z : ℝ := (c + b (σ r)) / 2
    have hz_gt : c < z := by dsimp only [z]; linarith
    have hz_lt : z < b (σ r) := by dsimp only [z]; linarith
    have hz_nn : 0 ≤ z := hc.trans hz_gt.le
    let b' : ι → ℝ := Function.update b (σ r) z
    have hb'_nn : ∀ j, 0 ≤ b' j :=
      (Function.forall_update_iff b fun _ a => 0 ≤ a).2 ⟨hz_nn, fun j _ => heq.mem_bids j⟩
    have hσ' : IsAssortative b' (alloc b') := halloc b' hb'_nn
    have hcard_le : (Finset.univ.filter fun y : ι => y ≠ σ r ∧ b' (σ r) ≤ b' y).card ≤ r.val := by
      have hsub : (Finset.univ.filter fun y : ι => y ≠ σ r ∧ b' (σ r) ≤ b' y) ⊆
          (Finset.Iio r).map σ := by
        intro y hy
        obtain ⟨-, hne_r, hge⟩ := Finset.mem_filter.mp hy
        rw [show b' (σ r) = z from Function.update_self _ _ _,
          show b' y = b y from Function.update_of_ne hne_r _ _] at hge
        have hby_gt : c < b y := hz_gt.trans_le hge
        by_cases hyr : y ∈ Set.range σ
        · obtain ⟨t, rfl⟩ := hyr
          refine Finset.mem_map.mpr ⟨t, Finset.mem_Iio.mpr ?_, rfl⟩
          rcases lt_trichotomy t r with hlt | rfl | hgt
          · exact hlt
          · exact absurd rfl hne_r
          · exact absurd hby_gt (hr_max t hgt).not_gt
        · exfalso
          have hsub_v : insert y (Finset.univ.map σ) ⊆ Finset.univ.filter fun u : ι => c < v u := by
            intro u hu
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
            rcases Finset.mem_insert.mp hu with huy | hu'
            · rw [huy]; exact hby_gt.trans_le (hnoOver y)
            · obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hu'
              exact (hby_gt.trans_le (hσ.unassigned_le t y hyr)).trans_le (hnoOver (σ t))
          have hynot : y ∉ Finset.univ.map σ := by
            intro hmem
            obtain ⟨t, -, ht⟩ := Finset.mem_map.mp hmem
            exact hyr ⟨t, ht⟩
          have hcard_gt := Finset.card_le_card hsub_v
          rw [Finset.card_insert_of_notMem hynot, Finset.card_map, Finset.card_fin] at hcard_gt
          omega
      simpa only [Finset.card_map, Fin.card_Iio] using Finset.card_le_card hsub
    obtain ⟨s, hsr, hs⟩ := exists_slot_le_of_card_gt_le hσ' hcard_le
    have hdev := heq.noDeviation (σ r) z hz_nn
    have hnew := gfpUtility_apply_slot μ v b' (alloc b') s
    rw [hs, show b' (σ r) = z from Function.update_self _ _ _] at hnew
    have hold : gfpUtility μ v b σ (σ r) = μ r * (v (σ r) - b (σ r)) :=
      gfpUtility_apply_slot μ v b σ r
    rw [show alloc b = σ from rfl, hold, show Function.update b (σ r) z = b' from rfl, hnew]
      at hdev
    have hμle : μ r ≤ μ s := hμ.antitone hsr
    have hdiff_nn : 0 ≤ v (σ r) - b (σ r) := sub_nonneg.mpr (hnoOver (σ r))
    have hstrict : μ r * (v (σ r) - b (σ r)) < μ s * (v (σ r) - z) :=
      calc μ r * (v (σ r) - b (σ r))
          < μ r * (v (σ r) - z) := mul_lt_mul_of_pos_left (by linarith) (hμ_pos r)
        _ ≤ μ s * (v (σ r) - z) := mul_le_mul_of_nonneg_right hμle (by linarith)
    linarith
  have hb_all_le : ∀ j : ι, b j ≤ c := fun j => by
    by_cases hj : j ∈ Set.range σ
    · obtain ⟨i, rfl⟩ := hj; exact hb_le_c i
    · exact (hσ.unassigned_le ⟨0, by omega⟩ j hj).trans (hb_le_c ⟨0, by omega⟩)
  let Hi : Finset ι := Finset.univ.filter fun j : ι =>
    μ ⟨1, by omega⟩ * v j < μ ⟨0, by omega⟩ * (v j - c)
  have hHi_ge : 2 ≤ Hi.card := hhi
  have hne_er : (Hi.erase (σ ⟨0, by omega⟩)).Nonempty := by
    have hcard : 1 ≤ (Hi.erase (σ ⟨0, by omega⟩)).card := by
      have := Finset.pred_card_le_card_erase (s := Hi) (a := σ ⟨0, by omega⟩)
      omega
    exact Finset.card_pos.mp hcard
  obtain ⟨j, hj⟩ := hne_er
  have hjne : j ≠ σ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hj
  have hjhi : μ ⟨1, by omega⟩ * v j < μ ⟨0, by omega⟩ * (v j - c) :=
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
  have hμ0 : 0 < μ ⟨0, by omega⟩ := hμ_pos ⟨0, by omega⟩
  set z : ℝ :=
    c + (μ ⟨0, by omega⟩ * (v j - c) - μ ⟨1, by omega⟩ * v j) / (2 * μ ⟨0, by omega⟩)
  have hz_gt : c < z := by
    have hnum : 0 < μ ⟨0, by omega⟩ * (v j - c) - μ ⟨1, by omega⟩ * v j := by linarith
    have hden : 0 < 2 * μ ⟨0, by omega⟩ := by positivity
    linarith [div_pos hnum hden]
  have hz_nn : 0 ≤ z := hc.trans hz_gt.le
  let b' : ι → ℝ := Function.update b j z
  have hb'_nn : ∀ y, 0 ≤ b' y :=
    (Function.forall_update_iff b fun _ a => 0 ≤ a).2 ⟨hz_nn, fun y _ => heq.mem_bids y⟩
  have htop : alloc b' ⟨0, by omega⟩ = j :=
    eq_slot_zero_of_strict_max (halloc b' hb'_nn) (by omega) fun y hy => by
      rw [show b' j = z from Function.update_self _ _ _,
        show b' y = b y from Function.update_of_ne hy _ _]
      exact (hb_all_le y).trans_lt hz_gt
  have hnew : gfpUtility μ v b' (alloc b') j =
      (μ ⟨0, by omega⟩ * (v j - c) + μ ⟨1, by omega⟩ * v j) / 2 := by
    have h := gfpUtility_apply_slot μ v b' (alloc b') ⟨0, by omega⟩
    rw [htop, show b' j = z from Function.update_self _ _ _] at h
    rw [h]
    dsimp only [z]
    field_simp [hμ0.ne']
    ring
  have hold_le : gfpUtility μ v b σ j ≤ μ ⟨1, by omega⟩ * v j := by
    by_cases hjr : j ∈ Set.range σ
    · obtain ⟨s, rfl⟩ := hjr
      have hs1 : (⟨1, by omega⟩ : Fin k) ≤ s := by
        have hne0 : s ≠ ⟨0, by omega⟩ := fun h => hjne (congrArg σ h)
        exact Fin.le_def.mpr (by have := Fin.val_ne_of_ne hne0; dsimp at this ⊢; omega)
      have hbs_nn : 0 ≤ b (σ s) := heq.mem_bids (σ s)
      rw [gfpUtility_apply_slot]
      calc μ s * (v (σ s) - b (σ s))
          ≤ μ s * v (σ s) := mul_le_mul_of_nonneg_left (by linarith) (hμ_pos s).le
        _ ≤ μ ⟨1, by omega⟩ * v (σ s) := mul_le_mul_of_nonneg_right (hμ.antitone hs1) (hv (σ s))
    · rw [gfpUtility_of_not_mem_range μ v b σ hjr]
      exact mul_nonneg (hμ_pos ⟨1, by omega⟩).le (hv j)
  have hdev := heq.noDeviation j z hz_nn
  rw [show alloc b = σ from rfl, show Function.update b j z = b' from rfl, hnew] at hdev
  linarith

/-- **Continuous GFP pure-equilibrium non-existence (`n = k ≥ 2`, no overbidding restriction)**
([LahaiePennockSaberiVohra2007], §28.3.2, p. 705): with `k ≥ 2` slots, `k` bidders having strictly
positive values, and strictly decreasing positive CTRs, the continuous-bid GFP auction admits no
pure-strategy full-information Nash equilibrium under any assortative tie-breaking rule (even when
overbidding is allowed). -/
theorem not_exists_isGFPEquilibrium_of_card_eq [Fintype ι] [DecidableEq ι]
    {alloc : (ι → ℝ) → Fin k ↪ ι} {μ : Fin k → ℝ} {v : ι → ℝ} (hk : 2 ≤ k)
    (hcard : Fintype.card ι = k)
    (halloc : ∀ b, (∀ j, 0 ≤ b j) → IsAssortative b (alloc b))
    (hμ : StrictAnti μ) (hμ_pos : ∀ i, 0 < μ i) (hv : ∀ j, 0 < v j) :
    ¬ ∃ b : ι → ℝ, IsGFPEquilibriumOn (Set.Ici 0) alloc μ v b := by
  rintro ⟨b, heq⟩
  have hnoOver : ∀ j : ι, b j ≤ v j := fun j => by
    by_contra hgt
    push Not at hgt
    have hsurj : Function.Surjective (alloc b) :=
      (Finite.injective_iff_surjective_of_equiv (Fintype.equivFinOfCardEq hcard).symm).mp
        (alloc b).injective
    obtain ⟨i, hi⟩ := hsurj j
    have hsurj' : Function.Surjective (alloc (Function.update b j 0)) :=
      (Finite.injective_iff_surjective_of_equiv (Fintype.equivFinOfCardEq hcard).symm).mp
        (alloc (Function.update b j 0)).injective
    obtain ⟨s, hs⟩ := hsurj' j
    have hdev := heq.noDeviation j 0 le_rfl
    have hold := gfpUtility_apply_slot μ v b (alloc b) i
    rw [hi] at hold
    have hnew := gfpUtility_apply_slot μ v (Function.update b j 0)
      (alloc (Function.update b j 0)) s
    rw [hs, Function.update_self, sub_zero] at hnew
    rw [hold, hnew] at hdev
    have hneg : μ i * (v j - b j) < 0 := mul_neg_of_pos_of_neg (hμ_pos i) (by linarith)
    have hpos : 0 < μ s * v j := mul_pos (hμ_pos s) (hv j)
    linarith
  have hhi : 2 ≤ (Finset.univ.filter fun j : ι =>
      μ ⟨1, by omega⟩ * v j < μ ⟨0, by omega⟩ * (v j - 0)).card := by
    have hall : (Finset.univ.filter fun j : ι =>
        μ ⟨1, by omega⟩ * v j < μ ⟨0, by omega⟩ * (v j - 0)) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sub_zero]
      exact mul_lt_mul_of_pos_right (hμ (by simp [Fin.lt_def])) (hv j)
    rw [hall, Finset.card_univ, hcard]
    exact hk
  have hcap : (Finset.univ.filter fun j : ι => (0 : ℝ) < v j).card ≤ k := by
    calc (Finset.univ.filter fun j : ι => (0 : ℝ) < v j).card
        ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = k := by rw [Finset.card_univ, hcard]
  exact not_exists_isGFPEquilibrium_noOverbid hk halloc hμ hμ_pos (fun j => (hv j).le)
    le_rfl hhi hcap ⟨b, hnoOver, heq⟩

/-- **Exercise 28.5** ([LahaiePennockSaberiVohra2007], p. 716): non-existence of pure-strategy
full-information GFP equilibrium on a **discretized bid grid** `{m * δ | m : ℕ}` (`δ > 0`).
For two slots (`μ 0 > μ 1 > 0`) and two bidders whose values satisfy
`2 * δ * μ 0 < (μ 0 - μ 1) * v j`, no pure GFP equilibrium exists under *any* assortative
tie-breaking rule (even allowing overbidding). -/
theorem not_exists_isGFPEquilibriumOn_grid [Fintype ι] [DecidableEq ι]
    {alloc : (ι → ℝ) → Fin 2 ↪ ι} {μ : Fin 2 → ℝ} {v : ι → ℝ} {δ : ℝ}
    (hcard : Fintype.card ι = 2)
    (halloc : ∀ b, (∀ j, b j ∈ (fun m : ℕ => (m : ℝ) * δ) '' Set.univ) → IsAssortative b (alloc b))
    (hμ : μ 1 < μ 0) (hμ1 : 0 < μ 1) (hδ : 0 < δ)
    (hv : ∀ j, 2 * δ * μ 0 < (μ 0 - μ 1) * v j) :
    ¬ ∃ b : ι → ℝ, IsGFPEquilibriumOn ((fun m : ℕ => (m : ℝ) * δ) '' Set.univ) alloc μ v b := by
  rintro ⟨b, heq⟩
  let S : Set ℝ := (fun m : ℕ => (m : ℝ) * δ) '' Set.univ
  have hμ0 : 0 < μ 0 := hμ1.trans hμ
  have hv_pos : ∀ j, 0 < v j := fun j => by nlinarith [hv j]
  have hmem_nat (m : ℕ) : (m : ℝ) * δ ∈ S := ⟨m, trivial, rfl⟩
  let σ : Fin 2 ↪ ι := alloc b
  have hσ : IsAssortative b σ := halloc b heq.mem_bids
  let i₀ : ι := σ 0
  let i₁ : ι := σ 1
  have hne01 : i₀ ≠ i₁ := σ.injective.ne (by decide)
  obtain ⟨m₀, -, hm₀⟩ := heq.mem_bids i₀
  obtain ⟨m₁, -, hm₁⟩ := heq.mem_bids i₁
  have hsurj (τ : Fin 2 ↪ ι) : Function.Surjective τ :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivFinOfCardEq hcard).symm).mp τ.injective
  have hall_two (y : ι) : y = i₀ ∨ y = i₁ := by
    obtain ⟨r, rfl⟩ := hsurj σ y
    fin_cases r <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hupd_mem (j : ι) (m : ℕ) : ∀ y, Function.update b j ((m : ℝ) * δ) y ∈ S :=
    (Function.forall_update_iff b fun _ a => a ∈ S).2 ⟨hmem_nat m, fun y _ => heq.mem_bids y⟩
  -- Step 1: slot 1's bidder `i₁` must bid `0` (`m₁ = 0`).
  have hm₁_zero : m₁ = 0 := by
    by_contra hm₁_ne
    have hm₁_pos : 0 < (m₁ : ℝ) * δ := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm₁_ne)) hδ
    have hdev := heq.noDeviation i₁ ((0 : ℕ) * δ) (hmem_nat 0)
    obtain ⟨s, hs⟩ := hsurj (alloc (Function.update b i₁ ((0 : ℕ) * δ))) i₁
    have hnew := gfpUtility_apply_slot μ v (Function.update b i₁ ((0 : ℕ) * δ))
      (alloc (Function.update b i₁ ((0 : ℕ) * δ))) s
    rw [hs, Function.update_self] at hnew
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hnew hdev
    have hold : gfpUtility μ v b σ i₁ = μ 1 * (v i₁ - (m₁ : ℝ) * δ) := by
      rw [show i₁ = σ 1 from rfl, gfpUtility_apply_slot, ← hm₁]
    rw [show alloc b = σ from rfl, hold, hnew] at hdev
    have hμs : μ 1 ≤ μ s := by fin_cases s <;> [exact hμ.le; exact le_rfl]
    nlinarith [hv_pos i₁]
  have hb₁ : b i₁ = 0 := by simpa only [hm₁_zero, Nat.cast_zero, zero_mul] using hm₁.symm
  -- Step 2: slot 0's bidder `i₀` must bid at most `δ` (`m₀ ≤ 1`).
  have hm₀_le : m₀ ≤ 1 := by
    by_contra hm₀_gt
    have hm₀_ge : 2 ≤ m₀ := by omega
    have hdev := heq.noDeviation i₀ ((1 : ℕ) * δ) (hmem_nat 1)
    let b' := Function.update b i₀ ((1 : ℕ) * δ)
    have htop : alloc b' 0 = i₀ :=
      eq_slot_zero_of_strict_max (halloc b' (hupd_mem i₀ 1)) (by omega) fun y hy => by
        rcases hall_two y with rfl | rfl
        · exact absurd rfl hy
        · rw [show b' i₀ = (1 : ℕ) * δ from Function.update_self _ _ _,
            show b' i₁ = b i₁ from Function.update_of_ne hy _ _, hb₁]
          simpa only [Nat.cast_one, one_mul] using hδ
    have hnew := gfpUtility_apply_slot μ v b' (alloc b') 0
    rw [htop, show b' i₀ = (1 : ℕ) * δ from Function.update_self _ _ _] at hnew
    simp only [Nat.cast_one, one_mul] at hnew
    have hold : gfpUtility μ v b σ i₀ = μ 0 * (v i₀ - (m₀ : ℝ) * δ) := by
      rw [show i₀ = σ 0 from rfl, gfpUtility_apply_slot, ← hm₀]
    rw [show alloc b = σ from rfl, show Function.update b i₀ ((1 : ℕ) * δ) = b' from rfl,
      hold, hnew] at hdev
    have hcast : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge
    have hμ0δ : 0 < μ 0 * δ := mul_pos hμ0 hδ
    nlinarith [hcast, hμ0δ]
  -- Step 3: bidder `i₁` strictly improves by bidding `(m₀ + 1) * δ ≤ 2 * δ` to take slot `0`.
  have hdev := heq.noDeviation i₁ (((m₀ + 1 : ℕ) : ℝ) * δ) (hmem_nat (m₀ + 1))
  let b' := Function.update b i₁ (((m₀ + 1 : ℕ) : ℝ) * δ)
  have htop : alloc b' 0 = i₁ :=
    eq_slot_zero_of_strict_max (halloc b' (hupd_mem i₁ (m₀ + 1))) (by omega) fun y hy => by
      rcases hall_two y with rfl | rfl
      · rw [show b' i₁ = ((m₀ + 1 : ℕ) : ℝ) * δ from Function.update_self _ _ _,
          show b' i₀ = b i₀ from Function.update_of_ne hy _ _, ← hm₀]
        push_cast; nlinarith
      · exact absurd rfl hy
  have hnew := gfpUtility_apply_slot μ v b' (alloc b') 0
  rw [htop, show b' i₁ = ((m₀ + 1 : ℕ) : ℝ) * δ from Function.update_self _ _ _] at hnew
  have hold : gfpUtility μ v b σ i₁ = μ 1 * v i₁ := by
    rw [show i₁ = σ 1 from rfl, gfpUtility_apply_slot, hb₁, sub_zero]
  rw [show alloc b = σ from rfl, show Function.update b i₁ (((m₀ + 1 : ℕ) : ℝ) * δ) = b' from rfl,
    hold, hnew] at hdev
  have hm₀_cast : ((m₀ + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.succ_le_succ hm₀_le
  have hμ0δ : 0 < μ 0 * δ := mul_pos hμ0 hδ
  nlinarith [hv i₁, hm₀_cast, hμ0δ]

end FullInfo

/-! ### Deterministic ranking, single-parameter GFP mechanism, and dynamic sawtooth cycling -/

section DeterministicMechanism

variable {k : ℕ} {ι : Type*}

/-- Click-through rate of rank `r : ℕ`: `μ ⟨r, h⟩` if `r < k` and `0` otherwise. -/
@[expose] def slotCtr (μ : Fin k → ℝ) (r : ℕ) : ℝ :=
  if h : r < k then μ ⟨r, h⟩ else 0

theorem slotCtr_antitone {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i) :
    Antitone (slotCtr μ) := by
  intro a b hab
  unfold slotCtr
  split_ifs with hb ha ha
  · exact hμ (Fin.le_def.mpr hab)
  · omega
  · exact hμ_nn ⟨a, ha⟩
  · exact le_rfl

theorem slotCtr_nonneg {μ : Fin k → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (r : ℕ) : 0 ≤ slotCtr μ r := by
  unfold slotCtr
  split_ifs with h
  · exact hμ_nn ⟨r, h⟩
  · exact le_rfl

open Classical in
/-- Number of bidders strictly beating `i` under bid profile `b`, breaking ties in favor of the
smaller bidder index (`j` beats `i` iff `b i < b j ∨ (b j = b i ∧ j < i)`). -/
@[expose] noncomputable def bidRank [Fintype ι] [LinearOrder ι] (b : ι → ℝ) (i : ι) : ℕ :=
  (Finset.univ.filter fun j : ι => b i < b j ∨ (b j = b i ∧ j < i)).card

private theorem bidBeat_trans [LinearOrder ι] {b : ι → ℝ} {x y z : ι}
    (hxy : b y < b x ∨ (b x = b y ∧ x < y)) (hyz : b z < b y ∨ (b y = b z ∧ y < z)) :
    b z < b x ∨ (b x = b z ∧ x < z) := by
  rcases hxy with h1 | ⟨h1, h2⟩ <;> rcases hyz with h3 | ⟨h3, h4⟩
  · exact Or.inl (h3.trans h1)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1.symm ▸ h3)
  · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩

private theorem bidBeat_irrefl [LinearOrder ι] (b : ι → ℝ) (x : ι) :
    ¬ (b x < b x ∨ (b x = b x ∧ x < x)) := by
  simp

private theorem bidBeat_total [LinearOrder ι] (b : ι → ℝ) {x y : ι} (hne : x ≠ y) :
    (b y < b x ∨ (b x = b y ∧ x < y)) ∨ (b x < b y ∨ (b y = b x ∧ y < x)) := by
  rcases lt_trichotomy (b x) (b y) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact Or.inl (Or.inr ⟨heq, hxy⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hyx⟩)
  · exact Or.inl (Or.inl hgt)

theorem bidRank_lt_card [Fintype ι] [LinearOrder ι] (b : ι → ℝ) (i : ι) :
    bidRank b i < Fintype.card ι := by
  open Classical in
  have hsub : (Finset.univ.filter fun j : ι => b i < b j ∨ (b j = b i ∧ j < i)) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => by
      have hmem : i ∈ Finset.univ.filter fun j : ι => b i < b j ∨ (b j = b i ∧ j < i) :=
        heq.symm ▸ Finset.mem_univ i
      exact bidBeat_irrefl b i (Finset.mem_filter.mp hmem).2⟩
  simpa only [bidRank, Finset.card_univ] using Finset.card_lt_card hsub

private theorem bidRank_lt_of_beat [Fintype ι] [LinearOrder ι] {b : ι → ℝ} {x y : ι}
    (hxy : b y < b x ∨ (b x = b y ∧ x < y)) : bidRank b x < bidRank b y := by
  open Classical in
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun heq => ?_⟩)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
      bidBeat_trans (Finset.mem_filter.mp hz).2 hxy⟩
  · have hxmem : x ∈ Finset.univ.filter fun j : ι => b x < b j ∨ (b j = b x ∧ j < x) :=
      heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩
    exact bidBeat_irrefl b x (Finset.mem_filter.mp hxmem).2

theorem bidRank_injective [Fintype ι] [LinearOrder ι] (b : ι → ℝ) :
    Function.Injective (bidRank b) := by
  intro x y hxy
  by_contra hne
  rcases bidBeat_total b hne with h | h
  · exact (bidRank_lt_of_beat h).ne hxy
  · exact (bidRank_lt_of_beat h).ne' hxy

/-- The canonical rank bijection `ι ≃ Fin (Fintype.card ι)` sorting bidders by decreasing bid,
breaking ties toward smaller indices. -/
noncomputable def bidRankEquiv [Fintype ι] [LinearOrder ι] (b : ι → ℝ) :
    ι ≃ Fin (Fintype.card ι) :=
  Equiv.ofBijective (fun i => ⟨bidRank b i, bidRank_lt_card b i⟩) <|
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => bidRank_injective b (congrArg Fin.val h), (Fintype.card_fin _).symm⟩

@[simp]
theorem bidRankEquiv_apply_val [Fintype ι] [LinearOrder ι] (b : ι → ℝ) (i : ι) :
    (bidRankEquiv b i).val = bidRank b i := by
  simp only [bidRankEquiv, Equiv.ofBijective_apply]

/-- Canonical deterministic assortative slot assignment `Fin k ↪ ι` induced by `bidRankEquiv`
(breaking ties in favor of smaller bidder indices). -/
noncomputable def gfpAssign [Fintype ι] [LinearOrder ι] (hk : k ≤ Fintype.card ι) (b : ι → ℝ) :
    Fin k ↪ ι :=
  (Fin.castLEEmb hk).trans (bidRankEquiv b).symm.toEmbedding

@[simp]
theorem bidRank_gfpAssign [Fintype ι] [LinearOrder ι] (hk : k ≤ Fintype.card ι) (b : ι → ℝ)
    (i : Fin k) : bidRank b (gfpAssign hk b i) = i.val := by
  have h := (bidRankEquiv b).apply_symm_apply (Fin.castLE hk i)
  simpa only [gfpAssign, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Fin.castLEEmb_apply, bidRankEquiv_apply_val, Fin.val_castLE] using congrArg Fin.val h

theorem gfpAssign_eq_iff [Fintype ι] [LinearOrder ι] (hk : k ≤ Fintype.card ι) (b : ι → ℝ)
    (i : Fin k) (j : ι) : gfpAssign hk b i = j ↔ bidRank b j = i.val := by
  constructor
  · rintro rfl; exact bidRank_gfpAssign hk b i
  · intro h
    apply bidRank_injective b
    rw [bidRank_gfpAssign hk b i, h]

/-- `gfpAssign` is always an assortative assignment for `b`. -/
theorem isAssortative_gfpAssign [Fintype ι] [LinearOrder ι] (hk : k ≤ Fintype.card ι)
    (b : ι → ℝ) : IsAssortative b (gfpAssign hk b) := by
  refine ⟨fun r s hrs => ?_, fun i j hj => ?_⟩
  · change b (gfpAssign hk b s) ≤ b (gfpAssign hk b r)
    by_contra hlt
    push Not at hlt
    have hrank := bidRank_lt_of_beat (b := b) (Or.inl hlt)
    rw [bidRank_gfpAssign, bidRank_gfpAssign] at hrank
    exact hrs.not_gt hrank
  · by_contra hlt
    push Not at hlt
    have hrank := bidRank_lt_of_beat (b := b) (Or.inl hlt)
    rw [bidRank_gfpAssign] at hrank
    exact hj ⟨⟨bidRank b j, hrank.trans i.isLt⟩, (gfpAssign_eq_iff hk b _ j).2 rfl⟩

/-- Applying a function that is strictly increasing on a set containing all bids preserves every
bidder's rank. -/
theorem bidRank_comp_strictMonoOn [Fintype ι] [LinearOrder ι] {φ : ℝ → ℝ} {s : Set ℝ}
    (hφ : StrictMonoOn φ s) {b : ι → ℝ} (hb : ∀ j, b j ∈ s) (i : ι) :
    bidRank (fun j => φ (b j)) i = bidRank b i := by
  open Classical in
  simp only [bidRank]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hφ.lt_iff_lt (hb i) (hb j), hφ.injOn.eq_iff (hb j) (hb i)]

theorem bidRank_eq_zero_iff_wins [Fintype ι] [LinearOrder ι] (b : ι → ℝ) (i : ι) :
    bidRank b i = 0 ↔ SingleParameter.Vickrey.Wins b i := by
  open Classical in
  simp only [bidRank, Finset.card_eq_zero, Finset.filter_eq_empty_iff, SingleParameter.Vickrey.Wins]
  constructor
  · intro h j hji
    have hj : ¬ (b i < b j ∨ b j = b i ∧ j < i) := h (Finset.mem_univ j)
    push Not at hj
    exact ⟨hj.1, fun hlt => lt_of_le_of_ne hj.1 fun heq => (hj.2 heq).not_gt hlt⟩
  · intro h j _
    rcases eq_or_ne j i with rfl | hji
    · exact bidBeat_irrefl b j
    · rintro (hlt | ⟨heq, hlt⟩)
      · exact hlt.not_ge (h j hji).1
      · exact ((h j hji).2 hlt).ne heq

/-- Multi-slot GFP allocation rule in single-parameter form: bidder `i` receives the CTR of its
bid rank `slotCtr μ (bidRank b i)`. -/
@[expose] noncomputable def gfpAllocation [Fintype ι] [LinearOrder ι] (μ : Fin k → ℝ)
    (b : ι → ℝ) (i : ι) : ℝ :=
  slotCtr μ (bidRank b i)

/-- The **generalized first price (GFP) sponsored search auction** as a single-parameter mechanism
([LahaiePennockSaberiVohra2007], §28.2, p. 702): bidders are ranked by bid (ties broken toward
smaller indices) and each bidder pays its own bid per click (`b i * gfpAllocation μ b i`). -/
@[expose] noncomputable def gfpMechanism [Fintype ι] [LinearOrder ι] (μ : Fin k → ℝ) :
    SingleParameter.Mechanism ι where
  allocation := gfpAllocation μ
  payment b i := b i * gfpAllocation μ b i

theorem gfpAllocation_eq_slotAlloc [Fintype ι] [LinearOrder ι] (hk : k ≤ Fintype.card ι)
    (μ : Fin k → ℝ) (b : ι → ℝ) (i : ι) :
    gfpAllocation μ b i = slotAlloc μ (gfpAssign hk b) i := by
  unfold gfpAllocation slotCtr
  split_ifs with h
  · have heq : gfpAssign hk b ⟨bidRank b i, h⟩ = i := (gfpAssign_eq_iff hk b _ i).2 rfl
    have hslot := slotAlloc_apply_slot μ (gfpAssign hk b) ⟨bidRank b i, h⟩
    rw [heq] at hslot
    exact hslot.symm
  · symm
    refine slotAlloc_of_not_mem_range μ (gfpAssign hk b) ?_
    rintro ⟨r, hr⟩
    have := (gfpAssign_eq_iff hk b r i).1 hr
    omega

/-- For an assigned bidder `gfpAssign hk b i`, the payment charged by `gfpMechanism μ` equals
`gfpSlotPrice μ b (gfpAssign hk b) i`. -/
theorem gfpMechanism_payment_gfpAssign [Fintype ι] [LinearOrder ι] (hk : k ≤ Fintype.card ι)
    (μ : Fin k → ℝ) (b : ι → ℝ) (i : Fin k) :
    (gfpMechanism μ).payment b (gfpAssign hk b i) = gfpSlotPrice μ b (gfpAssign hk b) i := by
  simp only [gfpMechanism, gfpAllocation_eq_slotAlloc hk, slotAlloc_apply_slot, gfpSlotPrice,
    mul_comm]

/-- With a single slot of CTR `1`, `gfpMechanism ![1]` coincides with the standard single-item
first-price auction `SingleParameter.FirstPrice.mechanism`. -/
theorem gfpMechanism_one_eq_firstPrice [Fintype ι] [LinearOrder ι] :
    gfpMechanism (ι := ι) (![1] : Fin 1 → ℝ) = SingleParameter.FirstPrice.mechanism := by
  have halloc : gfpAllocation (ι := ι) (![1] : Fin 1 → ℝ) = SingleParameter.Vickrey.allocation := by
    funext b i
    simp only [gfpAllocation, slotCtr, SingleParameter.Vickrey.allocation]
    split_ifs with h1 h2 h2
    · simp only [Fin.eq_zero ⟨bidRank b i, h1⟩, Matrix.cons_val_zero]
    · exact absurd ((bidRank_eq_zero_iff_wins b i).1 (by omega)) h2
    · exact absurd (show bidRank b i < 1 by rw [(bidRank_eq_zero_iff_wins b i).2 h2]; decide) h1
    · rfl
  simp only [gfpMechanism, SingleParameter.FirstPrice.mechanism, halloc]

/-- Raising a bidder's own bid weakly lowers its rank (giving it a weakly better slot). -/
theorem bidRank_update_antitone [Fintype ι] [LinearOrder ι] (b : ι → ℝ) (i : ι) :
    Antitone (fun z => bidRank (Function.update b i z) i) := by
  intro z₁ z₂ hle
  open Classical in
  refine Finset.card_le_card fun j hj => ?_
  have hj' := (Finset.mem_filter.mp hj).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · exact (bidBeat_irrefl _ _ hj').elim
  · rw [Function.update_self, Function.update_of_ne hji] at hj' ⊢
    rcases hj' with hlt | ⟨heq, hji_lt⟩
    · exact Or.inl (hle.trans_lt hlt)
    · rcases hle.eq_or_lt with rfl | hlt
      · exact Or.inr ⟨heq, hji_lt⟩
      · exact Or.inl (heq.symm ▸ hlt)

/-- Under weakly decreasing nonnegative CTRs, `gfpAllocation μ` is a monotone allocation rule. -/
theorem isMonotone_gfpAllocation [Fintype ι] [LinearOrder ι] {μ : Fin k → ℝ}
    (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i) :
    SingleParameter.IsMonotone (gfpAllocation (ι := ι) μ) := fun i b _ _ _ _ _ hle =>
  slotCtr_antitone hμ hμ_nn (bidRank_update_antitone b i hle)

/-- `gfpAllocation μ · i` is measurable as a function of the bid profile. -/
theorem measurable_gfpAllocation [Fintype ι] [LinearOrder ι] (μ : Fin k → ℝ) (i : ι) :
    Measurable (fun b : ι → ℝ => gfpAllocation μ b i) := by
  have hrank : Measurable (fun b : ι → ℝ => bidRank b i) := by
    have heq : (fun b : ι → ℝ => bidRank b i) = fun b =>
        ∑ j : ι, if b i < b j ∨ (b j = b i ∧ j < i) then (1 : ℕ) else 0 := by
      funext b
      open Classical in
      simp only [bidRank, Finset.sum_boole, Nat.cast_id]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ => ?_
    have hset : MeasurableSet {b : ι → ℝ | b i < b j ∨ (b j = b i ∧ j < i)} :=
      (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).union
        ((measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter
          (MeasurableSet.const (j < i)))
    exact Measurable.ite hset measurable_const measurable_const
  exact (measurable_of_countable (slotCtr μ)).comp hrank

/-- Under GFP, the interim payment at bid `z` is `z` times the interim expected CTR at `z`. -/
theorem gfp_interimPayment_eq [Fintype ι] [LinearOrder ι] (μ : Fin k → ℝ)
    (ν : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (z : ℝ) :
    (gfpMechanism μ).interimPayment ν β i z = z * (gfpMechanism μ).interimAllocation ν β i z := by
  simp only [Mechanism.interimPayment, Mechanism.interimAllocation, gfpMechanism,
    Function.update_self]
  exact integral_const_mul z _

/-! ### Dynamic sawtooth best-response cycling and inefficiency (§28.3.2, p. 705) -/

section Sawtooth

private def sawtoothCtr : Fin 2 → ℝ := ![2, 1]
private def sawtoothVal : Fin 2 → ℝ := ![11, 9]

/-- Explicit period-10 sequence of integer bid profiles generated by alternating myopic best
responses in the 2-slot, 2-bidder GFP auction with `μ = ![2, 1]` and `v = ![11, 9]` under
smallest-index tie-breaking (`0 < 1`):
`(0,0) → (0,1) → (1,1) → (1,2) → (2,2) → (2,3) → (3,3) → (3,4) → (4,4) → (4,0) → (0,0)`. -/
@[expose] def sawtoothBid (t : ℕ) : Fin 2 → ℕ :=
  match t % 10 with
  | 0 => ![0, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 1]
  | 3 => ![1, 2]
  | 4 => ![2, 2]
  | 5 => ![2, 3]
  | 6 => ![3, 3]
  | 7 => ![3, 4]
  | 8 => ![4, 4]
  | _ => ![4, 0]

/-- `sawtoothBid` is periodic with period `10` (and never reaches a fixed point). -/
theorem sawtoothBid_periodic (t : ℕ) : sawtoothBid (t + 10) = sawtoothBid t := by
  simp only [sawtoothBid, Nat.add_mod_right]

private theorem gfpAssign_fin2_eval (a b : ℝ) :
    (b ≤ a → gfpAssign (ι := Fin 2) (by decide) ![a, b] = Function.Embedding.refl (Fin 2)) ∧
    (a < b → gfpAssign (ι := Fin 2) (by decide) ![a, b] =
      (Equiv.swap (0 : Fin 2) 1).toEmbedding) := by
  constructor
  · intro hba
    have h0 : bidRank (![a, b] : Fin 2 → ℝ) 0 = 0 := by
      rw [bidRank_eq_zero_iff_wins]
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · exact ⟨hba, fun h => absurd h (by decide)⟩
    have h1 : bidRank (![a, b] : Fin 2 → ℝ) 1 = 1 := by
      have hlt := bidRank_lt_card (![a, b] : Fin 2 → ℝ) 1
      have hne := (bidRank_injective (![a, b] : Fin 2 → ℝ)).ne (by decide : (1 : Fin 2) ≠ 0)
      rw [h0] at hne
      simp only [Fintype.card_fin] at hlt
      omega
    ext i; fin_cases i
    · exact congrArg Fin.val ((gfpAssign_eq_iff (by decide) ![a, b] 0 0).2 h0)
    · exact congrArg Fin.val ((gfpAssign_eq_iff (by decide) ![a, b] 1 1).2 h1)
  · intro hab
    have h1 : bidRank (![a, b] : Fin 2 → ℝ) 1 = 0 := by
      rw [bidRank_eq_zero_iff_wins]
      intro j hj
      fin_cases j
      · exact ⟨hab.le, fun _ => hab⟩
      · exact absurd rfl hj
    have h0 : bidRank (![a, b] : Fin 2 → ℝ) 0 = 1 := by
      have hlt := bidRank_lt_card (![a, b] : Fin 2 → ℝ) 0
      have hne := (bidRank_injective (![a, b] : Fin 2 → ℝ)).ne (by decide : (0 : Fin 2) ≠ 1)
      rw [h1] at hne
      simp only [Fintype.card_fin] at hlt
      omega
    ext i; fin_cases i
    · exact congrArg Fin.val ((gfpAssign_eq_iff (by decide) ![a, b] 0 1).2 h1)
    · exact congrArg Fin.val ((gfpAssign_eq_iff (by decide) ![a, b] 1 0).2 h0)

private theorem gfpUtil_fin2_0 (a b : ℝ) :
    gfpUtility sawtoothCtr sawtoothVal ![a, b]
        (gfpAssign (by decide) ![a, b]) 0 =
      if b ≤ a then 2 * (11 - a) else 11 - a := by
  by_cases hba : b ≤ a
  · rw [ite_eq_left hba, (gfpAssign_fin2_eval a b).1 hba]
    have h := gfpUtility_apply_slot sawtoothCtr sawtoothVal ![a, b]
      (Function.Embedding.refl (Fin 2)) 0
    simpa [sawtoothCtr, sawtoothVal] using h
  · rw [ite_eq_right hba, (gfpAssign_fin2_eval a b).2 (lt_of_not_ge hba)]
    have h := gfpUtility_apply_slot sawtoothCtr sawtoothVal ![a, b]
      (Equiv.swap (0 : Fin 2) 1).toEmbedding 1
    simpa [sawtoothCtr, sawtoothVal] using h

private theorem gfpUtil_fin2_1 (a b : ℝ) :
    gfpUtility sawtoothCtr sawtoothVal ![a, b]
        (gfpAssign (by decide) ![a, b]) 1 =
      if a < b then 2 * (9 - b) else 9 - b := by
  by_cases hab : a < b
  · rw [ite_eq_left hab, (gfpAssign_fin2_eval a b).2 hab]
    have h := gfpUtility_apply_slot sawtoothCtr sawtoothVal ![a, b]
      (Equiv.swap (0 : Fin 2) 1).toEmbedding 0
    simpa [sawtoothCtr, sawtoothVal] using h
  · rw [ite_eq_right hab, (gfpAssign_fin2_eval a b).1 (le_of_not_gt hab)]
    have h := gfpUtility_apply_slot sawtoothCtr sawtoothVal ![a, b]
      (Function.Embedding.refl (Fin 2)) 1
    simpa [sawtoothCtr, sawtoothVal] using h

private theorem update_fin2_0 (a b z : ℝ) :
    Function.update (![a, b] : Fin 2 → ℝ) 0 z = ![z, b] := by
  funext i; fin_cases i <;> simp

private theorem update_fin2_1 (a b z : ℝ) :
    Function.update (![a, b] : Fin 2 → ℝ) 1 z = ![a, z] := by
  funext i; fin_cases i <;> simp

private theorem br0_unique (b₁ : ℕ) (hb₁ : b₁ ≤ 5) (m : ℕ) (hm : m ≠ b₁) :
    gfpUtility sawtoothCtr sawtoothVal ![(m : ℝ), (b₁ : ℝ)]
        (gfpAssign (by decide) ![(m : ℝ), (b₁ : ℝ)]) 0 <
      gfpUtility sawtoothCtr sawtoothVal ![(b₁ : ℝ), (b₁ : ℝ)]
        (gfpAssign (by decide) ![(b₁ : ℝ), (b₁ : ℝ)]) 0 := by
  rw [gfpUtil_fin2_0, gfpUtil_fin2_0, ite_eq_left (c := (b₁ : ℝ) ≤ (b₁ : ℝ)) le_rfl]
  have hb₁' : (b₁ : ℝ) ≤ 5 := by exact_mod_cast hb₁
  split_ifs with hle
  · have hlt : (b₁ : ℝ) < (m : ℝ) := lt_of_le_of_ne hle (Nat.cast_injective.ne hm.symm)
    linarith
  · have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith

private theorem br1_unique_climb (b₀ : ℕ) (hb₀ : b₀ ≤ 3) (m : ℕ) (hm : m ≠ b₀ + 1) :
    gfpUtility sawtoothCtr sawtoothVal ![(b₀ : ℝ), (m : ℝ)]
        (gfpAssign (by decide) ![(b₀ : ℝ), (m : ℝ)]) 1 <
      gfpUtility sawtoothCtr sawtoothVal ![(b₀ : ℝ), ((b₀ + 1 : ℕ) : ℝ)]
        (gfpAssign (by decide) ![(b₀ : ℝ), ((b₀ + 1 : ℕ) : ℝ)]) 1 := by
  rw [gfpUtil_fin2_1, gfpUtil_fin2_1,
    ite_eq_left (c := (b₀ : ℝ) < ((b₀ + 1 : ℕ) : ℝ)) (by exact_mod_cast Nat.lt_succ_self b₀)]
  have hb₀' : (b₀ : ℝ) ≤ 3 := by exact_mod_cast hb₀
  split_ifs with hlt
  · have hnat : b₀ + 1 < m := lt_of_le_of_ne (Nat.cast_lt.mp hlt) hm.symm
    have hcast : ((b₀ + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hnat
    linarith
  · have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast; linarith

private theorem br1_unique_drop (b₀ : ℕ) (hb₀ : 4 ≤ b₀) (m : ℕ) (hm : m ≠ 0) :
    gfpUtility sawtoothCtr sawtoothVal ![(b₀ : ℝ), (m : ℝ)]
        (gfpAssign (by decide) ![(b₀ : ℝ), (m : ℝ)]) 1 <
      gfpUtility sawtoothCtr sawtoothVal ![(b₀ : ℝ), (0 : ℝ)]
        (gfpAssign (by decide) ![(b₀ : ℝ), (0 : ℝ)]) 1 := by
  have hnot0 : ¬ ((b₀ : ℝ) < (0 : ℝ)) := not_lt.2 (Nat.cast_nonneg b₀)
  rw [gfpUtil_fin2_1, gfpUtil_fin2_1, ite_eq_right hnot0]
  have hb₀' : (4 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  split_ifs with hlt
  · have hnat : 5 ≤ m := by have := Nat.cast_lt.mp hlt; omega
    have hcast : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
    linarith
  · linarith

/-- Every transition `t → t + 1` of `sawtoothBid` is the **unique** strict best response over all
integer bids `m : ℕ` for the active bidder (bidder `1` on even steps, bidder `0` on odd steps). -/
theorem sawtoothBid_strictBestResponse (t : ℕ) :
    let j : Fin 2 := if t % 2 = 0 then 1 else 0
    let b : Fin 2 → ℝ := fun r => (sawtoothBid t r : ℝ)
    let bNext : Fin 2 → ℝ := fun r => (sawtoothBid (t + 1) r : ℝ)
    bNext = Function.update b j (sawtoothBid (t + 1) j : ℝ) ∧
    ∀ m : ℕ, m ≠ sawtoothBid (t + 1) j →
      gfpUtility ![2, 1] ![11, 9] (Function.update b j (m : ℝ))
          (gfpAssign (by decide) (Function.update b j (m : ℝ))) j <
        gfpUtility ![2, 1] ![11, 9] bNext (gfpAssign (by decide) bNext) j := by
  have hmod : t % 10 < 10 := Nat.mod_lt t (by decide)
  have hcast_vec (a c : ℕ) :
      (fun r : Fin 2 => ((![a, c] : Fin 2 → ℕ) r : ℝ)) = ![(a : ℝ), (c : ℝ)] := by
    funext r; fin_cases r <;> rfl
  interval_cases hr : t % 10
  · have heven : t % 2 = 0 := by omega
    have hnext : (t + 1) % 10 = 1 := by omega
    dsimp only; rw [ite_eq_left heven]
    simp only [sawtoothBid, hr, hnext, hcast_vec, update_fin2_1]
    exact ⟨rfl, fun m hm => br1_unique_climb 0 (by decide) m hm⟩
  · have hodd : t % 2 ≠ 0 := by omega
    have hnext : (t + 1) % 10 = 2 := by omega
    dsimp only; rw [ite_eq_right hodd]
    simp only [sawtoothBid, hr, hnext, hcast_vec, update_fin2_0]
    exact ⟨rfl, fun m hm => br0_unique 1 (by decide) m hm⟩
  · have heven : t % 2 = 0 := by omega
    have hnext : (t + 1) % 10 = 3 := by omega
    dsimp only; rw [ite_eq_left heven]
    simp only [sawtoothBid, hr, hnext, hcast_vec, update_fin2_1]
    exact ⟨rfl, fun m hm => br1_unique_climb 1 (by decide) m hm⟩
  · have hodd : t % 2 ≠ 0 := by omega
    have hnext : (t + 1) % 10 = 4 := by omega
    dsimp only; rw [ite_eq_right hodd]
    simp only [sawtoothBid, hr, hnext, hcast_vec, update_fin2_0]
    exact ⟨rfl, fun m hm => br0_unique 2 (by decide) m hm⟩
  · have heven : t % 2 = 0 := by omega
    have hnext : (t + 1) % 10 = 5 := by omega
    dsimp only; rw [ite_eq_left heven]
    simp only [sawtoothBid, hr, hnext, hcast_vec, update_fin2_1]
    exact ⟨rfl, fun m hm => br1_unique_climb 2 (by decide) m hm⟩
  · have hodd : t % 2 ≠ 0 := by omega
    have hnext : (t + 1) % 10 = 6 := by omega
    dsimp only; rw [ite_eq_right hodd]
    simp only [sawtoothBid, hr, hnext, hcast_vec, update_fin2_0]
    exact ⟨rfl, fun m hm => br0_unique 3 (by decide) m hm⟩
  · have heven : t % 2 = 0 := by omega
    have hnext : (t + 1) % 10 = 7 := by omega
    dsimp only; rw [ite_eq_left heven]
    simp only [sawtoothBid, hr, hnext, hcast_vec, update_fin2_1]
    exact ⟨rfl, fun m hm => br1_unique_climb 3 (by decide) m hm⟩
  · have hodd : t % 2 ≠ 0 := by omega
    have hnext : (t + 1) % 10 = 8 := by omega
    dsimp only; rw [ite_eq_right hodd]
    simp only [sawtoothBid, hr, hnext, hcast_vec, update_fin2_0]
    exact ⟨rfl, fun m hm => br0_unique 4 (by decide) m hm⟩
  · have heven : t % 2 = 0 := by omega
    have hnext : (t + 1) % 10 = 9 := by omega
    dsimp only; rw [ite_eq_left heven]
    simp only [sawtoothBid, hr, hnext, hcast_vec, update_fin2_1, Nat.cast_zero]
    exact ⟨by simp, fun m hm => br1_unique_drop 4 le_rfl m hm⟩
  · have hodd : t % 2 ≠ 0 := by omega
    have hnext : (t + 1) % 10 = 0 := by omega
    dsimp only; rw [ite_eq_right hodd]
    simp only [sawtoothBid, hr, hnext, hcast_vec, update_fin2_0]
    exact ⟨rfl, fun m hm => br0_unique 0 (by decide) m hm⟩

/-- **Allocative inefficiency along the GFP sawtooth cycle** ([LahaiePennockSaberiVohra2007],
§28.3.2, p. 705): whenever `t % 10 ∈ {1, 3, 5, 7}` (40% of all periods), `sawtoothBid t` allocates
slot `0` to the lower-value bidder `1` (`v = 9`) and slot `1` to bidder `0` (`v = 11`), achieving
strictly suboptimal welfare `29 < 31`. -/
theorem sawtoothBid_inefficient {t : ℕ}
    (ht : t % 10 = 1 ∨ t % 10 = 3 ∨ t % 10 = 5 ∨ t % 10 = 7) :
    let σ := gfpAssign (by decide) (fun r : Fin 2 => (sawtoothBid t r : ℝ))
    welfare ![2, 1] ![11, 9] σ = 29 ∧ ¬ IsOptimal ![2, 1] ![11, 9] σ := by
  have hcast_vec (a c : ℕ) :
      (fun r : Fin 2 => ((![a, c] : Fin 2 → ℕ) r : ℝ)) = ![(a : ℝ), (c : ℝ)] := by
    funext r; fin_cases r <;> rfl
  have hswap : gfpAssign (by decide) (fun r : Fin 2 => (sawtoothBid t r : ℝ)) =
      (Equiv.swap (0 : Fin 2) 1).toEmbedding := by
    rcases ht with h | h | h | h <;>
      · simp only [sawtoothBid, h, hcast_vec]
        exact (gfpAssign_fin2_eval _ _).2 (by norm_num)
  dsimp only
  rw [hswap]
  have hw29 :
      welfare (![2, 1] : Fin 2 → ℝ) ![11, 9] (Equiv.swap (0 : Fin 2) 1).toEmbedding = 29 := by
    simp only [welfare, Fin.sum_univ_two, Equiv.coe_toEmbedding]
    norm_num [Equiv.swap_apply_def]
  refine ⟨hw29, fun hopt => ?_⟩
  have h31 : welfare (![2, 1] : Fin 2 → ℝ) ![11, 9] (Function.Embedding.refl (Fin 2)) = 31 := by
    simp only [welfare, Fin.sum_univ_two]
    norm_num
  linarith [hopt (Function.Embedding.refl (Fin 2))]

end Sawtooth

end DeterministicMechanism

/-! ### Bernstein interim CTR polynomial and symmetric i.i.d. Bayes–Nash equilibrium -/

section BayesianGFP

variable {k : ℕ}

/-- Bernstein polynomial giving the interim expected CTR of a bidder whose value has CDF `p`
against `n - 1` i.i.d. competitors playing a common strictly increasing strategy:
`∑ r : Fin n, slotCtr μ r * C(n - 1, r) * (1 - p)^r * p^(n - 1 - r)`. -/
@[expose] def interimCtrPoly (μ : Fin k → ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  ∑ r : Fin n, slotCtr μ r.val * ((n - 1).choose r.val : ℝ) * (1 - p) ^ r.val * p ^ (n - 1 - r.val)

private def bernsteinTail (n m : ℕ) (p : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), ((n - 1).choose r : ℝ) * (1 - p) ^ r * p ^ (n - 1 - r)

private theorem bernsteinTail_last {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    bernsteinTail n (n - 1) p = 1 := by
  unfold bernsteinTail
  have h := add_pow (1 - p) p (n - 1)
  rw [sub_add_cancel, one_pow, Nat.sub_add_cancel hn] at h
  rw [Nat.sub_add_cancel hn]
  conv_rhs => rw [h]
  refine Finset.sum_congr rfl fun r _ => by ring

private theorem choose_mul_sub_eq {n m : ℕ} (h : m + 1 ≤ n) :
    (n.choose (m + 1) : ℝ) * ((n - (m + 1) : ℕ) : ℝ) =
      (n : ℝ) * ((n - 1).choose (m + 1) : ℝ) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  · have hn1 : 1 ≤ n := by omega
    let r : ℕ := n - 1 - (m + 1)
    have hr : r + 1 = n - (m + 1) := by omega
    have hnat : n.choose (m + 1) * (n - (m + 1)) = n * (n - 1).choose (m + 1) := by
      have h1 : n.choose (m + 1) = n.choose (r + 1) := by
        rw [← Nat.choose_symm h, ← hr]
      have h2 : (n - 1).choose (m + 1) = (n - 1).choose r := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ n - 1)]
      rw [h1, ← hr, h2]
      have hsucc := Nat.add_one_mul_choose_eq (n - 1) r
      rw [Nat.sub_add_cancel hn1] at hsucc
      linarith
    exact_mod_cast hnat

private theorem hasDerivAt_bernsteinTail {n : ℕ} (hn : 2 ≤ n) (p : ℝ) :
    ∀ (m : ℕ), m ≤ n - 2 →
      HasDerivAt (bernsteinTail n m)
        (((n - 1 : ℕ) : ℝ) * ((n - 2).choose m : ℝ) * (1 - p) ^ m * p ^ (n - 2 - m)) p := by
  intro m hm
  induction m with
  | zero =>
    have hfun : bernsteinTail n 0 = fun q => q ^ (n - 1) := by
      funext q
      simp [bernsteinTail]
    rw [hfun]
    have h := hasDerivAt_pow (n - 1) p
    have hexp : n - 1 - 1 = n - 2 - 0 := by omega
    simpa only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, hexp] using h
  | succ m ih =>
    have hfun : bernsteinTail n (m + 1) = fun q => bernsteinTail n m q +
        ((n - 1).choose (m + 1) : ℝ) * ((1 - q) ^ (m + 1) * q ^ (n - 1 - (m + 1))) := by
      funext q
      simp only [bernsteinTail, Finset.sum_range_succ, mul_assoc]
    rw [hfun]
    have hd1 := ih (by omega)
    have hd_one_sub : HasDerivAt (fun q : ℝ => (1 - q) ^ (m + 1))
        (-((m + 1 : ℕ) : ℝ) * (1 - p) ^ m) p := by
      have h1 : HasDerivAt (fun q : ℝ => 1 - q) (-1) p :=
        ((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)).congr_deriv (by ring)
      have h2 := (hasDerivAt_pow (m + 1) (1 - p)).comp p h1
      refine h2.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      ring
    have hd_pow : HasDerivAt (fun q : ℝ => q ^ (n - 1 - (m + 1)))
        (((n - 1 - (m + 1) : ℕ) : ℝ) * p ^ (n - 1 - (m + 1) - 1)) p :=
      hasDerivAt_pow (n - 1 - (m + 1)) p
    have hd_prod := (hd_one_sub.fun_mul hd_pow).const_mul ((n - 1).choose (m + 1) : ℝ)
    have hadd := hd1.fun_add hd_prod
    refine hadd.congr_deriv ?_
    have hc1 : ((n - 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
        ((n - 1 : ℕ) : ℝ) * ((n - 2).choose m : ℝ) := by
      have hnat := Nat.add_one_mul_choose_eq (n - 2) m
      rw [show n - 2 + 1 = n - 1 by omega] at hnat
      exact_mod_cast hnat.symm
    have hc2 : ((n - 1).choose (m + 1) : ℝ) * ((n - 1 - (m + 1) : ℕ) : ℝ) =
        ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (m + 1) : ℝ) := by
      have h := choose_mul_sub_eq (n := n - 1) (m := m) (by omega)
      simpa only [show n - 1 - 1 = n - 2 by omega] using h
    have he1 : n - 2 - m = n - 1 - (m + 1) := by omega
    have he2 : n - 1 - (m + 1) - 1 = n - 2 - (m + 1) := by omega
    rw [he1, he2]
    linear_combination
      -((1 - p) ^ m * p ^ (n - 1 - (m + 1))) * hc1 +
      (1 - p) ^ (m + 1) * p ^ (n - 2 - (m + 1)) * hc2

/-- Abel summation identity expressing `interimCtrPoly μ n p` as a nonnegative-coefficient
combination of Bernstein tail polynomials `bernsteinTail n m p`. -/
private theorem interimCtrPoly_eq_abel {n : ℕ} (hn : 1 ≤ n) (μ : Fin k → ℝ) (p : ℝ) :
    interimCtrPoly μ n p = slotCtr μ (n - 1) +
      ∑ m ∈ Finset.range (n - 1), (slotCtr μ m - slotCtr μ (m + 1)) * bernsteinTail n m p := by
  let a : ℕ → ℝ := fun r => ((n - 1).choose r : ℝ) * (1 - p) ^ r * p ^ (n - 1 - r)
  have hpoly : interimCtrPoly μ n p = ∑ r ∈ Finset.range n, slotCtr μ r * a r := by
    unfold interimCtrPoly
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ => by dsimp only [a]; ring
  have htele (r : ℕ) (hr : r < n) :
      slotCtr μ r = slotCtr μ (n - 1) +
        ∑ m ∈ Finset.Ico r (n - 1), (slotCtr μ m - slotCtr μ (m + 1)) := by
    have h := Finset.sum_Ico_sub (fun m => -slotCtr μ m) (show r ≤ n - 1 by omega)
    have h' : ∑ m ∈ Finset.Ico r (n - 1), (slotCtr μ m - slotCtr μ (m + 1)) =
        slotCtr μ r - slotCtr μ (n - 1) := by
      simpa [sub_eq_add_neg, add_comm] using h
    linarith
  rw [hpoly]
  calc ∑ r ∈ Finset.range n, slotCtr μ r * a r
      = ∑ r ∈ Finset.range n, (slotCtr μ (n - 1) * a r +
          ∑ m ∈ Finset.Ico r (n - 1), (slotCtr μ m - slotCtr μ (m + 1)) * a r) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [htele r (Finset.mem_range.mp hr), add_mul, Finset.sum_mul]
    _ = slotCtr μ (n - 1) * (∑ r ∈ Finset.range n, a r) +
          ∑ r ∈ Finset.range n, ∑ m ∈ Finset.Ico r (n - 1),
            (slotCtr μ m - slotCtr μ (m + 1)) * a r := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = slotCtr μ (n - 1) +
          ∑ m ∈ Finset.range (n - 1), (slotCtr μ m - slotCtr μ (m + 1)) * bernsteinTail n m p := by
        have hsum_a : ∑ r ∈ Finset.range n, a r = 1 := by
          have := bernsteinTail_last hn p
          rwa [bernsteinTail, Nat.sub_add_cancel hn] at this
        rw [hsum_a, mul_one]
        congr 1
        have hswap :
            ∑ r ∈ Finset.range n, ∑ m ∈ Finset.Ico r (n - 1),
                (slotCtr μ m - slotCtr μ (m + 1)) * a r =
              ∑ m ∈ Finset.range (n - 1), ∑ r ∈ Finset.range (m + 1),
                (slotCtr μ m - slotCtr μ (m + 1)) * a r := by
          have hL : ∀ r ∈ Finset.range n,
              ∑ m ∈ Finset.Ico r (n - 1), (slotCtr μ m - slotCtr μ (m + 1)) * a r =
                ∑ m ∈ Finset.range (n - 1),
                  if r ≤ m then (slotCtr μ m - slotCtr μ (m + 1)) * a r else 0 := fun r _ => by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext m; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
          have hR : ∀ m ∈ Finset.range (n - 1),
              ∑ r ∈ Finset.range (m + 1), (slotCtr μ m - slotCtr μ (m + 1)) * a r =
                ∑ r ∈ Finset.range n,
                  if r ≤ m then (slotCtr μ m - slotCtr μ (m + 1)) * a r else 0 := fun m hm => by
            have hm' := Finset.mem_range.mp hm
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [Finset.sum_congr rfl hL, Finset.sum_comm]
          exact Finset.sum_congr rfl fun m hm => (hR m hm).symm
        rw [hswap]
        refine Finset.sum_congr rfl fun m _ => by
          rw [← Finset.mul_sum]; rfl

theorem continuous_interimCtrPoly (μ : Fin k → ℝ) (n : ℕ) : Continuous (interimCtrPoly μ n) := by
  unfold interimCtrPoly
  fun_prop

theorem interimCtrPoly_nonneg {μ : Fin k → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (n : ℕ) {p : ℝ}
    (hp : p ∈ Icc 0 1) : 0 ≤ interimCtrPoly μ n p :=
  Finset.sum_nonneg fun r _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (slotCtr_nonneg hμ_nn r.val) (Nat.cast_nonneg _))
      (pow_nonneg (sub_nonneg.2 hp.2) _)) (pow_nonneg hp.1 _)

theorem interimCtrPoly_le_slotCtr_zero {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Icc 0 1) :
    interimCtrPoly μ n p ≤ slotCtr μ 0 := by
  calc interimCtrPoly μ n p
      ≤ ∑ r : Fin n, slotCtr μ 0 * ((n - 1).choose r.val : ℝ) *
          (1 - p) ^ r.val * p ^ (n - 1 - r.val) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have h1 : slotCtr μ r.val ≤ slotCtr μ 0 := slotCtr_antitone hμ hμ_nn (Nat.zero_le _)
        have h2 : 0 ≤ ((n - 1).choose r.val : ℝ) * (1 - p) ^ r.val * p ^ (n - 1 - r.val) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.2 hp.2) _))
            (pow_nonneg hp.1 _)
        linarith [mul_le_mul_of_nonneg_right h1 h2]
    _ = slotCtr μ 0 * bernsteinTail n (n - 1) p := by
        rw [bernsteinTail, Nat.sub_add_cancel hn, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun r _ => by ring
    _ = slotCtr μ 0 := by rw [bernsteinTail_last hn p, mul_one]

theorem interimCtrPoly_pos {μ : Fin k → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ0 : 0 < slotCtr μ 0)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Ioc 0 1) :
    0 < interimCtrPoly μ n p := by
  have hterm : 0 < slotCtr μ 0 * ((n - 1).choose 0 : ℝ) * (1 - p) ^ 0 * p ^ (n - 1 - 0) := by
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, Nat.sub_zero]
    exact mul_pos hμ0 (pow_pos hp.1 _)
  have hle : slotCtr μ (⟨0, hn⟩ : Fin n).val * ((n - 1).choose (⟨0, hn⟩ : Fin n).val : ℝ) *
      (1 - p) ^ (⟨0, hn⟩ : Fin n).val * p ^ (n - 1 - (⟨0, hn⟩ : Fin n).val) ≤
      interimCtrPoly μ n p :=
    Finset.single_le_sum (f := fun r : Fin n =>
      slotCtr μ r.val * ((n - 1).choose r.val : ℝ) * (1 - p) ^ r.val * p ^ (n - 1 - r.val))
      (fun r _ => mul_nonneg (mul_nonneg (mul_nonneg (slotCtr_nonneg hμ_nn r.val)
        (Nat.cast_nonneg _)) (pow_nonneg (sub_nonneg.2 hp.2) _)) (pow_nonneg hp.1.le _))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  exact hterm.trans_le hle

private theorem hasDerivAt_interimCtrPoly {n : ℕ} (hn : 2 ≤ n) (μ : Fin k → ℝ) (p : ℝ) :
    HasDerivAt (interimCtrPoly μ n)
      (∑ m ∈ Finset.range (n - 1), (slotCtr μ m - slotCtr μ (m + 1)) *
        (((n - 1 : ℕ) : ℝ) * ((n - 2).choose m : ℝ) * (1 - p) ^ m * p ^ (n - 2 - m))) p := by
  have hfun : interimCtrPoly μ n = fun q => slotCtr μ (n - 1) +
      ∑ m ∈ Finset.range (n - 1), (slotCtr μ m - slotCtr μ (m + 1)) * bernsteinTail n m q :=
    funext fun q => interimCtrPoly_eq_abel (by omega) μ q
  rw [hfun]
  have hsum : HasDerivAt (fun q => ∑ m ∈ Finset.range (n - 1),
      (slotCtr μ m - slotCtr μ (m + 1)) * bernsteinTail n m q)
      (∑ m ∈ Finset.range (n - 1), (slotCtr μ m - slotCtr μ (m + 1)) *
        (((n - 1 : ℕ) : ℝ) * ((n - 2).choose m : ℝ) * (1 - p) ^ m * p ^ (n - 2 - m))) p := by
    refine HasDerivAt.fun_sum fun m hm => ?_
    exact (hasDerivAt_bernsteinTail hn p m (by have := Finset.mem_range.mp hm; omega)).const_mul _
  simpa only [zero_add] using (hasDerivAt_const p (slotCtr μ (n - 1))).fun_add hsum

/-- For weakly decreasing nonnegative CTRs, `interimCtrPoly μ n` is monotone on `[0, 1]`. -/
theorem monotoneOn_interimCtrPoly {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (n : ℕ) : MonotoneOn (interimCtrPoly μ n) (Icc 0 1) := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n
    · intro a _ b _ _; simp [interimCtrPoly]
    · intro a _ b _ _; simp [interimCtrPoly]
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (continuous_interimCtrPoly μ n).continuousOn
      (fun p _ => (hasDerivAt_interimCtrPoly hn μ p).differentiableAt.differentiableWithinAt)
      (fun p hp => ?_)
    rw [interior_Icc] at hp
    rw [(hasDerivAt_interimCtrPoly hn μ p).deriv]
    refine Finset.sum_nonneg fun m _ => mul_nonneg
      (sub_nonneg.2 (slotCtr_antitone hμ hμ_nn (Nat.le_succ m))) ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg (sub_nonneg.2 hp.2.le) _)) (pow_nonneg hp.1.le _)

/-- When `n ≥ 2` and the CTRs drop strictly at some rank `< n - 1` (e.g., `k < n` with `μ 0 > 0`,
or `k ≥ 2` with `StrictAnti μ`), `interimCtrPoly μ n` is **strictly increasing** on `[0, 1]`. -/
theorem strictMonoOn_interimCtrPoly {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    {n : ℕ} (hn : 2 ≤ n) (hdrop : ∃ m : ℕ, m + 1 < n ∧ slotCtr μ (m + 1) < slotCtr μ m) :
    StrictMonoOn (interimCtrPoly μ n) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuous_interimCtrPoly μ n).continuousOn (fun p hp => ?_)
  rw [interior_Icc] at hp
  rw [(hasDerivAt_interimCtrPoly hn μ p).deriv]
  obtain ⟨m₀, hm₀, hlt⟩ := hdrop
  have hm₀_mem : m₀ ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
  have hterm_pos : 0 < (slotCtr μ m₀ - slotCtr μ (m₀ + 1)) *
      (((n - 1 : ℕ) : ℝ) * ((n - 2).choose m₀ : ℝ) * (1 - p) ^ m₀ * p ^ (n - 2 - m₀)) := by
    have hch : 0 < (n - 2).choose m₀ := Nat.choose_pos (by omega)
    have h1 : 0 < slotCtr μ m₀ - slotCtr μ (m₀ + 1) := sub_pos.2 hlt
    have h2 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3 : (0 : ℝ) < ((n - 2).choose m₀ : ℝ) := Nat.cast_pos.mpr hch
    have h4 : 0 < (1 - p) ^ m₀ := pow_pos (sub_pos.2 hp.2) _
    have h5 : 0 < p ^ (n - 2 - m₀) := pow_pos hp.1 _
    positivity
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
    (f := fun m => (slotCtr μ m - slotCtr μ (m + 1)) *
      (((n - 1 : ℕ) : ℝ) * ((n - 2).choose m : ℝ) * (1 - p) ^ m * p ^ (n - 2 - m)))
    (fun m _ => mul_nonneg (sub_nonneg.2 (slotCtr_antitone hμ hμ_nn (Nat.le_succ m)))
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg (sub_nonneg.2 hp.2.le) _)) (pow_nonneg hp.1.le _))) hm₀_mem)

/-- Helper verifying the strict-drop condition from `0 < slotCtr μ 0` and either `k < n` or
`2 ≤ k ∧ StrictAnti μ`. -/
private theorem exists_slotCtr_drop {μ : Fin k → ℝ} (hμ0 : 0 < slotCtr μ 0) {n : ℕ} (hn : 2 ≤ n)
    (hcase : k < n ∨ (2 ≤ k ∧ StrictAnti μ)) :
    ∃ m : ℕ, m + 1 < n ∧ slotCtr μ (m + 1) < slotCtr μ m := by
  have hk0 : 0 < k := by
    by_contra hk0
    simp only [slotCtr, hk0, ↓reduceDIte, lt_self_iff_false] at hμ0
  rcases hcase with hkn | ⟨hk2, hstrict⟩
  · by_cases hlast : 0 < μ ⟨k - 1, by omega⟩
    · refine ⟨k - 1, by omega, ?_⟩
      simp only [slotCtr, Nat.sub_add_cancel hk0, lt_self_iff_false, ↓reduceDIte,
        Nat.sub_lt hk0 Nat.one_pos]
      exact hlast
    · have hex : ∃ m : ℕ, ∃ hm : m + 1 < k, μ ⟨m + 1, hm⟩ < μ ⟨m, by omega⟩ := by
        by_contra hno
        push Not at hno
        have hinc : ∀ m (hm : m < k), μ ⟨0, hk0⟩ ≤ μ ⟨m, hm⟩ := by
          intro m
          induction m with
          | zero => intro _; exact le_rfl
          | succ m ih => intro hm; exact (ih (by omega)).trans (hno m hm)
        have h0_pos : 0 < μ ⟨0, hk0⟩ := by simpa [slotCtr, hk0] using hμ0
        linarith [hinc (k - 1) (by omega)]
      obtain ⟨m, hm, hlt⟩ := hex
      refine ⟨m, by omega, ?_⟩
      simp only [slotCtr, hm, show m < k by omega, ↓reduceDIte]
      exact hlt
  · refine ⟨0, by omega, ?_⟩
    simp only [slotCtr, show 0 < k by omega, show 1 < k by omega, ↓reduceDIte]
    exact hstrict (by simp [Fin.lt_def])

/-- **Exact interim allocation under a strictly increasing symmetric strategy**: against `n - 1`
i.i.d. bidders drawn from `ν` (with density positive on `(0, h)`) playing `β` (`StrictMonoOn β
(Icc 0 h)`), bidder `i`'s interim expected CTR at bid `β v` (`v ∈ [0, h]`) is the Bernstein
polynomial `interimCtrPoly μ n (ν.real (Iic v))`. -/
theorem interimAllocation_gfp_of_strictMonoOn {ι : Type*} [Fintype ι] [LinearOrder ι]
    (μ : Fin k → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {β : ℝ → ℝ} (hβ : StrictMonoOn β (Icc 0 h)) (i : ι)
    {v : ℝ} (hv : v ∈ Icc 0 h) :
    (gfpMechanism μ).interimAllocation (fun _ : ι => ν) (fun _ => β) i (β v) =
      interimCtrPoly μ (Fintype.card ι) (ν.real (Iic v)) := by
  have := hν.nullSingletonClass
  let E : Finset ι → Set (ι → ℝ) := fun S =>
    Set.univ.pi fun j => if j = i then Set.univ else if j ∈ S then Set.Ioi v else Set.Iic v
  have hE_meas : ∀ S : Finset ι, MeasurableSet (E S) := fun S =>
    MeasurableSet.univ_pi fun j => by
      split_ifs
      exacts [.univ, measurableSet_Ioi, measurableSet_Iic]
  have hne_v : ∀ j : ι, ∀ᵐ w ∂Measure.pi (fun _ : ι => ν), w j ≠ v := fun j =>
    (Measure.quasiMeasurePreserving_eval (fun _ : ι => ν) j).ae
      (show ∀ᵐ x ∂ν, x ≠ v by simp [ae_iff])
  have hae : (fun w : ι → ℝ =>
        gfpAllocation μ (Function.update (fun j => β (w j)) i (β v)) i) =ᵐ[
        Measure.pi fun _ : ι => ν]
      fun w => ∑ S ∈ (Finset.univ.erase i).powerset,
        (E S).indicator (fun _ => slotCtr μ S.card) w := by
    filter_upwards [ae_mem_box fun _ : ι => hν, ae_all_iff.2 hne_v] with w hw hne
    let S₀ : Finset ι := (Finset.univ.erase i).filter fun j => v < w j
    have hS₀_mem : S₀ ∈ (Finset.univ.erase i).powerset :=
      Finset.mem_powerset.2 (Finset.filter_subset _ _)
    have hw_S₀ : w ∈ E S₀ := by
      intro j _
      dsimp only
      split_ifs with hji hjS
      · trivial
      · exact (Finset.mem_filter.mp hjS).2
      · have hjne : j ≠ i := hji
        by_contra hnot
        exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_erase.2 ⟨hjne, Finset.mem_univ j⟩,
          lt_of_not_ge hnot⟩)
    have hrank_eq : bidRank (Function.update (fun j => β (w j)) i (β v)) i = S₀.card := by
      open Classical in
      simp only [bidRank, S₀]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and]
      rcases eq_or_ne j i with rfl | hji
      · simp
      · rw [Function.update_self, Function.update_of_ne hji,
          hβ.lt_iff_lt hv (hw j), hβ.injOn.eq_iff (hw j) hv]
        simp [hji, hne j]
    have hsum_single : (∑ S ∈ (Finset.univ.erase i).powerset,
        (E S).indicator (fun _ => slotCtr μ S.card) w) = slotCtr μ S₀.card := by
      rw [Finset.sum_eq_single S₀]
      · simp [hw_S₀]
      · intro S hS hneS
        have hnot : w ∉ E S := by
          intro hwS
          apply hneS
          ext j
          constructor
          · intro hjS
            have hji : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_powerset.1 hS hjS)
            have hgt : v < w j := by simpa [E, hji, hjS] using hwS j (Set.mem_univ j)
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩, hgt⟩
          · intro hjS₀
            have hji : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hjS₀).1
            have hgt : v < w j := (Finset.mem_filter.mp hjS₀).2
            by_contra hjnot
            have hle : w j ≤ v := by simpa [E, hji, hjnot] using hwS j (Set.mem_univ j)
            exact hgt.not_ge hle
        simp [hnot]
      · intro habs; exact (habs hS₀_mem).elim
    rw [hsum_single, gfpAllocation, hrank_eq]
  have hint_term : ∀ S ∈ (Finset.univ.erase i).powerset,
      Integrable ((E S).indicator fun _ : ι → ℝ => slotCtr μ S.card)
        (Measure.pi fun _ : ι => ν) := fun S _ =>
    (integrable_const _).indicator (hE_meas S)
  have hIoi : ν.real (Set.Ioi v) = 1 - ν.real (Set.Iic v) := by
    have hcompl : Set.Ioi v = (Set.Iic v)ᶜ := by ext x; simp
    rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iic]
  have hmeas_E : ∀ S ∈ (Finset.univ.erase i).powerset,
      (Measure.pi fun _ : ι => ν).real (E S) =
        (1 - ν.real (Set.Iic v)) ^ S.card * ν.real (Set.Iic v) ^ (Fintype.card ι - 1 - S.card) := by
    intro S hS
    have hSsub : S ⊆ Finset.univ.erase i := Finset.mem_powerset.1 hS
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul]
    rw [← Finset.prod_sdiff hSsub]
    have h1 : ∏ j ∈ S,
        (ν (if j = i then Set.univ else if j ∈ S then Set.Ioi v else Set.Iic v)).toReal =
        (1 - ν.real (Set.Iic v)) ^ S.card := by
      calc ∏ j ∈ S, _
          = ∏ _j ∈ S, (1 - ν.real (Set.Iic v)) := Finset.prod_congr rfl fun j hj => by
              have hji : j ≠ i := Finset.ne_of_mem_erase (hSsub hj)
              simp only [hji, ↓reduceIte, hj, ← measureReal_def, hIoi]
        _ = (1 - ν.real (Set.Iic v)) ^ S.card := Finset.prod_const _
    have h2 : ∏ j ∈ Finset.univ.erase i \ S,
        (ν (if j = i then Set.univ else if j ∈ S then Set.Ioi v else Set.Iic v)).toReal =
        ν.real (Set.Iic v) ^ (Fintype.card ι - 1 - S.card) := by
      calc ∏ j ∈ Finset.univ.erase i \ S, _
          = ∏ _j ∈ Finset.univ.erase i \ S, ν.real (Set.Iic v) :=
            Finset.prod_congr rfl fun j hj => by
              obtain ⟨hje, hjnot⟩ := Finset.mem_sdiff.mp hj
              have hji : j ≠ i := Finset.ne_of_mem_erase hje
              simp only [hji, ↓reduceIte, hjnot, ← measureReal_def]
        _ = ν.real (Set.Iic v) ^ (Finset.univ.erase i \ S).card := Finset.prod_const _
        _ = ν.real (Set.Iic v) ^ (Fintype.card ι - 1 - S.card) := by
            rw [Finset.card_sdiff_of_subset hSsub, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ]
    rw [h1, h2, mul_comm]
  simp only [Mechanism.interimAllocation, gfpMechanism]
  rw [integral_congr_ae hae, integral_finsetSum _ hint_term]
  have hsum_eq : ∑ S ∈ (Finset.univ.erase i).powerset,
      ∫ w, (E S).indicator (fun _ => slotCtr μ S.card) w ∂Measure.pi (fun _ : ι => ν) =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        slotCtr μ S.card * (1 - ν.real (Set.Iic v)) ^ S.card *
          ν.real (Set.Iic v) ^ (Fintype.card ι - 1 - S.card) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [integral_indicator_const _ (hE_meas S), smul_eq_mul, hmeas_E S hS]
    ring
  rw [hsum_eq]
  -- Group the powerset sum by cardinality `r : Fin (Fintype.card ι)`.
  have hmaps : ∀ S ∈ (Finset.univ.erase i).powerset,
      S.card ∈ Finset.range (Fintype.card ι) := fun S hS => by
    have hle := Finset.card_le_card (Finset.mem_powerset.1 hS)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hle
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
    exact Finset.mem_range.2 (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold interimCtrPoly
  rw [Fin.sum_univ_eq_sum_range (f := fun r : ℕ =>
    slotCtr μ r * ((Fintype.card ι - 1).choose r : ℝ) * (1 - ν.real (Set.Iic v)) ^ r *
      ν.real (Set.Iic v) ^ (Fintype.card ι - 1 - r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hfilt : (Finset.univ.erase i).powerset.filter (fun S => S.card = r) =
      (Finset.univ.erase i).powersetCard r := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfilt]
  calc ∑ S ∈ (Finset.univ.erase i).powersetCard r,
        slotCtr μ S.card * (1 - ν.real (Set.Iic v)) ^ S.card *
          ν.real (Set.Iic v) ^ (Fintype.card ι - 1 - S.card)
      = ∑ _S ∈ (Finset.univ.erase i).powersetCard r,
          slotCtr μ r * (1 - ν.real (Set.Iic v)) ^ r *
            ν.real (Set.Iic v) ^ (Fintype.card ι - 1 - r) :=
        Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.1 hS).2]
    _ = ((Finset.univ.erase i).powersetCard r).card *
          (slotCtr μ r * (1 - ν.real (Set.Iic v)) ^ r *
            ν.real (Set.Iic v) ^ (Fintype.card ι - 1 - r)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = slotCtr μ r * ((Fintype.card ι - 1).choose r : ℝ) * (1 - ν.real (Set.Iic v)) ^ r *
          ν.real (Set.Iic v) ^ (Fintype.card ι - 1 - r) := by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ]
        ring

/-- Any bid `z ≥ β h` against i.i.d. bidders playing a strictly increasing `β` on `[0, h]` wins
slot `0` almost surely, yielding interim expected CTR `slotCtr μ 0`. -/
theorem interimAllocation_gfp_of_strictMonoOn_ge {ι : Type*} [Fintype ι] [LinearOrder ι]
    (μ : Fin k → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {β : ℝ → ℝ} (hβ : StrictMonoOn β (Icc 0 h)) (i : ι)
    {z : ℝ} (hz : β h ≤ z) :
    (gfpMechanism μ).interimAllocation (fun _ : ι => ν) (fun _ => β) i z = slotCtr μ 0 := by
  have := hν.nullSingletonClass
  have hne : ∀ j : ι, ∀ᵐ w ∂Measure.pi (fun _ : ι => ν), w j ≠ h := fun j =>
    (Measure.quasiMeasurePreserving_eval (fun _ : ι => ν) j).ae
      (show ∀ᵐ x ∂ν, x ≠ h by simp [ae_iff])
  have hae : (fun w : ι → ℝ => gfpAllocation μ (Function.update (fun j => β (w j)) i z) i) =ᵐ[
      Measure.pi fun _ : ι => ν] fun _ => slotCtr μ 0 := by
    filter_upwards [ae_mem_box fun _ : ι => hν, ae_all_iff.2 hne] with w hw hwh
    have hwins : SingleParameter.Vickrey.Wins (Function.update (fun j => β (w j)) i z) i := by
      intro j hj
      rw [Function.update_self, Function.update_of_ne hj]
      have hlt : w j < h := lt_of_le_of_ne (hw j).2 (hwh j)
      have hh : h ∈ Icc 0 h := ⟨(hw j).1.trans (hw j).2, le_rfl⟩
      have hblt : β (w j) < z := (hβ (hw j) hh hlt).trans_le hz
      exact ⟨hblt.le, fun _ => hblt⟩
    simp only [gfpAllocation, (bidRank_eq_zero_iff_wins _ i).2 hwins]
  simp only [Mechanism.interimAllocation, gfpMechanism]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- The **symmetric Bayes–Nash equilibrium bid function** of the `n`-bidder, `k`-slot GFP auction
with CTRs `μ` and common valuation distribution `ν` ([LahaiePennockSaberiVohra2007], §28.3.2,
p. 705): `β(v) = v - (∫₀^v X(z) dz) / X(v)` for `v > 0` (and `0` for `v ≤ 0`), where
`X(z) = interimCtrPoly μ n (ν.real (Iic z))`. -/
@[expose] noncomputable def gfpEquilibriumBid (μ : Fin k → ℝ) (ν : Measure ℝ) (n : ℕ) (v : ℝ) :
    ℝ :=
  if v ≤ 0 then 0
  else v - (∫ z in (0 : ℝ)..v, interimCtrPoly μ n (ν.real (Iic z))) /
    interimCtrPoly μ n (ν.real (Iic v))

@[simp]
theorem gfpEquilibriumBid_zero (μ : Fin k → ℝ) (ν : Measure ℝ) (n : ℕ) :
    gfpEquilibriumBid μ ν n 0 = 0 := by
  simp [gfpEquilibriumBid]

theorem measurable_gfpEquilibriumBid (μ : Fin k → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    Measurable (gfpEquilibriumBid μ ν n) := by
  have hF : Measurable fun z : ℝ => ν.real (Iic z) :=
    Monotone.measurable fun _ _ hab => measureReal_mono (Iic_subset_Iic.2 hab)
  have hX : Measurable fun z : ℝ => interimCtrPoly μ n (ν.real (Iic z)) :=
    (continuous_interimCtrPoly μ n).measurable.comp hF
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  exact measurable_id.sub
    ((measurable_intervalIntegral (G := fun _ z => interimCtrPoly μ n (ν.real (Iic z)))
      (hX.comp measurable_snd) measurable_const measurable_id).div hX)

private theorem monotoneOn_interimCtrPoly_comp {μ : Fin k → ℝ} (hμ : Antitone μ)
    (hμ_nn : ∀ i, 0 ≤ μ i) (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    Monotone (fun z : ℝ => interimCtrPoly μ n (ν.real (Iic z))) := fun _ _ hab =>
  monotoneOn_interimCtrPoly hμ hμ_nn n
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
    (measureReal_mono (Iic_subset_Iic.2 hab))

/-- On `[0, h]`, `gfpEquilibriumBid` is nonnegative and never exceeds the bidder's value (`bid
shading`). -/
theorem gfpEquilibriumBid_bounds {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ0 : 0 < slotCtr μ 0) {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Icc 0 h) :
    0 ≤ gfpEquilibriumBid μ ν n v ∧ gfpEquilibriumBid μ ν n v ≤ v := by
  rcases hv.1.eq_or_lt with rfl | hvpos
  · simp
  have hFmem : ν.real (Iic v) ∈ Ioc 0 1 :=
    ⟨FirstPrice.hasValueDensity_measureReal_Iic_pos hν hvpos,
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have hXpos : 0 < interimCtrPoly μ n (ν.real (Iic v)) := interimCtrPoly_pos hμ_nn hμ0 hn hFmem
  have hXmono := monotoneOn_interimCtrPoly_comp hμ hμ_nn ν n
  have hInt : IntervalIntegrable (fun z => interimCtrPoly μ n (ν.real (Iic z))) volume 0 v :=
    hXmono.intervalIntegrable
  have hnonneg : 0 ≤ ∫ z in (0 : ℝ)..v, interimCtrPoly μ n (ν.real (Iic z)) :=
    intervalIntegral.integral_nonneg hv.1 fun _ _ =>
      interimCtrPoly_nonneg hμ_nn n
        ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have hle : ∫ z in (0 : ℝ)..v, interimCtrPoly μ n (ν.real (Iic z)) ≤
      v * interimCtrPoly μ n (ν.real (Iic v)) := by
    have := intervalIntegral.integral_mono_on hv.1 hInt intervalIntegrable_const fun z hz =>
      hXmono hz.2
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using this
  simp only [gfpEquilibriumBid, not_le.2 hvpos, ↓reduceIte]
  exact ⟨sub_nonneg.2 ((div_le_iff₀ hXpos).2 hle), sub_le_self _ (div_nonneg hnonneg hXpos.le)⟩

private theorem gfpEquilibriumBid_pos {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ0 : 0 < slotCtr μ 0) {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {n : ℕ} (hn : 2 ≤ n)
    (hdrop : ∃ m : ℕ, m + 1 < n ∧ slotCtr μ (m + 1) < slotCtr μ m)
    {v : ℝ} (hv : v ∈ Ioc 0 h) :
    0 < gfpEquilibriumBid μ ν n v := by
  have hXmono := monotoneOn_interimCtrPoly_comp hμ hμ_nn ν n
  have hFmem (x : ℝ) : ν.real (Iic x) ∈ Icc 0 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have hXpos : 0 < interimCtrPoly μ n (ν.real (Iic v)) :=
    interimCtrPoly_pos hμ_nn hμ0 (by omega)
      ⟨FirstPrice.hasValueDensity_measureReal_Iic_pos hν hv.1, (hFmem v).2⟩
  have hhalf : v / 2 ∈ Icc 0 h := ⟨by linarith [hv.1], by linarith [hv.1, hv.2]⟩
  have hXlt : interimCtrPoly μ n (ν.real (Iic (v / 2))) < interimCtrPoly μ n (ν.real (Iic v)) :=
    strictMonoOn_interimCtrPoly hμ hμ_nn hn hdrop (hFmem _) (hFmem _)
      (FirstPrice.hasValueDensity_strictMonoOn_measureReal_Iic hν hhalf ⟨hv.1.le, hv.2⟩
        (by linarith [hv.1]))
  have h1 : ∫ z in (0 : ℝ)..v / 2, interimCtrPoly μ n (ν.real (Iic z)) ≤
      (v / 2) * interimCtrPoly μ n (ν.real (Iic (v / 2))) := by
    have := intervalIntegral.integral_mono_on (by linarith [hv.1] : (0 : ℝ) ≤ v / 2)
      (hXmono.intervalIntegrable (μ := volume)) intervalIntegrable_const fun z hz => hXmono hz.2
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using this
  have h2 : ∫ z in (v / 2 : ℝ)..v, interimCtrPoly μ n (ν.real (Iic z)) ≤
      (v / 2) * interimCtrPoly μ n (ν.real (Iic v)) := by
    have := intervalIntegral.integral_mono_on (by linarith [hv.1] : v / 2 ≤ v)
      (hXmono.intervalIntegrable (μ := volume)) intervalIntegrable_const fun z hz => hXmono hz.2
    simpa only [intervalIntegral.integral_const, smul_eq_mul, show v - v / 2 = v / 2 by ring]
      using this
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := v / 2) (c := v)
    (hXmono.intervalIntegrable (μ := volume)) (hXmono.intervalIntegrable (μ := volume))
  have hlt : ∫ z in (0 : ℝ)..v, interimCtrPoly μ n (ν.real (Iic z)) <
      v * interimCtrPoly μ n (ν.real (Iic v)) := by
    have : (v / 2) * interimCtrPoly μ n (ν.real (Iic (v / 2))) <
        (v / 2) * interimCtrPoly μ n (ν.real (Iic v)) :=
      mul_lt_mul_of_pos_left hXlt (by linarith [hv.1])
    linarith
  simp only [gfpEquilibriumBid, not_le.2 hv.1, ↓reduceIte]
  exact sub_pos.2 ((div_lt_iff₀ hXpos).2 hlt)

/-- For `n ≥ 2` bidders and non-constant CTRs, `gfpEquilibriumBid` is strictly increasing on
`[0, h]`. -/
theorem strictMonoOn_gfpEquilibriumBid {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ0 : 0 < slotCtr μ 0) {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {n : ℕ} (hn : 2 ≤ n)
    (hdrop : ∃ m : ℕ, m + 1 < n ∧ slotCtr μ (m + 1) < slotCtr μ m) :
    StrictMonoOn (gfpEquilibriumBid μ ν n) (Icc 0 h) := by
  intro u hu v hv huv
  rcases hu.1.eq_or_lt with rfl | hupos
  · rw [gfpEquilibriumBid_zero]
    exact gfpEquilibriumBid_pos hμ hμ_nn hμ0 hν hn hdrop ⟨huv, hv.2⟩
  have hXmono := monotoneOn_interimCtrPoly_comp hμ hμ_nn ν n
  have hFmem (x : ℝ) : ν.real (Iic x) ∈ Icc 0 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have hXu : 0 < interimCtrPoly μ n (ν.real (Iic u)) :=
    interimCtrPoly_pos hμ_nn hμ0 (by omega)
      ⟨FirstPrice.hasValueDensity_measureReal_Iic_pos hν hupos, (hFmem u).2⟩
  have hXv : 0 < interimCtrPoly μ n (ν.real (Iic v)) :=
    interimCtrPoly_pos hμ_nn hμ0 (by omega)
      ⟨FirstPrice.hasValueDensity_measureReal_Iic_pos hν (hupos.trans huv), (hFmem v).2⟩
  have hXlt : interimCtrPoly μ n (ν.real (Iic u)) < interimCtrPoly μ n (ν.real (Iic v)) :=
    strictMonoOn_interimCtrPoly hμ hμ_nn hn hdrop (hFmem u) (hFmem v)
      (FirstPrice.hasValueDensity_strictMonoOn_measureReal_Iic hν hu hv huv)
  have hIu_pos : 0 < ∫ z in (0 : ℝ)..u, interimCtrPoly μ n (ν.real (Iic z)) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := u / 2) (c := u)
      (hXmono.intervalIntegrable (μ := volume)) (hXmono.intervalIntegrable (μ := volume))
    have h1 : 0 ≤ ∫ z in (0 : ℝ)..u / 2, interimCtrPoly μ n (ν.real (Iic z)) :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
        interimCtrPoly_nonneg hμ_nn n (hFmem _)
    have h2 : (u / 2) * interimCtrPoly μ n (ν.real (Iic (u / 2))) ≤
        ∫ z in (u / 2 : ℝ)..u, interimCtrPoly μ n (ν.real (Iic z)) := by
      have := intervalIntegral.integral_mono_on (by linarith : u / 2 ≤ u) intervalIntegrable_const
        (hXmono.intervalIntegrable (μ := volume)) fun z hz => hXmono hz.1
      simpa only [intervalIntegral.integral_const, smul_eq_mul, show u - u / 2 = u / 2 by ring]
        using this
    have hpos : 0 < (u / 2) * interimCtrPoly μ n (ν.real (Iic (u / 2))) :=
      mul_pos (by linarith) (interimCtrPoly_pos hμ_nn hμ0 (by omega)
        ⟨FirstPrice.hasValueDensity_measureReal_Iic_pos hν (by linarith), (hFmem _).2⟩)
    linarith
  have hIuv : ∫ z in u..v, interimCtrPoly μ n (ν.real (Iic z)) ≤
      (v - u) * interimCtrPoly μ n (ν.real (Iic v)) := by
    have := intervalIntegral.integral_mono_on huv.le (hXmono.intervalIntegrable (μ := volume))
      intervalIntegrable_const fun z hz => hXmono hz.2
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using this
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := u) (c := v)
    (hXmono.intervalIntegrable (μ := volume)) (hXmono.intervalIntegrable (μ := volume))
  simp only [gfpEquilibriumBid, not_le.2 hupos, not_le.2 (hupos.trans huv), ↓reduceIte]
  rw [← hsplit, add_div]
  have hterm1 : (∫ z in u..v, interimCtrPoly μ n (ν.real (Iic z))) /
      interimCtrPoly μ n (ν.real (Iic v)) ≤ v - u :=
    (div_le_iff₀ hXv).2 hIuv
  have hterm2 : (∫ z in (0 : ℝ)..u, interimCtrPoly μ n (ν.real (Iic z))) /
      interimCtrPoly μ n (ν.real (Iic v)) <
      (∫ z in (0 : ℝ)..u, interimCtrPoly μ n (ν.real (Iic z))) /
      interimCtrPoly μ n (ν.real (Iic u)) :=
    div_lt_div_of_pos_left hIu_pos hXu hXlt
  linarith

/-- `gfpEquilibriumBid` is continuous on `[0, h]`. -/
theorem continuousOn_gfpEquilibriumBid {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ0 : 0 < slotCtr μ 0) {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (gfpEquilibriumBid μ ν n) (Icc 0 h) := by
  have hh := (FirstPrice.hasValueDensity_h_pos hν).le
  have hXcont : ContinuousOn (fun v : ℝ => interimCtrPoly μ n (ν.real (Iic v))) (Icc 0 h) :=
    (continuous_interimCtrPoly μ n).comp_continuousOn
      (FirstPrice.hasValueDensity_continuousOn_measureReal_Iic hν)
  have hXmono := monotoneOn_interimCtrPoly_comp hμ hμ_nn ν n
  have hIint : IntegrableOn (fun z : ℝ => interimCtrPoly μ n (ν.real (Iic z))) (uIcc 0 h) volume :=
    uIcc_of_le hh ▸ (intervalIntegrable_iff_integrableOn_Icc_of_le hh).1
      (hXmono.intervalIntegrable (μ := volume))
  have hIcont : ContinuousOn (fun v : ℝ => ∫ z in (0 : ℝ)..v, interimCtrPoly μ n (ν.real (Iic z)))
      (Icc 0 h) :=
    uIcc_of_le hh ▸ intervalIntegral.continuousOn_primitive_interval hIint
  intro v hv
  rcases hv.1.eq_or_lt with rfl | hvpos
  · rw [ContinuousWithinAt, gfpEquilibriumBid_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (continuousWithinAt_id (s := Icc 0 h) (x := 0)) ?_ ?_
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
        (gfpEquilibriumBid_bounds hμ hμ_nn hμ0 hν hn hx).1
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
        (gfpEquilibriumBid_bounds hμ hμ_nn hμ0 hν hn hx).2
  · have hposX : 0 < interimCtrPoly μ n (ν.real (Iic v)) :=
      interimCtrPoly_pos hμ_nn hμ0 hn
        ⟨FirstPrice.hasValueDensity_measureReal_Iic_pos hν hvpos,
          (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
    have hcont_at : ContinuousWithinAt
        (fun x : ℝ => x - (∫ z in (0 : ℝ)..x, interimCtrPoly μ n (ν.real (Iic z))) /
          interimCtrPoly μ n (ν.real (Iic x))) (Icc 0 h) v :=
      continuousWithinAt_id.sub ((hIcont v hv).div (hXcont v hv) hposX.ne')
    refine hcont_at.congr_of_eventuallyEq ?_ (by simp [gfpEquilibriumBid, not_le.2 hvpos])
    have hmem_nhds : Ioi (0 : ℝ) ∈ nhds v := Ioi_mem_nhds hvpos
    filter_upwards [nhdsWithin_le_nhds hmem_nhds] with x hx
    simp only [gfpEquilibriumBid, not_le.2 hx, ↓reduceIte]

/-- **Symmetric i.i.d. Bayes–Nash equilibrium of multi-slot GFP**
([LahaiePennockSaberiVohra2007], §28.3.2, p. 705): for `n ≥ 2` i.i.d. bidders drawn from `ν`
(with density positive on `(0, h)`) and weakly decreasing nonnegative CTRs with `0 < slotCtr μ 0`
and either `k < n` or `(2 ≤ k ∧ StrictAnti μ)`, every bidder playing `gfpEquilibriumBid μ ν n`
is a pure Bayes–Nash equilibrium of `gfpMechanism μ`. -/
theorem isBayesNash_gfpEquilibriumBid {ι : Type*} [Fintype ι] [LinearOrder ι]
    {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i) (hμ0 : 0 < slotCtr μ 0)
    (hcase : k < Fintype.card ι ∨ (2 ≤ k ∧ StrictAnti μ))
    (hn : 2 ≤ Fintype.card ι)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) :
    (gfpMechanism μ).IsBayesNash (fun _ : ι => ν) (fun _ => h)
      (fun _ => gfpEquilibriumBid μ ν (Fintype.card ι)) := by
  have hh := (FirstPrice.hasValueDensity_h_pos hν).le
  have hdrop := exists_slotCtr_drop hμ0 hn hcase
  have hstrict := strictMonoOn_gfpEquilibriumBid hμ hμ_nn hμ0 hν hn hdrop
  have hcont := continuousOn_gfpEquilibriumBid (n := Fintype.card ι) hμ hμ_nn hμ0 hν (by omega)
  let β := gfpEquilibriumBid μ ν (Fintype.card ι)
  rw [Mechanism.isBayesNash_iff]
  intro i
  have hX : ∀ v ∈ Icc 0 h,
      (gfpMechanism μ).interimAllocation (fun _ : ι => ν) (fun _ => β) i (β v) =
        interimCtrPoly μ (Fintype.card ι) (ν.real (Iic v)) := fun v hv =>
    interimAllocation_gfp_of_strictMonoOn μ hν hstrict i hv
  refine ⟨fun v hv => (gfpEquilibriumBid_bounds hμ hμ_nn hμ0 hν (by omega) hv).1, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    dsimp only
    rw [hX u hu, hX v hv]
    exact monotoneOn_interimCtrPoly_comp hμ hμ_nn ν (Fintype.card ι) huv
  · intro v hv
    rw [gfp_interimPayment_eq, gfp_interimPayment_eq, gfpEquilibriumBid_zero, zero_mul, zero_add,
      hX v hv, intervalIntegral.integral_congr fun z hz =>
        hX z ⟨(uIcc_of_le hv.1 ▸ hz).1, (uIcc_of_le hv.1 ▸ hz).2.trans hv.2⟩]
    rcases hv.1.eq_or_lt with rfl | hvpos
    · simp
    · have hXpos : 0 < interimCtrPoly μ (Fintype.card ι) (ν.real (Iic v)) :=
        interimCtrPoly_pos hμ_nn hμ0 (by omega)
          ⟨FirstPrice.hasValueDensity_measureReal_Iic_pos hν hvpos,
            (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
      simp only [gfpEquilibriumBid, not_le.2 hvpos, ↓reduceIte]
      rw [sub_mul, div_mul_cancel₀ _ hXpos.ne']
  · intro v _ z hz
    rcases le_or_gt z (β h) with hzh | hzh
    · have hmem : z ∈ Icc (β 0) (β h) := by
        rw [show β 0 = 0 from gfpEquilibriumBid_zero _ _ _]; exact ⟨hz, hzh⟩
      obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc hh hcont hmem
      exact ⟨w, hw, by rw [hwz]⟩
    · refine ⟨h, ⟨hh, le_rfl⟩, ?_⟩
      rw [gfp_interimPayment_eq, gfp_interimPayment_eq,
        interimAllocation_gfp_of_strictMonoOn_ge μ hν hstrict i hzh.le,
        interimAllocation_gfp_of_strictMonoOn_ge μ hν hstrict i le_rfl]
      nlinarith [hμ0]

/-- **Uniqueness of the strictly increasing symmetric GFP Bayes–Nash equilibrium**: when `k < n`
(so type `0` has interim CTR `0`, or whenever `β 0 = 0`), any strictly increasing symmetric BNE on
`[0, h]` agrees with `gfpEquilibriumBid μ ν n` on `[0, h]`. -/
theorem eq_gfpEquilibriumBid_of_isBayesNash {ι : Type*} [Fintype ι] [LinearOrder ι]
    {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i) (hμ0 : 0 < slotCtr μ 0)
    (hn : 2 ≤ Fintype.card ι)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {β : ℝ → ℝ} (hβ : StrictMonoOn β (Icc 0 h))
    (hBNE : (gfpMechanism μ).IsBayesNash (fun _ : ι => ν) (fun _ => h) (fun _ => β))
    (hβ0_or : β 0 = 0 ∨ k < Fintype.card ι) {v : ℝ} (hv : v ∈ Icc 0 h) :
    β v = gfpEquilibriumBid μ ν (Fintype.card ι) v := by
  have hh := FirstPrice.hasValueDensity_h_pos hν
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hX : ∀ w ∈ Icc 0 h,
      (gfpMechanism μ).interimAllocation (fun _ : ι => ν) (fun _ => β) i (β w) =
        interimCtrPoly μ (Fintype.card ι) (ν.real (Iic w)) := fun w hw =>
    interimAllocation_gfp_of_strictMonoOn μ hν hβ i hw
  have hP0 : (gfpMechanism μ).interimPayment (fun _ : ι => ν) (fun _ => β) i (β 0) = 0 := by
    rw [gfp_interimPayment_eq, hX 0 ⟨le_rfl, hh.le⟩]
    rcases hβ0_or with h0 | hkn
    · rw [h0, zero_mul]
    · have hF0 : ν.real (Iic 0) = 0 := by
        have := hν.nullSingletonClass
        have hnull : ν (Iic 0) = 0 := by
          have hsub : Iic (0 : ℝ) ⊆ ({0} : Set ℝ) ∪ {w | w ∉ Icc 0 h} := fun w hw => by
            by_cases hw0 : w = 0
            · exact Or.inl hw0
            · exact Or.inr fun hmem => hw0 (le_antisymm hw hmem.1)
          exact measure_mono_null hsub
            (measure_union_null (measure_singleton 0) (ae_iff.1 hν.ae_mem))
        rw [measureReal_def, hnull, ENNReal.toReal_zero]
      have hpoly0 : interimCtrPoly μ (Fintype.card ι) 0 = 0 := by
        unfold interimCtrPoly
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hlast : r.val = Fintype.card ι - 1
        · have hnotlt : ¬ r.val < k := by omega
          simp [slotCtr, hnotlt]
        · have hne : Fintype.card ι - 1 - r.val ≠ 0 := by omega
          simp [zero_pow hne]
      rw [hF0, hpoly0, mul_zero]
  have hpos : ∀ w ∈ Ioc 0 h, β w = gfpEquilibriumBid μ ν (Fintype.card ι) w := by
    intro w hw
    have hP := hBNE.interimPayment_eq (i := i) ⟨hw.1.le, hw.2⟩
    rw [gfp_interimPayment_eq, hP0, zero_add, hX w ⟨hw.1.le, hw.2⟩,
      intervalIntegral.integral_congr fun z hz =>
        hX z ⟨(uIcc_of_le hw.1.le ▸ hz).1, (uIcc_of_le hw.1.le ▸ hz).2.trans hw.2⟩] at hP
    have hXpos : 0 < interimCtrPoly μ (Fintype.card ι) (ν.real (Iic w)) :=
      interimCtrPoly_pos hμ_nn hμ0 (by omega)
        ⟨FirstPrice.hasValueDensity_measureReal_Iic_pos hν hw.1,
          (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
    simp only [gfpEquilibriumBid, not_le.2 hw.1, ↓reduceIte]
    rw [eq_sub_iff_add_eq, ← mul_right_inj' hXpos.ne', mul_add, mul_div_cancel₀ _ hXpos.ne']
    linarith
  rcases hv.1.eq_or_lt with rfl | hvpos
  · rw [gfpEquilibriumBid_zero]
    rcases hβ0_or with h0 | _
    · exact h0
    · have h0nn : 0 ≤ β 0 := hBNE.nonneg (i := i) ⟨le_rfl, hh.le⟩
      by_contra hne
      have h0pos : 0 < β 0 := lt_of_le_of_ne h0nn (Ne.symm hne)
      set w := min (β 0) h / 2
      have hwpos : 0 < w := half_pos (lt_min h0pos hh)
      have hwh : w ≤ h := (half_le_self (lt_min h0pos hh).le).trans (min_le_right _ _)
      have hwlt : w < β 0 := (half_lt_self (lt_min h0pos hh)).trans_le (min_le_left _ _)
      have h1 : β 0 < β w := hβ ⟨le_rfl, hh.le⟩ ⟨hwpos.le, hwh⟩ hwpos
      have h2 : β w ≤ w := by
        rw [hpos w ⟨hwpos, hwh⟩]
        exact (gfpEquilibriumBid_bounds hμ hμ_nn hμ0 hν (by omega) ⟨hwpos.le, hwh⟩).2
      linarith
  · exact hpos v ⟨hvpos, hv.2⟩

/-- **Ex-post allocative efficiency of the symmetric GFP Bayes–Nash equilibrium**
([LahaiePennockSaberiVohra2007], §28.3.2, p. 705): for every valuation profile `v` in `[0, h]^n`,
the equilibrium bid profile `gfpEquilibriumBid μ ν n ∘ v` induces the exact same slot assignment as
truthful ranking and maximizes social welfare `welfare μ v`. -/
theorem gfpEquilibriumBid_isOptimal {ι : Type*} [Fintype ι] [LinearOrder ι]
    (hk : k ≤ Fintype.card ι) {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ0 : 0 < slotCtr μ 0) (hcase : k < Fintype.card ι ∨ (2 ≤ k ∧ StrictAnti μ))
    (hn : 2 ≤ Fintype.card ι)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) {v : ι → ℝ} (hv : ∀ j, v j ∈ Icc 0 h) :
    gfpAssign hk (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) = gfpAssign hk v ∧
    IsOptimal μ v (gfpAssign hk (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j))) := by
  have hstrict := strictMonoOn_gfpEquilibriumBid hμ hμ_nn hμ0 hν hn
    (exists_slotCtr_drop hμ0 hn hcase)
  have heq : gfpAssign hk (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) =
      gfpAssign hk v := by
    ext i
    rw [gfpAssign_eq_iff, bidRank_comp_strictMonoOn hstrict hv, bidRank_gfpAssign]
  exact ⟨heq, heq ▸ (isAssortative_gfpAssign hk v).isOptimal hμ hμ_nn⟩

/-- **Bayesian non-truthfulness of multi-slot GFP** ([LahaiePennockSaberiVohra2007], §28.3.1,
p. 704): with `n ≥ 2` i.i.d. bidders and `0 < slotCtr μ 0`, truthful bidding is not a Bayes–Nash
equilibrium of `gfpMechanism μ` (type `h` gets interim utility `0` by bidding `h`, and strictly
positive utility by shading its bid to `h / 2`). -/
theorem not_isBayesNash_gfp_id {ι : Type*} [Fintype ι] [LinearOrder ι]
    {μ : Fin k → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ0 : 0 < slotCtr μ 0)
    (hn : 2 ≤ Fintype.card ι) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → NNReal} {h : ℝ} (hν : HasValueDensity ν f h) :
    ¬ (gfpMechanism μ).IsBayesNash (fun _ : ι => ν) (fun _ => h) (fun _ v => v) := by
  intro hBNE
  have hh := FirstPrice.hasValueDensity_h_pos hν
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hdev := (hBNE i h ⟨hh.le, le_rfl⟩).2 (h / 2) (by linarith)
  rw [gfp_interimPayment_eq, gfp_interimPayment_eq] at hdev
  have hXhalf : (gfpMechanism μ).interimAllocation (fun _ : ι => ν) (fun _ v => v) i (h / 2) =
      interimCtrPoly μ (Fintype.card ι) (ν.real (Iic (h / 2))) :=
    interimAllocation_gfp_of_strictMonoOn μ hν (strictMono_id.strictMonoOn _) i
      ⟨by linarith, by linarith⟩
  have hpos : 0 < interimCtrPoly μ (Fintype.card ι) (ν.real (Iic (h / 2))) :=
    interimCtrPoly_pos hμ_nn hμ0 (by omega)
      ⟨FirstPrice.hasValueDensity_measureReal_Iic_pos hν (by linarith),
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  rw [hXhalf] at hdev
  nlinarith

/-- Integrability of GFP equilibrium payments under any i.i.d. prior with density on `[0, h]`. -/
theorem integrable_payment_gfpEquilibriumBid {ι : Type*} [Fintype ι] [LinearOrder ι]
    {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i) (hμ0 : 0 < slotCtr μ 0)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) (i : ι) :
    Integrable (fun v : ι → ℝ =>
        (gfpMechanism μ).payment (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) i)
      (Measure.pi fun _ : ι => ν) := by
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have hm_alloc : Measurable fun v : ι → ℝ =>
      gfpAllocation μ (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) i :=
    (measurable_gfpAllocation μ i).comp
      (measurable_pi_iff.2 fun j =>
        (measurable_gfpEquilibriumBid μ ν _).comp (measurable_pi_apply j))
  refine Integrable.of_bound
    (((measurable_gfpEquilibriumBid μ ν _).comp (measurable_pi_apply i)).mul
      hm_alloc).aestronglyMeasurable
    (h * slotCtr μ 0) ?_
  filter_upwards [ae_mem_box fun _ : ι => hν] with v hv
  have hb := gfpEquilibriumBid_bounds hμ hμ_nn hμ0 hν hn (hv i)
  have ha_nn : 0 ≤ gfpAllocation μ (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) i :=
    slotCtr_nonneg hμ_nn _
  have ha_le : gfpAllocation μ (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) i ≤
      slotCtr μ 0 := slotCtr_antitone hμ hμ_nn (Nat.zero_le _)
  dsimp only [gfpMechanism]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 ha_nn)]
  exact mul_le_mul (hb.2.trans (hv i).2) ha_le ha_nn (FirstPrice.hasValueDensity_h_pos hν).le

/-- **Revenue equivalence of multi-slot GFP with Myerson's DSIC slot auction**
([LahaiePennockSaberiVohra2007], §28.3.2, p. 705): for `n ≥ 2` i.i.d. bidders with density on
`[0, h]`, the expected revenue of GFP in its symmetric Bayes–Nash equilibrium equals the expected
revenue of the normalized DSIC Myerson slot auction `SingleParameter.myerson (gfpAllocation μ)`. -/
theorem integral_sum_payment_gfpEquilibriumBid_eq_myerson {ι : Type*} [Fintype ι] [LinearOrder ι]
    {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i) (hμ0 : 0 < slotCtr μ 0)
    (hcase : k < Fintype.card ι ∨ (2 ≤ k ∧ StrictAnti μ)) (hn : 2 ≤ Fintype.card ι)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) :
    ∫ v, ∑ i, (gfpMechanism μ).payment (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) i
        ∂Measure.pi (fun _ : ι => ν) =
      ∫ v, ∑ i, (SingleParameter.myerson (gfpAllocation μ)).payment v i
        ∂Measure.pi (fun _ : ι => ν) := by
  have hBNE := isBayesNash_gfpEquilibriumBid hμ hμ_nn hμ0 hcase hn hν
  have hstrict := strictMonoOn_gfpEquilibriumBid hμ hμ_nn hμ0 hν hn
    (exists_slotCtr_drop hμ0 hn hcase)
  have hB : ∀ b : ι → ℝ, 0 ≤ b → ∀ i, |gfpAllocation μ b i| ≤ slotCtr μ 0 := fun b _ i => by
    dsimp only [gfpAllocation]
    rw [abs_of_nonneg (slotCtr_nonneg hμ_nn _)]
    exact slotCtr_antitone hμ hμ_nn (Nat.zero_le _)
  have hmx : ∀ i, Measurable fun v : ι → ℝ =>
      gfpAllocation μ (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) i := fun i =>
    (measurable_gfpAllocation μ i).comp
      (measurable_pi_iff.2 fun j =>
        (measurable_gfpEquilibriumBid μ ν _).comp (measurable_pi_apply j))
  rw [hBNE.integral_sum_payment_eq (fun _ => hν)
      (integrable_payment_gfpEquilibriumBid hμ hμ_nn hμ0 hν) hmx hB,
    (SingleParameter.myerson_isDSIC (isMonotone_gfpAllocation hμ hμ_nn)).integral_sum_payment_eq
      (SingleParameter.myerson_isNormalized _) (fun _ => hν) (measurable_gfpAllocation μ) hB]
  simp only [gfp_interimPayment_eq, gfpEquilibriumBid_zero, zero_mul, Finset.sum_const_zero,
    zero_add]
  refine integral_congr_ae ((ae_mem_box fun _ : ι => hν).mono fun v hv => ?_)
  refine Finset.sum_congr rfl fun i _ => congrArg (virtualValue ν f (v i) * ·) ?_
  dsimp only [gfpMechanism, SingleParameter.myerson, gfpAllocation]
  rw [bidRank_comp_strictMonoOn hstrict hv i]

/-- Under pairwise distinct values, the assortative assignment `Fin k ↪ ι` is unique. -/
private theorem eq_gfpAssign_of_isAssortative_injective {ι : Type*} [Fintype ι] [LinearOrder ι]
    (hk : k ≤ Fintype.card ι) {v : ι → ℝ} (hinj : Function.Injective v)
    {σ : Fin k ↪ ι} (hσ : IsAssortative v σ) : σ = gfpAssign hk v := by
  ext i
  rw [eq_comm, gfpAssign_eq_iff]
  open Classical in
  have hfilt : (Finset.univ.filter fun j : ι => v (σ i) < v j ∨ (v j = v (σ i) ∧ j < σ i)) =
      (Finset.Iio i).map σ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro (hlt | ⟨heq, hji⟩)
      · by_cases hjr : j ∈ Set.range σ
        · obtain ⟨r, rfl⟩ := hjr
          refine ⟨r, ?_, rfl⟩
          by_contra hnot
          exact hlt.not_ge (hσ.antitone (le_of_not_gt hnot))
        · exact absurd hlt (hσ.unassigned_le i j hjr).not_gt
      · exact absurd (hinj heq) hji.ne
    · rintro ⟨r, hri, rfl⟩
      exact Or.inl
        (lt_of_le_of_ne (hσ.antitone hri.le) (fun h => hri.ne (σ.injective (hinj h.symm))))
  simp only [bidRank, hfilt, Finset.card_map, Fin.card_Iio]

/-- For an i.i.d. prior with density, almost every valuation profile has pairwise distinct
entries. -/
private theorem ae_injective_of_hasValueDensity {ι : Type*} [Fintype ι]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν f h) :
    ∀ᵐ v : ι → ℝ ∂Measure.pi (fun _ : ι => ν), Function.Injective v := by
  classical
  have := hν.nullSingletonClass
  have hpair : ∀ a b : ι, a ≠ b → ∀ᵐ v : ι → ℝ ∂Measure.pi (fun _ : ι => ν), v a ≠ v b := by
    intro a b hab
    let D : Set (ι → ℝ) := {v | v a = v b}
    have hD_meas : MeasurableSet D :=
      measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)
    have hD_int : Integrable (D.indicator (1 : (ι → ℝ) → ℝ)) (Measure.pi fun _ : ι => ν) :=
      (integrable_const (1 : ℝ)).indicator hD_meas
    have hreal : (Measure.pi fun _ : ι => ν).real D = 0 := by
      rw [← integral_indicator_one hD_meas, ← integral_integral_update (fun _ : ι => ν) hD_int a]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)
      have hline : (fun z : ℝ => D.indicator (1 : (ι → ℝ) → ℝ) (Function.update v a z)) =
          ({v b} : Set ℝ).indicator (1 : ℝ → ℝ) := by
        funext z
        simp only [D, Set.indicator, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          Function.update_self, Function.update_of_ne hab.symm, Pi.one_apply]
      dsimp only
      rw [hline, integral_indicator_one (measurableSet_singleton _), measureReal_def,
        measure_singleton, ENNReal.toReal_zero, Pi.zero_apply]
    have hzero : (Measure.pi fun _ : ι => ν) D = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top _ _)
    exact ae_iff.2 (by simpa [D] using hzero)
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 fun b =>
    (ae_all_iff.2 fun hab : a ≠ b => hpair a b hab)] with v hv a b hab
  by_contra hne
  exact hv a b hne hab

/-- **Revenue equivalence of multi-slot GFP with the VCG mechanism**
([LahaiePennockSaberiVohra2007], §28.3.2, p. 705): for `n ≥ 2` i.i.d. bidders with density on
`[0, h]`, `k ≤ n` slots with strictly decreasing positive CTRs, and *any* welfare-maximizing
outcome rule `f` on `Fin k ↪ ι`, the expected revenue of GFP in its symmetric Bayes–Nash
equilibrium equals the expected revenue of `Cslib.GameTheory.Mechanism.vcg f` (and equals the
expected sum of minimal locally envy-free slot prices `minEnvyFreePrice`). -/
theorem integral_sum_payment_gfpEquilibriumBid_eq_vcg {ι : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype (Fin k ↪ ι)] [Nonempty (Fin k ↪ ι)]
    (hk : k ≤ Fintype.card ι) {μ : Fin k → ℝ} (hμ : StrictAnti μ) (hμ_pos : ∀ i, 0 < μ i)
    (hcase : k < Fintype.card ι ∨ 2 ≤ k) (hn : 2 ≤ Fintype.card ι)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {fd : ℝ → NNReal} {h : ℝ}
    (hν : HasValueDensity ν fd h)
    (f : (ι → (Fin k ↪ ι) → ℝ) → Fin k ↪ ι)
    (hf : ∀ (p : ι → (Fin k ↪ ι) → ℝ) (ω : Fin k ↪ ι), ∑ j, p j ω ≤ ∑ j, p j (f p)) :
    ∫ v, ∑ i, (gfpMechanism μ).payment (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) i
        ∂Measure.pi (fun _ : ι => ν) =
      ∫ v, ∑ i, (Cslib.GameTheory.Mechanism.vcg f).payment
          (Cslib.GameTheory.Mechanism.linearProfile (slotAlloc μ) v) i
        ∂Measure.pi (fun _ : ι => ν) := by
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i => (hμ_pos i).le
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hL : ∀ v : ι → ℝ, ∑ i, (gfpMechanism μ).payment
        (fun j => gfpEquilibriumBid μ ν (Fintype.card ι) (v j)) i = 0 := fun v =>
      Finset.sum_eq_zero fun i _ => by simp [gfpMechanism, gfpAllocation, slotCtr]
    have hR : ∀ v : ι → ℝ, (∀ j, 0 ≤ v j) →
        ∑ i, (Cslib.GameTheory.Mechanism.vcg f).payment
          (Cslib.GameTheory.Mechanism.linearProfile (slotAlloc μ) v) i = 0 := fun v hv =>
      Finset.sum_eq_zero fun i _ =>
        vcg_payment_unassigned_eq_zero f rfl ⟨fun a => a.elim0, fun a => a.elim0⟩
          hμ.antitone hμ_nn hv fun ⟨r, _⟩ => r.elim0
    rw [integral_congr_ae (Filter.Eventually.of_forall hL), integral_zero,
      integral_congr_ae ((ae_nonneg fun _ : ι => hν).mono hR), integral_zero]
  have hμ0 : 0 < slotCtr μ 0 := by simp [slotCtr, hk0, hμ_pos ⟨0, hk0⟩]
  have hcase' : k < Fintype.card ι ∨ (2 ≤ k ∧ StrictAnti μ) :=
    hcase.imp id fun hk2 => ⟨hk2, hμ⟩
  rw [integral_sum_payment_gfpEquilibriumBid_eq_myerson hμ.antitone hμ_nn hμ0 hcase' hn hν]
  -- `vcg f` run on linear valuations is DSIC and normalized, hence agrees with Myerson payment.
  let M : SingleParameter.Mechanism ι :=
    (Cslib.GameTheory.Mechanism.vcg f).toSingleParameter (slotAlloc μ)
  have hM_dsic : M.IsDSIC :=
    (Cslib.GameTheory.Mechanism.vcg_isDSIC hf).toSingleParameter (slotAlloc μ)
  have hM_opt : ∀ (b : ι → ℝ),
      IsOptimal μ b (f (Cslib.GameTheory.Mechanism.linearProfile (slotAlloc μ) b)) := by
    intro b τ
    have h := hf (Cslib.GameTheory.Mechanism.linearProfile (slotAlloc μ) b) τ
    simp only [Cslib.GameTheory.Mechanism.linearProfile_apply,
      Cslib.GameTheory.Mechanism.linearValuation_apply] at h
    have hL : ∑ j, b j * slotAlloc μ τ j = welfare μ b τ := by
      simpa only [mul_comm] using sum_slotAlloc_mul μ b τ
    have hR :
        ∑ j, b j * slotAlloc μ (f (Cslib.GameTheory.Mechanism.linearProfile (slotAlloc μ) b)) j =
          welfare μ b (f (Cslib.GameTheory.Mechanism.linearProfile (slotAlloc μ) b)) := by
      simpa only [mul_comm] using sum_slotAlloc_mul μ b _
    linarith
  have hM_norm : M.IsNormalized := by
    intro i b hb
    let b' := Function.update b i 0
    have hb' : ∀ j, 0 ≤ b' j :=
      (Function.forall_update_iff b fun _ a => 0 ≤ a).2 ⟨le_rfl, fun j _ => hb j⟩
    let σ' := f (Cslib.GameTheory.Mechanism.linearProfile (slotAlloc μ) b')
    have hσ' : IsAssortative b' σ' := (hM_opt b').isAssortative hμ hμ_pos
    change (Cslib.GameTheory.Mechanism.vcg f).payment
      (Cslib.GameTheory.Mechanism.linearProfile (slotAlloc μ) b') i = 0
    by_cases hir : i ∈ Set.range σ'
    · obtain ⟨t, ht⟩ := hir
      rw [← ht, vcg_payment_slot_eq_minEnvyFreePrice f rfl hσ' hμ.antitone hμ_nn hb' t,
        minEnvyFreePrice_eq_sum]
      refine Finset.sum_eq_zero fun r hr => ?_
      have htr : t ≤ r := Finset.mem_Ici.mp hr
      have hnext0 : nextSlotValue b' σ' (maxUnassignedValue b' σ') r = 0 := by
        unfold nextSlotValue
        split_ifs with hsucc
        · have hle : b' (σ' ⟨r.val + 1, hsucc⟩) ≤ b' (σ' t) :=
            hσ'.antitone (Nat.le_succ_of_le htr)
          have h0 : b' (σ' t) = 0 := ht ▸ Function.update_self i 0 b
          exact le_antisymm (h0 ▸ hle) (hb' _)
        · refine le_antisymm (maxUnassignedValue_le (fun _ j hj => ?_) (fun _ => le_rfl))
            (maxUnassignedValue_nonneg hb' σ')
          have h0 : b' (σ' t) = 0 := ht ▸ Function.update_self i 0 b
          exact h0 ▸ hσ'.unassigned_le t j hj
      rw [hnext0, mul_zero]
    · exact vcg_payment_unassigned_eq_zero f rfl hσ' hμ.antitone hμ_nn hb' hir
  refine integral_congr_ae
    (((ae_nonneg fun _ : ι => hν).and (ae_injective_of_hasValueDensity hν)).mono
      fun v ⟨hv_nn, hv_inj⟩ => ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpay_eq : M.payment v i = myersonPayment M.allocation v i :=
    hM_dsic.payment_eq_myersonPayment hM_norm i hv_nn
  change myersonPayment (gfpAllocation μ) v i = M.payment v i
  rw [hpay_eq]
  have hf_eq : f (Cslib.GameTheory.Mechanism.linearProfile (slotAlloc μ) v) = gfpAssign hk v :=
    eq_gfpAssign_of_isAssortative_injective hk hv_inj ((hM_opt v).isAssortative hμ hμ_pos)
  have htop_eq : M.allocation v i = gfpAllocation μ v i := by
    change slotAlloc μ (f (Cslib.GameTheory.Mechanism.linearProfile (slotAlloc μ) v)) i = _
    rw [hf_eq, ← gfpAllocation_eq_slotAlloc hk]
  simp only [myersonPayment, htop_eq]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hfin : ((Finset.univ.erase i).image v : Set ℝ).Finite := Finset.finite_toSet _
  have hnull : volume ((Finset.univ.erase i).image v : Set ℝ) = 0 := hfin.measure_zero volume
  have hae_z : ∀ᵐ z : ℝ ∂volume, z ∉ ((Finset.univ.erase i).image v : Set ℝ) := by
    rw [ae_iff]
    convert hnull using 2
    ext z
    simp only [Set.mem_ofPred_eq, Classical.not_not]
  filter_upwards [hae_z] with z hz _
  have hinj_z : Function.Injective (Function.update v i z) := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · subst ha
      rw [Function.update_self, Function.update_of_ne hb] at hab
      exact absurd (Finset.mem_coe.2
        (Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩, hab.symm⟩)) hz
    · subst hb
      rw [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd (Finset.mem_coe.2
        (Finset.mem_image.2 ⟨a, Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩, hab⟩)) hz
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hv_inj hab
  have hfz := eq_gfpAssign_of_isAssortative_injective hk hinj_z
    ((hM_opt (Function.update v i z)).isAssortative hμ hμ_pos)
  change gfpAllocation μ (Function.update v i z) i =
    slotAlloc μ
      (f (Cslib.GameTheory.Mechanism.linearProfile (slotAlloc μ) (Function.update v i z))) i
  rw [hfz, gfpAllocation_eq_slotAlloc hk]

end BayesianGFP

end Cslib.GameTheory.SponsoredSearch
