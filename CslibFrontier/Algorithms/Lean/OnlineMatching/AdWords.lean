/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Online budgeted ad allocation (AdWords): Greedy and MSVV

This module formalizes the online budgeted ad allocation (AdWords) problem from
[Lahaie, Pennock, Saberi, and Vohra, *Sponsored Search Auctions*,
§28.4.1][LahaiePennockSaberiVohra2007] (pp. 707–711 and Exercise 28.6, p. 716):

* the offline fractional linear program relaxation (28.11) and its dual, weak duality,
  complementary slackness, and the equivalence between the keyword-multiplicity form (demands `r_i`)
  and the unit-demand arrival-sequence form (`r_t = 1`);
* the **Greedy** online algorithm in both truncated-spend (`greedyTruncRule`, capped bid
  `min (q j) (B j - s j)`, exact `1 / 2`-competitive whenever `b t j ≤ B j` with no small-bid
  assumption) and all-or-nothing (`greedyAllOrNothingRule`, reject if `s j + q j > B j`, exact
  `(1 - R) / (2 - R)`-competitive whenever `b t j ≤ R * B j` and `0 ≤ R ≤ 1`) models, plus the
  tight two-bidder worst-case family from p. 709;
* **Algorithm 1 (MSVV)** scaling bids by `φ(x) = 1 - exp (x - 1)` in both truncated-spend
  (`msvvTruncRule`, `(1 - exp (-1)) * exp (-R)`-competitive for all `R ≥ 0`) and all-or-nothing
  (`msvvAllOrNothingRule`, `(1 - exp (-1)) * (1 - R) * exp (-R)`-competitive for `0 ≤ R ≤ 1`)
  models, proved against arbitrary fractional LP solutions **without** assuming that `OPT` exhausts
  budgets (Exercise 28.6, p. 716), together with the `Filter.Tendsto` limits `→ 1 - exp (-1)` as
  `R → 0`;
* the continuous trade-off inequality (`msvvTrunc_tradeoff`, the continuous analogue of Lemma 28.4,
  display (28.13), p. 710) and the discrete `k`-bucket geometric-series step (`discretePhi_tradeoff`
  and `tendsto_discretePhi_zero`, displays (28.12)–(28.13), pp. 710–711).

## Model

An advertiser set `ι` (`[Fintype ι] [LinearOrder ι]`) has budgets `budget : ι → ℝ` (assumed
strictly positive in the competitive-ratio theorems). A keyword LP `LP κ ι` records bids
`bid : κ → ι → ℝ`, budgets `budget : ι → ℝ`, and keyword demands `demand : κ → ℝ`. Given a finite
query arrival sequence `b : Fin T → ι → ℝ`, the deterministic online algorithms maintain cumulative
spending `spent : ι → ℝ` via a shared step-runner (`spentAt`) and tie-break maximal scores toward
the smallest advertiser in `ι` using `argmaxOver`.

Because the online problem here deals with real-valued revenue maximization against a fractional LP
relaxation weighted by `Real.exp`, it is kept separate from `Cslib.DataStructure.Online.Problem`,
which models integer (`ℕ`-valued) step-cost minimization.

## Source mapping and discrepancies verified on the page images

Every locator below was verified on rendered page images of [LahaiePennockSaberiVohra2007]:

* **LP (28.11) and dual** (§28.4.1, p. 708): `LP`, `LP.IsPrimalFeasible`, `LP.IsDualFeasible`,
  `LP.primalObj_le_dualObj`, and `LP.complementarySlackness`.
* **Greedy `1/2` ratio** (§28.4.1, p. 709): without bounding `b t j ≤ B j`, the fractional LP
  (28.11) has integrality gap `n` (a single query where `n` unit-budget bidders each bid `n` has LP
  value `n` via `x t j = 1 / n`, while any online allocation collects at most `1`). With
  `b t j ≤ B j`, capped-bid truncated greedy achieves exact `1 / 2` (`greedyTrunc_competitive`).
  All-or-nothing greedy achieves the sharper bound `(1 - R) / (2 - R) ≥ (1 - R) / 2` under
  `b t j ≤ R * B j` and `0 ≤ R ≤ 1` (`greedyAllOrNothing_competitive`).
* **Two-bidder greedy example** (§28.4.1, p. 709): with `B₁ = B₂ = 2`, `b₁₁ = 2`, `b₁₂ = 2 - ε`,
  `b₂₁ = 2`, `b₂₂ = ε` (`0 < ε < 2`), the book states greedy earns `2 + ε` and that assigning
  query 2 to bidder 1 and query 1 to bidder 2 yields `4`. The true sum is `2 + (2 - ε) = 4 - ε`
  (certified optimal by a dual witness for `0 < ε ≤ 1`; for `1 < ε < 2`, `2 + ε > 4 - ε`). The
  ratio `(2 + ε) / (4 - ε)` still converges to `1 / 2` as `ε → 0`.
* **Algorithm 1 & Theorem 28.3 (upper bound half)** (§28.4.1, pp. 709–711) and **Exercise 28.6**
  (p. 716): the proof sketch in the book introduces discrete `k`-buckets `Φ(s)` (28.12) and assumes
  that the optimal solution exhausts all budgets; in addition, the second line of the aligned sum
  display on p. 710 prints `∑_{j=0}^i Φ(i)` where `∑_{j=0}^i Φ(j)` is intended. Here
  `msvvTrunc_competitive` and `msvvAllOrNothing_competitive` give exact, non-asymptotic finite-bid
  proofs via the continuous exponential primal-dual potential `β_j(f) = (exp f - 1) / (exp 1 - 1)`
  (without assuming budget exhaustion or `k`-discretization rounding).

## Open work and limitations

* **No optimality lower bound:** the remark preceding Theorem 28.3 on p. 709 ("no deterministic or
  randomized algorithm can achieve a better competitive ratio") is **not** formalized here; only
  the competitive-ratio guarantee (revenue lower bound) for Algorithm 1 is proved. The matching
  lower bound stays open under issue `#7789`.
* **No running-time claim:** the algorithms are pure noncomputable functions over `ℝ` using
  `Real.exp`; no Word-RAM or Turing-machine time bound is asserted.

## Main definitions

* `Cslib.Algorithms.Lean.OnlineMatching.AdWords.LP`: the offline LP relaxation (28.11), with
  `LP.IsPrimalFeasible`, `LP.IsDualFeasible`, `LP.primalObj`, `LP.dualObj`, `LP.unit`, and
  `LP.countLP`.
* `Cslib.Algorithms.Lean.OnlineMatching.AdWords.StepResult`, `argmaxOver`, `spentAt`, `finalSpent`,
  `revenue`, `choiceAt`, `paymentAt`: shared deterministic sequential allocation runner.
* `Cslib.Algorithms.Lean.OnlineMatching.AdWords.StepSafe`: feasible charges, including zero
  payment on unallocated queries. `StepSafe.revenue_eq_sum` relates the report to actual spend.
* `Cslib.Algorithms.Lean.OnlineMatching.AdWords.msvvWeight`: the discount function
  `φ(x) = 1 - Real.exp (x - 1)`.
* `Cslib.Algorithms.Lean.OnlineMatching.AdWords.greedyTruncRule`, `greedyAllOrNothingRule`,
  `msvvTruncRule`, `msvvAllOrNothingRule`: the four online allocation rules.
* `Cslib.Algorithms.Lean.OnlineMatching.AdWords.discretePhi`: the discrete tradeoff function
  `Φ(s) = 1 - (1 - 1 / k) ^ (k - s)` (display (28.12), p. 710).

## Main results

* `LP.primalObj_le_dualObj`: weak duality for Eq. (28.11).
* `LP.complementarySlackness`: complementary slackness at primal–dual optimality (p. 708).
* `LP.exists_unitPrimal_of_countLP`: correspondence between the keyword-frequency LP and the
  unit-demand arrival-sequence LP.
* `greedyTrunc_competitive`, `greedyAllOrNothing_competitive`: competitive ratios for Greedy
  (`1 / 2` exact; `(1 - R) / (2 - R)` all-or-nothing).
* `greedy_two_bidder_example`, `tendsto_two_bidder_ratio`: tight two-bidder instance (p. 709).
* `msvvTrunc_tradeoff`: continuous trade-off inequality (analogue of Lemma 28.4, display (28.13)).
* `msvvTrunc_competitive`, `msvvTrunc_competitive_countLP`: exact `(1 - exp (-1)) * exp (-R)`
  revenue guarantee for MSVV Algorithm 1 (truncated spend), including Exercise 28.6.
* `msvvAllOrNothing_competitive`, `msvvAllOrNothing_competitive_countLP`: exact
  `(1 - exp (-1)) * (1 - R) * exp (-R)` revenue guarantee for MSVV Algorithm 1 (all-or-nothing),
  including Exercise 28.6.
* `tendsto_greedyAllOrNothing_factor`, `tendsto_msvvTrunc_factor`,
  `tendsto_msvvAllOrNothing_factor`: small-bid asymptotic limits as `R → 0`.
* `discretePhi_tradeoff`, `discretePhi_tradeoff_zero`, `tendsto_discretePhi_zero`: the discrete
  geometric-series step of NRTV pp. 710–711 and its limit `1 - exp (-1)`.

## References

* [S. Lahaie, D. M. Pennock, A. Saberi, and R. V. Vohra, *Sponsored Search Auctions*, Ch. 28 in
  *Algorithmic Game Theory*][LahaiePennockSaberiVohra2007]
-/

public section

namespace Cslib.Algorithms.Lean.OnlineMatching.AdWords

open Finset

/-! ### Offline fractional LP relaxation (NRTV Eq. 28.11) -/

/-- The offline fractional linear program for the online budgeted ad allocation problem
([LahaiePennockSaberiVohra2007], §28.4.1, Eq. (28.11), p. 708): keywords `κ` with arrival
frequencies `demand`, advertisers `ι` with budgets `budget`, and bid matrix `bid`. -/
structure LP (κ ι : Type*) where
  /-- Advertiser bids: `bid i j` is advertiser `j`'s bid for one query of keyword `i`. -/
  bid : κ → ι → ℝ
  /-- Advertiser budgets `B_j`. -/
  budget : ι → ℝ
  /-- Keyword frequencies (number of queries) `r_i`. -/
  demand : κ → ℝ

namespace LP

section Core

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Primal feasibility for the fractional allocation `x : κ → ι → ℝ` in
[LahaiePennockSaberiVohra2007], Eq. (28.11), p. 708. -/
structure IsPrimalFeasible (lp : LP κ ι) (x : κ → ι → ℝ) : Prop where
  /-- Nonnegativity: `x i j ≥ 0`. -/
  nonneg : ∀ i j, 0 ≤ x i j
  /-- Demand cap: total allocation of keyword `i` is at most `demand i`. -/
  demand_le : ∀ i, ∑ j, x i j ≤ lp.demand i
  /-- Budget cap: total charge to advertiser `j` is at most `budget j`. -/
  budget_le : ∀ j, ∑ i, lp.bid i j * x i j ≤ lp.budget j

/-- Dual feasibility for `(α, β)` in the dual of [LahaiePennockSaberiVohra2007], Eq. (28.11),
p. 708. -/
structure IsDualFeasible (lp : LP κ ι) (α : κ → ℝ) (β : ι → ℝ) : Prop where
  /-- Nonnegativity of keyword shadow prices `α i ≥ 0`. -/
  alpha_nonneg : ∀ i, 0 ≤ α i
  /-- Nonnegativity of budget shadow prices `β j ≥ 0`. -/
  beta_nonneg : ∀ j, 0 ≤ β j
  /-- Dual covering constraint: `α i + bid i j * β j ≥ bid i j`. -/
  bid_le : ∀ i j, lp.bid i j ≤ α i + lp.bid i j * β j

/-- Primal objective `∑ i, ∑ j, bid i j * x i j` of Eq. (28.11). -/
@[expose] def primalObj (lp : LP κ ι) (x : κ → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, lp.bid i j * x i j

/-- Dual objective `∑ j, budget j * β j + ∑ i, demand i * α i` of the dual of Eq. (28.11). -/
@[expose] def dualObj (lp : LP κ ι) (α : κ → ℝ) (β : ι → ℝ) : ℝ :=
  ∑ j, lp.budget j * β j + ∑ i, lp.demand i * α i

private theorem dual_sum_le_dualObj {lp : LP κ ι} {x : κ → ι → ℝ} {α : κ → ℝ} {β : ι → ℝ}
    (hx : lp.IsPrimalFeasible x) (hd : lp.IsDualFeasible α β) :
    ∑ i, ∑ j, (α i + lp.bid i j * β j) * x i j ≤ lp.dualObj α β := by
  simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_right_comm _ (β _)]
  rw [add_comm, Finset.sum_comm, dualObj]
  simp_rw [← Finset.sum_mul, mul_comm (α _)]
  exact add_le_add
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hx.budget_le j) (hd.beta_nonneg j))
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hx.demand_le i) (hd.alpha_nonneg i))

/-- **Weak duality** for the AdWords LP relaxation Eq. (28.11)
([LahaiePennockSaberiVohra2007], §28.4.1, p. 708). -/
theorem primalObj_le_dualObj {lp : LP κ ι} {x : κ → ι → ℝ} {α : κ → ℝ} {β : ι → ℝ}
    (hx : lp.IsPrimalFeasible x) (hd : lp.IsDualFeasible α β) :
    lp.primalObj x ≤ lp.dualObj α β :=
  (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hd.bid_le i j) (hx.nonneg i j)).trans
    (dual_sum_le_dualObj hx hd)

/-- **Complementary slackness** for Eq. (28.11) ([LahaiePennockSaberiVohra2007], §28.4.1, p. 708):
at primal–dual equality `primalObj x = dualObj α β`, every pair `(i, j)` with `x i j > 0`
satisfies `(1 - β j) * bid i j = α i` and maximizes `(1 - β k) * bid i k` over all advertisers
`k`. -/
theorem complementarySlackness {lp : LP κ ι} {x : κ → ι → ℝ} {α : κ → ℝ} {β : ι → ℝ}
    (hx : lp.IsPrimalFeasible x) (hd : lp.IsDualFeasible α β)
    (heq : lp.primalObj x = lp.dualObj α β) {i : κ} {j : ι} (hxpos : 0 < x i j) :
    (1 - β j) * lp.bid i j = α i ∧ ∀ k, (1 - β k) * lp.bid i k ≤ (1 - β j) * lp.bid i j := by
  have hpt (i' : κ) (j' : ι) : lp.bid i' j' * x i' j' ≤ (α i' + lp.bid i' j' * β j') * x i' j' :=
    mul_le_mul_of_nonneg_right (hd.bid_le i' j') (hx.nonneg i' j')
  have htight := mul_right_cancel₀ hxpos.ne'
    ((Finset.sum_eq_sum_iff_of_le fun j' _ => hpt i j').mp
      ((Finset.sum_eq_sum_iff_of_le fun i' _ => Finset.sum_le_sum fun j' _ => hpt i' j').mp
        (le_antisymm (Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ => hpt i' j')
          ((dual_sum_le_dualObj hx hd).trans_eq heq.symm)) i (mem_univ i)) j (mem_univ j))
  exact ⟨by linarith, fun k => by linarith [hd.bid_le i k]⟩

end Core

/-- The unit-demand LP instance for a stream of `T` arriving queries with per-query bids
`bid : Fin T → ι → ℝ` (`demand t = 1` for every `t : Fin T`). -/
@[expose] def unit {T : ℕ} {ι : Type*} (bid : Fin T → ι → ℝ) (budget : ι → ℝ) :
    LP (Fin T) ι where
  bid := bid
  budget := budget
  demand := fun _ => 1

/-- The keyword-frequency LP relaxation Eq. (28.11) induced by a sequence `queries : Fin T → κ`
of arriving keywords: `demand i` is the number of arrivals `t : Fin T` with `queries t = i`. -/
@[expose] def countLP {T : ℕ} {κ ι : Type*} [DecidableEq κ] (bid : κ → ι → ℝ)
    (budget : ι → ℝ) (queries : Fin T → κ) : LP κ ι where
  bid := bid
  budget := budget
  demand i := ((univ.filter fun t : Fin T => queries t = i).card : ℝ)

/-- Every feasible fractional solution `x` to the keyword-frequency LP `countLP` spreads evenly
across matching arrival steps into a feasible solution `y` of the unit-demand LP `unit` with the
exact same primal objective value ([LahaiePennockSaberiVohra2007], §28.4.1, p. 708). -/
theorem exists_unitPrimal_of_countLP {T : ℕ} {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] {bid : κ → ι → ℝ} {budget : ι → ℝ} (queries : Fin T → κ) {x : κ → ι → ℝ}
    (hx : (countLP bid budget queries).IsPrimalFeasible x) :
    ∃ y : Fin T → ι → ℝ,
      (unit (fun t j => bid (queries t) j) budget).IsPrimalFeasible y ∧
        (unit (fun t j => bid (queries t) j) budget).primalObj y =
          (countLP bid budget queries).primalObj x := by
  let cnt : κ → ℕ := fun i => (univ.filter fun t : Fin T => queries t = i).card
  let y : Fin T → ι → ℝ := fun t j => x (queries t) j / (cnt (queries t) : ℝ)
  have hsum_j (j : ι) : ∑ t : Fin T, bid (queries t) j * y t j = ∑ i : κ, bid i j * x i j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := queries) (t := univ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => bid i j * (x i j / (cnt i : ℝ)))
      fun t ht => by simp only [y, (mem_filter.mp ht).2], Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos (cnt i) with h0 | hpos
    · have hx0 : x i j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hx.nonneg i j').mp
        (le_antisymm (by simpa [countLP, cnt, h0] using hx.demand_le i)
          (Finset.sum_nonneg fun j' _ => hx.nonneg i j')) j (mem_univ j)
      simp [hx0, cnt, h0]
    · rw [show (univ.filter fun t : Fin T => queries t = i).card = cnt i from rfl,
        mul_left_comm, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hpos.ne')]
  refine ⟨y, ⟨fun _ _ => div_nonneg (hx.nonneg _ _) (Nat.cast_nonneg _), fun t => by
      simp only [y, unit, ← Finset.sum_div]
      exact (div_le_one (Nat.cast_pos.mpr
        (show 0 < cnt (queries t) from
          Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_univ t, rfl⟩⟩))).mpr
        (hx.demand_le (queries t)),
    fun j => (hsum_j j).trans_le (hx.budget_le j)⟩, by
    simp only [primalObj, unit, countLP]
    rw [Finset.sum_comm]
    simp_rw [hsum_j]
    exact Finset.sum_comm⟩

end LP

/-! ### Shared deterministic online allocation runner -/

/-- The deterministic `argmax` of `score : ι → ℝ` over a finite set `S : Finset ι`, breaking ties
toward the smallest advertiser in `[LinearOrder ι]`, or `none` if `S` is empty. -/
@[expose] noncomputable def argmaxOver {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (score : ι → ℝ) : Option ι :=
  letI := Classical.decRel (fun a b : ℝ => a < b)
  (S.sort (· ≤ ·)).argmax score

private theorem argmaxOver_mem {ι : Type*} [LinearOrder ι] {S : Finset ι} {score : ι → ℝ}
    {j : ι} (h : argmaxOver S score = some j) : j ∈ S := by
  classical
  exact (Finset.mem_sort (· ≤ ·)).mp
    (List.argmax_mem (l := S.sort (· ≤ ·)) (by simpa [argmaxOver] using h))

private theorem le_of_argmaxOver_eq_some {ι : Type*} [LinearOrder ι] {S : Finset ι}
    {score : ι → ℝ} {j k : ι} (h : argmaxOver S score = some j) (hk : k ∈ S) :
    score k ≤ score j := by
  classical
  exact List.le_of_mem_argmax ((Finset.mem_sort (· ≤ ·)).mpr hk) (by simpa [argmaxOver] using h)

private theorem exists_argmaxOver_of_mem {ι : Type*} [LinearOrder ι] {S : Finset ι}
    {score : ι → ℝ} {k : ι} (hk : k ∈ S) :
    ∃ j, argmaxOver S score = some j ∧ score k ≤ score j := by
  classical
  cases h : argmaxOver S score with
  | none => exact absurd ((List.argmax_eq_none (f := score)).mp (by simpa [argmaxOver] using h) ▸
      (Finset.mem_sort (· ≤ ·)).mpr hk) List.not_mem_nil
  | some j => exact ⟨j, rfl, le_of_argmaxOver_eq_some h hk⟩

/-- Specification characterizing the exact tie-breaking choice `argmaxOver S score = some j`:
`j ∈ S`, `score j` maximizes `score` on `S`, and every strictly smaller `k ∈ S` has strictly
smaller score. -/
theorem argmaxOver_eq_some_iff {ι : Type*} [LinearOrder ι] {S : Finset ι} {score : ι → ℝ}
    {j : ι} :
    argmaxOver S score = some j ↔
      j ∈ S ∧ (∀ k ∈ S, score k ≤ score j) ∧ (∀ k ∈ S, k < j → score k < score j) := by
  classical
  set l := S.sort (· ≤ ·)
  have hle_of_idx {a b : ι} (ha : a ∈ S) (hb : b ∈ S) (hle : l.idxOf a ≤ l.idxOf b) : a ≤ b := by
    have ha' := List.idxOf_lt_length_of_mem ((Finset.mem_sort (· ≤ ·)).mpr ha)
    have hb' := List.idxOf_lt_length_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hb)
    rcases hle.eq_or_lt with heq | hlt
    · exact le_of_eq <| by
        rw [← List.getElem_idxOf ha', ← List.getElem_idxOf hb']
        congr 1
    · simpa [List.getElem_idxOf ha', List.getElem_idxOf hb'] using
        List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·)) _ _ ha' hb' hlt
  refine ⟨fun h => ⟨argmaxOver_mem h, fun _ hk => le_of_argmaxOver_eq_some h hk,
    fun k hk hkj => not_le.1 fun hge => (hle_of_idx (argmaxOver_mem h) hk
      (List.index_of_argmax (by simpa [argmaxOver, l] using h) hge)).not_gt hkj⟩,
    fun ⟨hj, hmax, htie⟩ => ?_⟩
  obtain ⟨m, hm, hle_m⟩ := exists_argmaxOver_of_mem hj (score := score)
  have hle := hle_of_idx (argmaxOver_mem hm) hj
    (List.index_of_argmax (by simpa [argmaxOver, l] using hm) (hmax m (argmaxOver_mem hm)))
  exact hle.eq_or_lt.elim (· ▸ hm) fun hlt =>
    absurd (htie m (argmaxOver_mem hm) hlt) (not_lt_of_ge hle_m)

/-- One-step outcome produced by an online allocation rule on a single arriving query. -/
structure StepResult (ι : Type*) where
  /-- Advertiser selected to receive the query, or `none` if the query is left unallocated. -/
  choice : Option ι
  /-- Reported payment. `StepSafe` requires zero for an unallocated query. -/
  payment : ℝ

/-- Update the cumulative spend vector `spent` with a single `StepResult`. -/
@[expose] def applyStep {ι : Type*} [DecidableEq ι] (spent : ι → ℝ) (res : StepResult ι) :
    ι → ℝ :=
  match res.choice with
  | none => spent
  | some j => Function.update spent j (spent j + res.payment)

/-- Type alias for a deterministic online allocation rule: given current cumulative spending
`spent : ι → ℝ` and the arriving query's bid vector `q : ι → ℝ`, return a `StepResult ι`. -/
abbrev AllocationRule (ι : Type*) := (ι → ℝ) → (ι → ℝ) → StepResult ι

private def spentAux {T : ℕ} {ι : Type*} [DecidableEq ι] (rule : AllocationRule ι)
    (b : Fin T → ι → ℝ) : (n : ℕ) → n ≤ T → ι → ℝ
  | 0, _ => 0
  | n + 1, hn =>
      let prev := spentAux rule b n (Nat.le_of_succ_le hn)
      applyStep prev (rule prev (b ⟨n, hn⟩))

/-- Cumulative spending vector after processing the first `t.val` queries (`t : Fin (T + 1)`). -/
def spentAt {T : ℕ} {ι : Type*} [DecidableEq ι] (rule : AllocationRule ι)
    (b : Fin T → ι → ℝ) (t : Fin (T + 1)) : ι → ℝ :=
  spentAux rule b t.val (Nat.le_of_lt_succ t.isLt)

/-- Cumulative spending vector after processing all `T` queries. -/
@[expose] def finalSpent {T : ℕ} {ι : Type*} [DecidableEq ι] (rule : AllocationRule ι)
    (b : Fin T → ι → ℝ) : ι → ℝ :=
  spentAt rule b (Fin.last T)

/-- Total online revenue collected after processing all `T` queries: `∑ j, finalSpent rule b j`. -/
@[expose] def revenue {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (rule : AllocationRule ι)
    (b : Fin T → ι → ℝ) : ℝ :=
  ∑ j, finalSpent rule b j

/-- Chosen advertiser at query arrival step `t : Fin T`. -/
@[expose] def choiceAt {T : ℕ} {ι : Type*} [DecidableEq ι] (rule : AllocationRule ι)
    (b : Fin T → ι → ℝ) (t : Fin T) : Option ι :=
  (rule (spentAt rule b t.castSucc) (b t)).choice

/-- Payment reported by the rule at arrival step `t : Fin T`. -/
@[expose] def paymentAt {T : ℕ} {ι : Type*} [DecidableEq ι] (rule : AllocationRule ι)
    (b : Fin T → ι → ℝ) (t : Fin T) : ℝ :=
  (rule (spentAt rule b t.castSucc) (b t)).payment

/-- Initial spending vector before any queries arrive is identically zero. -/
@[simp] theorem spentAt_zero {T : ℕ} {ι : Type*} [DecidableEq ι] (rule : AllocationRule ι)
    (b : Fin T → ι → ℝ) : spentAt rule b 0 = 0 := by
  simp only [spentAt, Fin.val_zero, spentAux]

/-- One-step recurrence updating cumulative spending after processing query `t`. -/
@[simp] theorem spentAt_succ {T : ℕ} {ι : Type*} [DecidableEq ι] (rule : AllocationRule ι)
    (b : Fin T → ι → ℝ) (t : Fin T) :
    spentAt rule b t.succ =
      applyStep (spentAt rule b t.castSucc) (rule (spentAt rule b t.castSucc) (b t)) := by
  simp only [spentAt, Fin.val_succ, spentAux, Fin.val_castSucc, Fin.eta]

@[local simp]
private theorem applyStep_apply {ι : Type*} [DecidableEq ι] (spent : ι → ℝ) (res : StepResult ι)
    (j : ι) :
    applyStep spent res j = spent j + if res.choice = some j then res.payment else 0 := by
  cases h : res.choice with
  | none => simp [applyStep, h]
  | some j₀ =>
    by_cases hj : j = j₀
    · subst hj
      simp [applyStep, h]
    · simp [applyStep, h, hj, Ne.symm hj]

private theorem spentAt_succ_some {T : ℕ} {ι : Type*} [DecidableEq ι] {rule : AllocationRule ι}
    {b : Fin T → ι → ℝ} {t : Fin T} {j : ι} (hch : choiceAt rule b t = some j) :
    spentAt rule b t.succ j = spentAt rule b t.castSucc j + paymentAt rule b t := by
  simp only [choiceAt] at hch
  simp [paymentAt, hch]

private theorem spentAt_mono {T : ℕ} {ι : Type*} [DecidableEq ι] {rule : AllocationRule ι}
    {b : Fin T → ι → ℝ} (hnonneg : ∀ t : Fin T, 0 ≤ paymentAt rule b t)
    {t₁ t₂ : Fin (T + 1)} (ht : t₁ ≤ t₂) (j : ι) :
    spentAt rule b t₁ j ≤ spentAt rule b t₂ j := by
  induction t₂ using Fin.induction with
  | zero => rw [Fin.le_zero_iff.mp ht]
  | succ k ih =>
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · refine (ih (Fin.le_castSucc_iff.mpr hlt)).trans ?_
      simp only [spentAt_succ, applyStep_apply]
      split_ifs <;>
        linarith [show 0 ≤ (rule (spentAt rule b k.castSucc) (b k)).payment from hnonneg k]

private theorem spentAt_telescope {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rule : AllocationRule ι) (b : Fin T → ι → ℝ) (f : ι → ℝ → ℝ) :
    ∑ j, f j (finalSpent rule b j) - ∑ j, f j 0 =
      ∑ t : Fin T,
        match choiceAt rule b t with
        | none => 0
        | some j => f j (spentAt rule b t.succ j) - f j (spentAt rule b t.castSucc j) := by
  let g (k : ℕ) : ℝ :=
    if hk : k ≤ T then ∑ j, f j (spentAt rule b ⟨k, Nat.lt_succ_of_le hk⟩ j) else 0
  rw [show ∑ j, f j (finalSpent rule b j) = g T by simp [g, finalSpent, Fin.last],
    show ∑ j, f j 0 = g 0 by simp [g], ← Finset.sum_range_sub g T,
    ← Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) T]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [g, Nat.succ_le_of_lt t.isLt, t.isLt.le, ↓reduceDIte, ← Finset.sum_sub_distrib,
    choiceAt]
  change ∑ j, (f j (spentAt rule b t.succ j) - f j (spentAt rule b t.castSucc j)) = _
  cases hch : (rule (spentAt rule b t.castSucc) (b t)).choice with
  | none => exact Finset.sum_eq_zero fun j _ => by simp [hch]
  | some j₀ =>
    exact Finset.sum_eq_single j₀ (fun j _ hj => by simp [hch, Ne.symm hj])
      fun hmem => absurd (mem_univ j₀) hmem

/-- When an unallocated query always charges `0`, `revenue` equals the sum of per-step payments. -/
theorem revenue_eq_sum_paymentAt {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rule : AllocationRule ι} {b : Fin T → ι → ℝ}
    (hnone : ∀ t : Fin T, choiceAt rule b t = none → paymentAt rule b t = 0) :
    revenue rule b = ∑ t : Fin T, paymentAt rule b t := by
  have ht := spentAt_telescope rule b (fun _ x => x)
  simp only [Finset.sum_const_zero, sub_zero] at ht
  refine ht.trans (Finset.sum_congr rfl fun t _ => ?_)
  cases hch : choiceAt rule b t with
  | none => exact (hnone t hch).symm
  | some j => simp [spentAt_succ_some hch]

/-! ### The four online allocation rules -/

/-- The MSVV trade-off function `φ(x) = 1 - exp (x - 1)`
([LahaiePennockSaberiVohra2007], §28.4.1, p. 709). -/
@[expose] noncomputable def msvvWeight (x : ℝ) : ℝ :=
  1 - Real.exp (x - 1)

/-- The MSVV trade-off weight `φ(x) = 1 - exp (x - 1)` is nonnegative for `x ≤ 1`. -/
theorem msvvWeight_nonneg {x : ℝ} (hx : x ≤ 1) : 0 ≤ msvvWeight x := by
  rw [msvvWeight, sub_nonneg, Real.exp_le_one_iff]
  linarith

/-- The MSVV trade-off weight `φ(x) = 1 - exp (x - 1)` is antitone (nonincreasing). -/
theorem msvvWeight_antitone : Antitone msvvWeight := by
  intro x y hxy
  rw [msvvWeight, msvvWeight]
  exact sub_le_sub_left (Real.exp_le_exp.mpr (sub_le_sub_right hxy 1)) 1

/-- Capped-bid truncated **Greedy** allocation rule: among advertisers with unexhausted budget
`s j < B j`, pick the one maximizing the effective payment `min (q j) (B j - s j)` (ties broken
toward the smallest advertiser), and charge that amount. Coincides with raw-bid Greedy whenever
the winning bid fits in remaining budget. -/
@[expose] noncomputable def greedyTruncRule {ι : Type*} [Fintype ι] [LinearOrder ι]
    (budget : ι → ℝ) : AllocationRule ι :=
  fun s q =>
    letI := Classical.decPred fun j : ι => s j < budget j
    match argmaxOver (univ.filter fun j => s j < budget j) (fun j => min (q j) (budget j - s j))
    with
    | none => ⟨none, 0⟩
    | some j => ⟨some j, min (q j) (budget j - s j)⟩

/-- All-or-nothing **Greedy** allocation rule: among advertisers whose remaining budget fits the
full bid (`s j + q j ≤ B j`), pick the one maximizing `q j` (ties broken toward the smallest
advertiser), and charge `q j`. -/
@[expose] noncomputable def greedyAllOrNothingRule {ι : Type*} [Fintype ι] [LinearOrder ι]
    (budget : ι → ℝ) : AllocationRule ι :=
  fun s q =>
    letI := Classical.decPred fun j : ι => s j + q j ≤ budget j
    match argmaxOver (univ.filter fun j => s j + q j ≤ budget j) q with
    | none => ⟨none, 0⟩
    | some j => ⟨some j, q j⟩

/-- **MSVV Algorithm 1** ([LahaiePennockSaberiVohra2007], §28.4.1, p. 709) with truncated spend:
among advertisers with unexhausted budget `s j < B j`, pick the one maximizing
`q j * msvvWeight (s j / B j)` (ties broken toward the smallest advertiser), and charge
`min (q j) (B j - s j)`. -/
@[expose] noncomputable def msvvTruncRule {ι : Type*} [Fintype ι] [LinearOrder ι]
    (budget : ι → ℝ) : AllocationRule ι :=
  fun s q =>
    letI := Classical.decPred fun j : ι => s j < budget j
    match argmaxOver (univ.filter fun j => s j < budget j)
        (fun j => q j * msvvWeight (s j / budget j)) with
    | none => ⟨none, 0⟩
    | some j => ⟨some j, min (q j) (budget j - s j)⟩

/-- **MSVV Algorithm 1** ([LahaiePennockSaberiVohra2007], §28.4.1, p. 709) with all-or-nothing
spend: among advertisers with remaining budget `s j + q j ≤ B j`, pick the one maximizing
`q j * msvvWeight (s j / B j)` (ties broken toward the smallest advertiser), and charge `q j`. -/
@[expose] noncomputable def msvvAllOrNothingRule {ι : Type*} [Fintype ι] [LinearOrder ι]
    (budget : ι → ℝ) : AllocationRule ι :=
  fun s q =>
    letI := Classical.decPred fun j : ι => s j + q j ≤ budget j
    match argmaxOver (univ.filter fun j => s j + q j ≤ budget j)
        (fun j => q j * msvvWeight (s j / budget j)) with
    | none => ⟨none, 0⟩
    | some j => ⟨some j, q j⟩

/-! ### Budget-safety invariants -/

/-- On feasible spend vectors and nonnegative bids, the rule reports zero for no choice
and otherwise charges a nonnegative amount within the chosen advertiser's remaining budget. -/
@[expose] def StepSafe {ι : Type*} (budget : ι → ℝ) (rule : AllocationRule ι) : Prop :=
  ∀ s q, (∀ j, 0 ≤ s j ∧ s j ≤ budget j) → (∀ j, 0 ≤ q j) →
    match (rule s q).choice with
    | none => (rule s q).payment = 0
    | some j => 0 ≤ (rule s q).payment ∧ s j + (rule s q).payment ≤ budget j

private theorem StepSafe.spent_mem {T : ℕ} {ι : Type*} [DecidableEq ι]
    {budget : ι → ℝ} {rule : AllocationRule ι} (hsafe : StepSafe budget rule)
    (hB : ∀ j, 0 ≤ budget j) {b : Fin T → ι → ℝ} (hb : ∀ t j, 0 ≤ b t j)
    (t : Fin (T + 1)) (j : ι) :
    0 ≤ spentAt rule b t j ∧ spentAt rule b t j ≤ budget j := by
  induction t using Fin.induction generalizing j with
  | zero => exact ⟨by simp, by simpa using hB j⟩
  | succ m ih =>
    have hs := hsafe (spentAt rule b m.castSucc) (b m) ih (hb m)
    simp only [spentAt_succ, applyStep_apply]
    split_ifs with hch
    · simp only [hch] at hs
      exact ⟨add_nonneg (ih j).1 hs.1, hs.2⟩
    · simpa using ih j

private theorem StepSafe.paymentAt_nonneg {T : ℕ} {ι : Type*} [DecidableEq ι]
    {budget : ι → ℝ} {rule : AllocationRule ι} (hsafe : StepSafe budget rule)
    (hB : ∀ j, 0 ≤ budget j) {b : Fin T → ι → ℝ} (hb : ∀ t j, 0 ≤ b t j) (t : Fin T) :
    0 ≤ paymentAt rule b t := by
  have hs := hsafe (spentAt rule b t.castSucc) (b t) (hsafe.spent_mem hB hb t.castSucc) (hb t)
  cases hch : choiceAt rule b t <;> simp only [choiceAt] at hch
  · exact (by simpa [paymentAt, hch] using hs : paymentAt rule b t = 0).ge
  · exact (by simpa [paymentAt, hch] using hs : 0 ≤ paymentAt rule b t ∧ _).1

/-- A safe rule reports zero payment on every unallocated query. -/
theorem StepSafe.paymentAt_eq_zero_of_none {T : ℕ} {ι : Type*} [DecidableEq ι]
    {budget : ι → ℝ} {rule : AllocationRule ι} (hsafe : StepSafe budget rule)
    (hB : ∀ j, 0 ≤ budget j) {b : Fin T → ι → ℝ} (hb : ∀ t j, 0 ≤ b t j)
    {t : Fin T} (hch : choiceAt rule b t = none) : paymentAt rule b t = 0 := by
  have hs := hsafe (spentAt rule b t.castSucc) (b t) (hsafe.spent_mem hB hb t.castSucc) (hb t)
  simp only [choiceAt] at hch
  simpa [paymentAt, hch] using hs

private theorem StepSafe.spentAt_le_final {T : ℕ} {ι : Type*} [DecidableEq ι]
    {budget : ι → ℝ} {rule : AllocationRule ι} (hsafe : StepSafe budget rule)
    (hB : ∀ j, 0 ≤ budget j) {b : Fin T → ι → ℝ} (hb : ∀ t j, 0 ≤ b t j)
    (t : Fin T) (j : ι) : spentAt rule b t.castSucc j ≤ finalSpent rule b j :=
  spentAt_mono (hsafe.paymentAt_nonneg hB hb) (Fin.le_last t.castSucc) j

/-- For a safe rule, cumulative revenue equals the sum of reported payments. -/
theorem StepSafe.revenue_eq_sum {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {budget : ι → ℝ} {rule : AllocationRule ι} (hsafe : StepSafe budget rule)
    (hB : ∀ j, 0 ≤ budget j) {b : Fin T → ι → ℝ} (hb : ∀ t j, 0 ≤ b t j) :
    revenue rule b = ∑ t : Fin T, paymentAt rule b t :=
  revenue_eq_sum_paymentAt fun _ h => hsafe.paymentAt_eq_zero_of_none hB hb h

private theorem stepSafe_trunc {ι : Type*} [Fintype ι] [LinearOrder ι] {budget : ι → ℝ}
    (score : (ι → ℝ) → (ι → ℝ) → ι → ℝ) :
    StepSafe budget fun s q =>
      letI := Classical.decPred fun j : ι => s j < budget j
      match argmaxOver (univ.filter fun j => s j < budget j) (score s q) with
      | none => ⟨none, 0⟩
      | some j => ⟨some j, min (q j) (budget j - s j)⟩ := fun s q hs hq => by
  classical
  dsimp only
  cases argmaxOver (univ.filter fun j => s j < budget j) (score s q) with
  | none => rfl
  | some j =>
    exact ⟨le_min (hq j) (sub_nonneg.mpr (hs j).2),
      by linarith [min_le_right (q j) (budget j - s j)]⟩

private theorem stepSafe_aon {ι : Type*} [Fintype ι] [LinearOrder ι] {budget : ι → ℝ}
    (score : (ι → ℝ) → (ι → ℝ) → ι → ℝ) :
    StepSafe budget fun s q =>
      letI := Classical.decPred fun j : ι => s j + q j ≤ budget j
      match argmaxOver (univ.filter fun j => s j + q j ≤ budget j) (score s q) with
      | none => ⟨none, 0⟩
      | some j => ⟨some j, q j⟩ := fun s q _ hq => by
  classical
  dsimp only
  cases h : argmaxOver (univ.filter fun j => s j + q j ≤ budget j) (score s q) with
  | none => rfl
  | some j => exact ⟨hq j, (mem_filter.mp (argmaxOver_mem h)).2⟩

private theorem argmaxStep_of_mem {ι : Type*} [LinearOrder ι] {S : Finset ι}
    {score pay : ι → ℝ} {k : ι} (hk : k ∈ S) :
    let res : StepResult ι :=
      match argmaxOver S score with
      | none => ⟨none, 0⟩
      | some j => ⟨some j, pay j⟩
    ∃ j, res.choice = some j ∧ res.payment = pay j ∧ score k ≤ score j := by
  obtain ⟨j, hj, hle⟩ := exists_argmaxOver_of_mem hk (score := score)
  exact ⟨j, by simp [hj], by simp [hj], hle⟩

private theorem argmaxStep_choice_eq_some {ι : Type*} [LinearOrder ι] {S : Finset ι}
    {score pay : ι → ℝ} {j : ι}
    (h : (match argmaxOver S score with
      | none => (⟨none, 0⟩ : StepResult ι)
      | some j => ⟨some j, pay j⟩).choice = some j) :
    argmaxOver S score = some j ∧
      (match argmaxOver S score with
        | none => (⟨none, 0⟩ : StepResult ι)
        | some j => ⟨some j, pay j⟩).payment = pay j := by
  cases harg : argmaxOver S score with
  | none => simp [harg] at h
  | some j₀ =>
    simp only [harg, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩

/-- `greedyTruncRule` satisfies the payment and budget contract. -/
theorem stepSafe_greedyTrunc {ι : Type*} [Fintype ι] [LinearOrder ι] (budget : ι → ℝ) :
    StepSafe budget (greedyTruncRule budget) :=
  stepSafe_trunc (budget := budget) fun s q j => min (q j) (budget j - s j)

/-- `greedyTruncRule` keeps every advertiser's cumulative spending inside `[0, budget j]`. -/
theorem greedyTrunc_spent_mem {T : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    {b : Fin T → ι → ℝ} {budget : ι → ℝ} (hB : ∀ j, 0 ≤ budget j) (hb : ∀ t j, 0 ≤ b t j)
    (t : Fin (T + 1)) (j : ι) :
    0 ≤ spentAt (greedyTruncRule budget) b t j ∧
      spentAt (greedyTruncRule budget) b t j ≤ budget j :=
  (stepSafe_greedyTrunc budget).spent_mem hB hb t j

/-- `greedyAllOrNothingRule` satisfies the payment and budget contract. -/
theorem stepSafe_greedyAllOrNothing {ι : Type*} [Fintype ι] [LinearOrder ι] (budget : ι → ℝ) :
    StepSafe budget (greedyAllOrNothingRule budget) :=
  stepSafe_aon (budget := budget) fun _ q j => q j

/-- `greedyAllOrNothingRule` keeps every advertiser's cumulative spending inside `[0, budget j]`. -/
theorem greedyAllOrNothing_spent_mem {T : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    {b : Fin T → ι → ℝ} {budget : ι → ℝ} (hB : ∀ j, 0 ≤ budget j) (hb : ∀ t j, 0 ≤ b t j)
    (t : Fin (T + 1)) (j : ι) :
    0 ≤ spentAt (greedyAllOrNothingRule budget) b t j ∧
      spentAt (greedyAllOrNothingRule budget) b t j ≤ budget j :=
  (stepSafe_greedyAllOrNothing budget).spent_mem hB hb t j

/-- `msvvTruncRule` satisfies the payment and budget contract. -/
theorem stepSafe_msvvTrunc {ι : Type*} [Fintype ι] [LinearOrder ι] (budget : ι → ℝ) :
    StepSafe budget (msvvTruncRule budget) :=
  stepSafe_trunc (budget := budget)
    fun s q j => q j * msvvWeight (s j / budget j)

/-- `msvvTruncRule` keeps every advertiser's cumulative spending inside `[0, budget j]`. -/
theorem msvvTrunc_spent_mem {T : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    {b : Fin T → ι → ℝ} {budget : ι → ℝ} (hB : ∀ j, 0 ≤ budget j) (hb : ∀ t j, 0 ≤ b t j)
    (t : Fin (T + 1)) (j : ι) :
    0 ≤ spentAt (msvvTruncRule budget) b t j ∧
      spentAt (msvvTruncRule budget) b t j ≤ budget j :=
  (stepSafe_msvvTrunc budget).spent_mem hB hb t j

/-- `msvvAllOrNothingRule` satisfies the payment and budget contract. -/
theorem stepSafe_msvvAllOrNothing {ι : Type*} [Fintype ι] [LinearOrder ι] (budget : ι → ℝ) :
    StepSafe budget (msvvAllOrNothingRule budget) :=
  stepSafe_aon (budget := budget)
    fun s q j => q j * msvvWeight (s j / budget j)

/-- `msvvAllOrNothingRule` keeps every advertiser's cumulative spending inside `[0, budget j]`. -/
theorem msvvAllOrNothing_spent_mem {T : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    {b : Fin T → ι → ℝ} {budget : ι → ℝ} (hB : ∀ j, 0 ≤ budget j) (hb : ∀ t j, 0 ≤ b t j)
    (t : Fin (T + 1)) (j : ι) :
    0 ≤ spentAt (msvvAllOrNothingRule budget) b t j ∧
      spentAt (msvvAllOrNothingRule budget) b t j ≤ budget j :=
  (stepSafe_msvvAllOrNothing budget).spent_mem hB hb t j

/-! ### Greedy competitive ratios (NRTV §28.4.1, p. 709) -/

private theorem aon_isDualFeasible {T : ℕ} {ι : Type*} [DecidableEq ι]
    {rule : AllocationRule ι} {b : Fin T → ι → ℝ} {budget : ι → ℝ} {R : ℝ}
    {α : Fin T → ℝ} {β₀ : ι → ℝ}
    (hα : ∀ t, 0 ≤ α t) (hβ₀ : ∀ j, 0 ≤ β₀ j) (hbR : ∀ t j, b t j ≤ R * budget j)
    (hmono : ∀ (t : Fin T) j, spentAt rule b t.castSucc j ≤ finalSpent rule b j)
    (hfit : ∀ (t : Fin T) j, spentAt rule b t.castSucc j + b t j ≤ budget j →
      b t j ≤ α t + b t j * β₀ j) :
    (LP.unit b budget).IsDualFeasible α
      (fun j => if (1 - R) * budget j < finalSpent rule b j then 1 else β₀ j) :=
  ⟨hα, fun j => by
    by_cases h : (1 - R) * budget j < finalSpent rule b j <;> simp [h, hβ₀ j],
  fun t j => by
    by_cases h : (1 - R) * budget j < finalSpent rule b j
    · simp only [LP.unit, h, ↓reduceIte, mul_one]
      linarith [hα t]
    · simpa only [LP.unit, h, ↓reduceIte] using hfit t j (by linarith [hmono t j, hbR t j])⟩

/-- Exact **`1 / 2`-competitive ratio** for capped-bid truncated **Greedy** against the offline
fractional LP relaxation (28.11) ([LahaiePennockSaberiVohra2007], §28.4.1, p. 709). Requires only
`0 ≤ b t j ≤ budget j` (no small-bid assumption and no assumption that `OPT` exhausts budgets). -/
theorem greedyTrunc_competitive {T : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    {b : Fin T → ι → ℝ} {budget : ι → ℝ} {x : Fin T → ι → ℝ}
    (hB : ∀ j, 0 < budget j) (hb0 : ∀ t j, 0 ≤ b t j) (hbB : ∀ t j, b t j ≤ budget j)
    (hx : (LP.unit b budget).IsPrimalFeasible x) :
    (LP.unit b budget).primalObj x ≤ 2 * revenue (greedyTruncRule budget) b := by
  classical
  set rule := greedyTruncRule budget
  have hB0 : ∀ j, 0 ≤ budget j := fun j => (hB j).le
  have hsafe : StepSafe budget rule := stepSafe_greedyTrunc budget
  have hinv := hsafe.spent_mem hB0 hb0
  let β : ι → ℝ := fun j => finalSpent rule b j / budget j
  have hfin (j : ι) : budget j * β j = finalSpent rule b j := mul_div_cancel₀ _ (hB j).ne'
  refine (LP.primalObj_le_dualObj (α := paymentAt rule b) (β := β) hx
    ⟨hsafe.paymentAt_nonneg hB0 hb0,
      fun j => div_nonneg (hinv (Fin.last T) j).1 (hB0 j), fun t j => ?_⟩).trans_eq ?_
  · have hβ0 : 0 ≤ β j := div_nonneg (hinv (Fin.last T) j).1 (hB0 j)
    have hβ1 : β j ≤ 1 := (div_le_one (hB j)).mpr (hinv (Fin.last T) j).2
    have hmono := hsafe.spentAt_le_final hB0 hb0 t j
    rcases lt_or_ge (spentAt rule b t.castSucc j) (budget j) with hlt | hge
    · have hmem : j ∈ univ.filter fun k => spentAt rule b t.castSucc k < budget k :=
        mem_filter.mpr ⟨mem_univ j, hlt⟩
      obtain ⟨_, _, hαeq, hle⟩ := argmaxStep_of_mem hmem
        (score := fun k => min (b t k) (budget k - spentAt rule b t.castSucc k))
        (pay := fun k => min (b t k) (budget k - spentAt rule b t.castSucc k))
      have hmin : b t j * (1 - β j) ≤ min (b t j) (budget j - spentAt rule b t.castSucc j) :=
        le_min (by nlinarith [hb0 t j]) (by nlinarith [hbB t j, hfin j])
      change b t j ≤ paymentAt rule b t + b t j * β j
      linarith [show paymentAt rule b t = _ from hαeq]
    · have hβeq : β j = 1 := by nlinarith [hB j, hfin j]
      change b t j ≤ paymentAt rule b t + b t j * β j
      rw [hβeq, mul_one]
      linarith [hsafe.paymentAt_nonneg hB0 hb0 t]
  · simp only [LP.dualObj, LP.unit, one_mul, hfin]
    linarith [show ∑ j, finalSpent rule b j = revenue rule b from rfl, hsafe.revenue_eq_sum hB0 hb0]

/-- Exact **`(1 - R) / (2 - R)`-competitive ratio** for all-or-nothing **Greedy** against the
offline fractional LP relaxation (28.11) ([LahaiePennockSaberiVohra2007], §28.4.1, p. 709) when all
bids satisfy `b t j ≤ R * budget j` (`0 ≤ R ≤ 1`). Because `2 - R ≤ 2`, this is strictly tighter
than the standard `(1 - R) / 2` bound for non-zero `R`, and its factor tends to `1 / 2` as
`R → 0` (`tendsto_greedyAllOrNothing_factor`). -/
theorem greedyAllOrNothing_competitive {T : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    {b : Fin T → ι → ℝ} {budget : ι → ℝ} {x : Fin T → ι → ℝ} {R : ℝ}
    (hB : ∀ j, 0 < budget j) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hb0 : ∀ t j, 0 ≤ b t j) (hbR : ∀ t j, b t j ≤ R * budget j)
    (hx : (LP.unit b budget).IsPrimalFeasible x) :
    (1 - R) * (LP.unit b budget).primalObj x ≤
      (2 - R) * revenue (greedyAllOrNothingRule budget) b := by
  classical
  set rule := greedyAllOrNothingRule budget
  have hB0 : ∀ j, 0 ≤ budget j := fun j => (hB j).le
  have hsafe : StepSafe budget rule := stepSafe_greedyAllOrNothing budget
  have hinv := hsafe.spent_mem hB0 hb0
  let β : ι → ℝ := fun j => if (1 - R) * budget j < finalSpent rule b j then 1 else 0
  have hdual : (LP.unit b budget).IsDualFeasible (paymentAt rule b) β :=
    aon_isDualFeasible (hsafe.paymentAt_nonneg hB0 hb0) (fun _ => le_rfl) hbR
      (hsafe.spentAt_le_final hB0 hb0) fun t j hfit => by
        have hmem : j ∈ univ.filter fun k => spentAt rule b t.castSucc k + b t k ≤ budget k :=
          mem_filter.mpr ⟨mem_univ j, hfit⟩
        obtain ⟨jstar, _, hαeq, hle⟩ := argmaxStep_of_mem hmem (score := b t) (pay := b t)
        simpa [show paymentAt rule b t = b t jstar from hαeq] using hle
  have hsumβ : (1 - R) * ∑ j, budget j * β j ≤ revenue rule b := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp only [β]
    split_ifs
    · linarith
    · simpa [finalSpent] using (hinv (Fin.last T) j).1
  have hdual_eq : (LP.unit b budget).dualObj (paymentAt rule b) β =
      ∑ j, budget j * β j + revenue rule b := by
    simp only [LP.dualObj, LP.unit, one_mul, hsafe.revenue_eq_sum hB0 hb0]
  have hrev_nn : 0 ≤ revenue rule b := Finset.sum_nonneg fun j _ => (hinv (Fin.last T) j).1
  nlinarith [mul_le_mul_of_nonneg_left (LP.primalObj_le_dualObj hx hdual) (sub_nonneg.mpr hR1)]

/-- As the bid-to-budget ratio `R → 0`, the all-or-nothing Greedy factor `(1 - R) / (2 - R)`
converges to `1 / 2`. -/
theorem tendsto_greedyAllOrNothing_factor :
    Filter.Tendsto (fun R : ℝ => (1 - R) / (2 - R)) (nhds 0) (nhds (1 / 2)) := by
  have hdiv := ((tendsto_const_nhds (x := (1 : ℝ))).sub (Filter.tendsto_id (x := nhds 0))).div
    ((tendsto_const_nhds (x := (2 : ℝ))).sub Filter.tendsto_id) (by norm_num)
  norm_num at hdiv
  exact hdiv

/-! ### Tight two-bidder worst-case example for Greedy (NRTV p. 709) -/

/-- The bid matrix for the two-bidder Greedy lower-bound example
([LahaiePennockSaberiVohra2007], §28.4.1, p. 709): `b 0 = ![2, 2 - ε]`, `b 1 = ![2, ε]`. -/
@[expose] def twoBidderBids (ε : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![2, 2 - ε], ![2, ε]]

/-- Equal advertiser budgets `B = ![2, 2]` for the two-bidder example. -/
@[expose] def twoBidderBudget : Fin 2 → ℝ := ![2, 2]

/-- The off-diagonal integral allocation `x 0 = ![0, 1]`, `x 1 = ![1, 0]` assigning query 1 to
bidder 2 and query 2 to bidder 1. -/
@[expose] def twoBidderOptAlloc : Fin 2 → Fin 2 → ℝ :=
  ![![0, 1], ![1, 0]]

private theorem argmaxOver_fin2_zero {S : Finset (Fin 2)} {score : Fin 2 → ℝ}
    (h0 : 0 ∈ S) (h1 : 1 ∈ S → score 1 ≤ score 0) : argmaxOver S score = some 0 :=
  argmaxOver_eq_some_iff.2 ⟨h0, Fin.cases (fun _ => le_rfl) (Fin.cases h1 (fun k => k.elim0)),
    fun k _ hlt => absurd hlt (Fin.not_lt_zero k)⟩

private theorem argmaxOver_fin2_one_of_notMem {S : Finset (Fin 2)} {score : Fin 2 → ℝ}
    (h1 : 1 ∈ S) (h0 : 0 ∉ S) : argmaxOver S score = some 1 :=
  argmaxOver_eq_some_iff.2 ⟨h1,
    Fin.cases (fun hk => absurd hk h0) (Fin.cases (fun _ => le_rfl) (fun k => k.elim0)),
    Fin.cases (fun hk _ => absurd hk h0)
      (Fin.cases (fun _ hlt => absurd hlt (lt_irrefl _)) (fun k => k.elim0))⟩

private theorem revenue_fin2_diag {rule : AllocationRule (Fin 2)} {b : Fin 2 → Fin 2 → ℝ}
    {p₀ p₁ : ℝ} (h0 : rule 0 (b 0) = ⟨some 0, p₀⟩) (h1 : rule ![p₀, 0] (b 1) = ⟨some 1, p₁⟩) :
    revenue rule b = p₀ + p₁ := by
  have hs1 : spentAt rule b 1 = ![p₀, 0] := funext fun j => by
    rw [show (1 : Fin 3) = Fin.succ 0 from rfl, spentAt_succ]
    fin_cases j <;> simp [Fin.castSucc_zero, h0]
  have hfin : finalSpent rule b = ![p₀, p₁] := funext fun j => by
    rw [finalSpent, show Fin.last 2 = Fin.succ 1 from rfl, spentAt_succ,
      show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hs1, h1]
    fin_cases j <;> simp
  simp [revenue, hfin]

/-- **Tightness of the `1/2` ratio for Greedy** ([LahaiePennockSaberiVohra2007], §28.4.1, p. 709):
for `0 < ε < 2` with `B = ![2, 2]`, `b₁₁ = 2`, `b₁₂ = 2 - ε`, `b₂₁ = 2`, `b₂₂ = ε`:
1. Both `greedyTruncRule` and `greedyAllOrNothingRule` earn `2 + ε`.
2. `twoBidderOptAlloc` is LP-feasible and attains revenue **`4 - ε`** (correcting the printed `4`
   on NRTV p. 709).
3. For `0 < ε ≤ 1`, `4 - ε` is **exact LP-optimal** (every feasible fractional LP solution `x`
   has `primalObj x ≤ 4 - ε`, certified by the dual witness `α = ![2 - ε, ε]`,
   `β = ![1 - ε / 2, 0]`). -/
theorem greedy_two_bidder_example {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) :
    revenue (greedyTruncRule twoBidderBudget) (twoBidderBids ε) = 2 + ε ∧
      revenue (greedyAllOrNothingRule twoBidderBudget) (twoBidderBids ε) = 2 + ε ∧
      (LP.unit (twoBidderBids ε) twoBidderBudget).IsPrimalFeasible twoBidderOptAlloc ∧
      (LP.unit (twoBidderBids ε) twoBidderBudget).primalObj twoBidderOptAlloc = 4 - ε ∧
      (ε ≤ 1 → ∀ x, (LP.unit (twoBidderBids ε) twoBidderBudget).IsPrimalFeasible x →
        (LP.unit (twoBidderBids ε) twoBidderBudget).primalObj x ≤ 4 - ε) := by
  classical
  refine ⟨revenue_fin2_diag
      (by
        dsimp only [greedyTruncRule]
        rw [argmaxOver_fin2_zero (mem_filter.mpr ⟨mem_univ 0, by norm_num [twoBidderBudget]⟩)
          fun _ => by
            simp [twoBidderBids, twoBidderBudget,
              min_le_of_left_le (show 2 - ε ≤ 2 by linarith)]]
        simp [twoBidderBids, twoBidderBudget])
      (by
        dsimp only [greedyTruncRule]
        rw [argmaxOver_fin2_one_of_notMem
          (mem_filter.mpr ⟨mem_univ 1, by norm_num [twoBidderBudget]⟩)
          (fun h => (lt_irrefl (2 : ℝ)) (by simpa [twoBidderBudget] using (mem_filter.mp h).2))]
        simp [twoBidderBids, twoBidderBudget, min_eq_left hε2.le]),
    revenue_fin2_diag
      (by
        dsimp only [greedyAllOrNothingRule]
        rw [argmaxOver_fin2_zero (by simp [twoBidderBids, twoBidderBudget]) fun _ => by
          simpa [twoBidderBids] using hε0.le]
        rfl)
      (by
        dsimp only [greedyAllOrNothingRule]
        rw [argmaxOver_fin2_one_of_notMem
          (by simpa [twoBidderBids, twoBidderBudget] using hε2.le)
          (by norm_num [twoBidderBids, twoBidderBudget])]
        rfl),
    ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [twoBidderOptAlloc],
      fun i => by fin_cases i <;> norm_num [LP.unit, twoBidderOptAlloc],
      fun j => by
        fin_cases j <;> simp [LP.unit, twoBidderBids, twoBidderBudget, twoBidderOptAlloc]
        linarith⟩,
    by
      simp [LP.primalObj, LP.unit, twoBidderBids, twoBidderOptAlloc]
      ring,
    fun hε1 x hx => ?_⟩
  refine (LP.primalObj_le_dualObj (α := ![2 - ε, ε]) (β := ![1 - ε / 2, 0]) hx
    ⟨fun i => by fin_cases i <;> simp <;> linarith,
      fun j => by fin_cases j <;> dsimp <;> linarith,
      fun i j => by
        fin_cases i <;> fin_cases j <;> simp [LP.unit, twoBidderBids] <;> linarith⟩).trans_eq ?_
  simp [LP.dualObj, LP.unit, twoBidderBudget]
  ring

/-- The ratio `(2 + ε) / (4 - ε)` of the two-bidder greedy revenue to its true optimum `4 - ε`
converges to `1 / 2` as `ε → 0`. -/
theorem tendsto_two_bidder_ratio :
    Filter.Tendsto (fun ε : ℝ => (2 + ε) / (4 - ε)) (nhds 0) (nhds (1 / 2)) := by
  have hdiv := ((tendsto_const_nhds (x := (2 : ℝ))).add (Filter.tendsto_id (x := nhds 0))).div
    ((tendsto_const_nhds (x := (4 : ℝ))).sub Filter.tendsto_id) (by norm_num)
  norm_num at hdiv
  exact hdiv

/-! ### Exponential inequalities for the primal-dual MSVV proof -/

private theorem exp_sub_one_le_mul_exp (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos u).ne'] at hmul
  linarith

private theorem exp_one_sub_exp_le (x : ℝ) : Real.exp 1 - Real.exp x ≤ Real.exp 1 * (1 - x) := by
  rw [show Real.exp x = Real.exp 1 * Real.exp (-(1 - x)) by
    rw [← Real.exp_add, show (1 : ℝ) + -(1 - x) = x by ring]]
  nlinarith [Real.add_one_le_exp (-(1 - x)), Real.exp_pos 1]

private theorem exp_one_sub_one_pos : 0 < Real.exp 1 - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)

private theorem one_sub_exp_neg_one_pos : 0 < 1 - Real.exp (-1) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

private theorem msvv_rescale_le {a r R : ℝ}
    (h : a ≤ r * (Real.exp 1 / (Real.exp 1 - 1)) * Real.exp R) :
    (1 - Real.exp (-1)) * Real.exp (-R) * a ≤ r := by
  refine (mul_le_mul_of_nonneg_left h
    (mul_pos one_sub_exp_neg_one_pos (Real.exp_pos (-R))).le).trans_eq ?_
  rw [Real.exp_neg, Real.exp_neg]
  field_simp [exp_one_sub_one_pos.ne']

private theorem msvvWeight_eq_dual_factor (x : ℝ) :
    msvvWeight x / (1 - Real.exp (-1)) = (Real.exp 1 - Real.exp x) / (Real.exp 1 - 1) := by
  rw [msvvWeight, Real.exp_sub, div_eq_div_iff one_sub_exp_neg_one_pos.ne' exp_one_sub_one_pos.ne',
    Real.exp_neg]
  field_simp

/-- One-step numerator bound for the exponential primal-dual potential `β(f) = (e^f - 1)/(e - 1)`:
both non-truncating (`pay = bid ≤ B - s`) and truncating (`pay = B - s < bid`) steps satisfy the
same inequality with constant `exp 1 * exp R`. -/
private theorem msvv_step_numerator_le {B s bid R : ℝ} (hB : 0 < B) (hsB : s ≤ B)
    (hbid0 : 0 ≤ bid) (hbidR : bid ≤ R * B) :
    let pay := min bid (B - s)
    let f := s / B
    let f' := (s + pay) / B
    bid * (Real.exp 1 - Real.exp f) + B * (Real.exp f' - Real.exp f) ≤
      pay * Real.exp 1 * Real.exp R := by
  intro pay f f'
  have hf_le : f ≤ 1 := (div_le_one hB).mpr hsB
  by_cases hfit : bid ≤ B - s
  · have hpay : pay = bid := min_eq_left hfit
    set u := bid / B
    have hstep : B * (Real.exp f' - Real.exp f) ≤ bid * Real.exp f * Real.exp u := by
      rw [show f' = f + u by simp only [f', f, hpay, u, add_div], Real.exp_add]
      have := mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp u)
        (mul_nonneg hB.le (Real.exp_pos f).le)
      have : B * (Real.exp f * (u * Real.exp u)) = bid * Real.exp f * Real.exp u := by
        rw [← mul_assoc, ← mul_assoc, mul_right_comm B, mul_div_cancel₀ _ hB.ne']
      linarith
    rw [hpay]
    nlinarith [mul_le_mul_of_nonneg_left
        (show Real.exp 1 + Real.exp f * (Real.exp u - 1) ≤ Real.exp 1 * Real.exp u by
          nlinarith [Real.exp_le_exp.mpr hf_le, Real.one_le_exp (div_nonneg hbid0 hB.le)]) hbid0,
      Real.exp_le_exp.mpr ((div_le_iff₀ hB).mpr hbidR), mul_nonneg hbid0 (Real.exp_pos 1).le]
  · have hpay : pay = B - s := min_eq_right (le_of_not_ge hfit)
    have hdiff : B * (Real.exp 1 - Real.exp f) ≤ pay * Real.exp 1 := by
      have hrem : B * (Real.exp 1 * (1 - f)) = pay * Real.exp 1 := by
        rw [hpay, mul_comm (Real.exp 1), ← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hB.ne']
      linarith [mul_le_mul_of_nonneg_left (exp_one_sub_exp_le f) hB.le]
    rw [show f' = 1 by simp only [f', hpay, add_sub_cancel, div_self hB.ne']]
    nlinarith [mul_le_mul_of_nonneg_left hdiff (by nlinarith : 0 ≤ R + 1),
      Real.exp_le_exp.mpr hf_le, Real.add_one_le_exp R,
      mul_nonneg (show 0 ≤ pay by rw [hpay]; linarith) (Real.exp_pos 1).le]

/-! ### Continuous trade-off inequality (analogue of NRTV Lemma 28.4) and Theorem 28.3 -/

private noncomputable def msvvStepScore {T : ℕ} {ι : Type*} [DecidableEq ι]
    (rule : AllocationRule ι) (b : Fin T → ι → ℝ) (budget : ι → ℝ) (t : Fin T) : ℝ :=
  match choiceAt rule b t with
  | none => 0
  | some k => msvvWeight (spentAt rule b t.castSucc k / budget k) * b t k

private noncomputable def msvvDualBeta {ι : Type*} (budget : ι → ℝ) (spent : ι → ℝ) (j : ι) : ℝ :=
  (Real.exp (spent j / budget j) - 1) / (Real.exp 1 - 1)

private noncomputable def msvvDualAlpha {T : ℕ} {ι : Type*} [DecidableEq ι]
    (rule : AllocationRule ι) (b : Fin T → ι → ℝ) (budget : ι → ℝ) (t : Fin T) : ℝ :=
  msvvStepScore rule b budget t / (1 - Real.exp (-1))

private theorem one_sub_msvvDualBeta {ι : Type*} (budget spent : ι → ℝ) (j : ι) :
    1 - msvvDualBeta budget spent j =
      msvvWeight (spent j / budget j) / (1 - Real.exp (-1)) := by
  rw [msvvWeight_eq_dual_factor, msvvDualBeta]
  field_simp [exp_one_sub_one_pos.ne']
  ring

private theorem msvvStepScore_nonneg {T : ℕ} {ι : Type*} [DecidableEq ι]
    {rule : AllocationRule ι} {b : Fin T → ι → ℝ} {budget : ι → ℝ}
    (hB : ∀ j, 0 < budget j) (hb0 : ∀ t j, 0 ≤ b t j)
    (hinv : ∀ t j, spentAt rule b t j ≤ budget j) (t : Fin T) :
    0 ≤ msvvStepScore rule b budget t := by
  unfold msvvStepScore
  cases choiceAt rule b t with
  | none => exact le_rfl
  | some k =>
    exact mul_nonneg (msvvWeight_nonneg ((div_le_one (hB k)).mpr (hinv t.castSucc k))) (hb0 t k)

private theorem msvvStepScore_ge_of_mem {T : ℕ} {ι : Type*} [LinearOrder ι]
    {rule : AllocationRule ι} {b : Fin T → ι → ℝ} {budget : ι → ℝ} {t : Fin T} {j : ι}
    {S : Finset ι} {pay : ι → ℝ} (hB : 0 < budget j) (hb0 : 0 ≤ b t j)
    (hmono : spentAt rule b t.castSucc j ≤ finalSpent rule b j)
    (hrule : rule (spentAt rule b t.castSucc) (b t) =
      match argmaxOver S (fun k => b t k * msvvWeight (spentAt rule b t.castSucc k / budget k)) with
      | none => ⟨none, 0⟩
      | some k => ⟨some k, pay k⟩)
    (hj : j ∈ S) :
    msvvWeight (finalSpent rule b j / budget j) * b t j ≤ msvvStepScore rule b budget t := by
  obtain ⟨jstar, hch, _, hmax⟩ := argmaxStep_of_mem hj
    (score := fun k => b t k * msvvWeight (spentAt rule b t.castSucc k / budget k)) (pay := pay)
  have hchoice : choiceAt rule b t = some jstar := by
    rw [choiceAt, hrule]
    exact hch
  simp only [msvvStepScore, hchoice]
  linarith [mul_le_mul_of_nonneg_right
    (msvvWeight_antitone (div_le_div_of_nonneg_right hmono hB.le)) hb0]

private theorem msvvDualAlpha_nonneg {T : ℕ} {ι : Type*} [DecidableEq ι]
    {rule : AllocationRule ι} {b : Fin T → ι → ℝ} {budget : ι → ℝ}
    (hB : ∀ j, 0 < budget j) (hb0 : ∀ t j, 0 ≤ b t j)
    (hinv : ∀ t j, spentAt rule b t j ≤ budget j) (t : Fin T) :
    0 ≤ msvvDualAlpha rule b budget t :=
  div_nonneg (msvvStepScore_nonneg hB hb0 hinv t) one_sub_exp_neg_one_pos.le

private theorem msvvDualBeta_nonneg {ι : Type*} {budget spent : ι → ℝ}
    (hB : ∀ j, 0 < budget j) (hs : ∀ j, 0 ≤ spent j) (j : ι) :
    0 ≤ msvvDualBeta budget spent j :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp (div_nonneg (hs j) (hB j).le)))
    exp_one_sub_one_pos.le

private theorem msvv_dual_sum_le {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rule : AllocationRule ι} {b : Fin T → ι → ℝ} {budget : ι → ℝ} {R : ℝ}
    (hsafe : StepSafe budget rule) (hB : ∀ j, 0 < budget j) (hb0 : ∀ t j, 0 ≤ b t j)
    (hbR : ∀ t j, b t j ≤ R * budget j)
    (hsome : ∀ t j, choiceAt rule b t = some j →
      paymentAt rule b t = min (b t j) (budget j - spentAt rule b t.castSucc j)) :
    ∑ j, budget j * msvvDualBeta budget (finalSpent rule b) j +
        ∑ t : Fin T, msvvDualAlpha rule b budget t ≤
      revenue rule b * (Real.exp 1 / (Real.exp 1 - 1)) * Real.exp R := by
  have hB0 : ∀ j, 0 ≤ budget j := fun j => (hB j).le
  have htele := spentAt_telescope rule b (fun j s => budget j * msvvDualBeta budget (fun _ => s) j)
  simp only [msvvDualBeta, zero_div, Real.exp_zero, sub_self, mul_zero,
    Finset.sum_const_zero, sub_zero] at htele
  rw [show ∑ j, budget j * msvvDualBeta budget (finalSpent rule b) j =
      ∑ j, budget j * ((Real.exp (finalSpent rule b j / budget j) - 1) / (Real.exp 1 - 1)) from rfl,
    htele, add_comm, ← Finset.sum_add_distrib, hsafe.revenue_eq_sum hB0 hb0,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  cases hch : choiceAt rule b t with
  | none => simp [msvvDualAlpha, msvvStepScore, hch, hsafe.paymentAt_eq_zero_of_none hB0 hb0 hch]
  | some j =>
    dsimp only
    rw [spentAt_succ_some hch, hsome t j hch]
    simp only [msvvDualAlpha, msvvStepScore, hch]
    rw [mul_div_right_comm, msvvWeight_eq_dual_factor]
    simp only [← mul_div_assoc, ← sub_div, ← add_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ exp_one_sub_one_pos.le
    linarith [msvv_step_numerator_le (hB j) (hsafe.spent_mem hB0 hb0 t.castSucc j).2
        (hb0 t j) (hbR t j),
      mul_comm (Real.exp 1 - Real.exp (spentAt rule b t.castSucc j / budget j)) (b t j)]

private theorem msvvDual_bid_le_of_score {T : ℕ} {ι : Type*} [DecidableEq ι]
    {rule : AllocationRule ι} {b : Fin T → ι → ℝ} {budget : ι → ℝ} {t : Fin T} {j : ι}
    (hscore : msvvWeight (finalSpent rule b j / budget j) * b t j ≤
      msvvStepScore rule b budget t) :
    b t j ≤ msvvDualAlpha rule b budget t + b t j * msvvDualBeta budget (finalSpent rule b) j := by
  have := div_le_div_of_nonneg_right
    (show b t j * msvvWeight (finalSpent rule b j / budget j) ≤ msvvStepScore rule b budget t by
      linarith) one_sub_exp_neg_one_pos.le
  rw [mul_div_assoc, ← one_sub_msvvDualBeta, ← msvvDualAlpha] at this
  linarith

private theorem msvvTrunc_pointwise_le {T : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    {b : Fin T → ι → ℝ} {budget : ι → ℝ}
    (hB : ∀ j, 0 < budget j) (hb0 : ∀ t j, 0 ≤ b t j) (t : Fin T) (j : ι) :
    msvvWeight (finalSpent (msvvTruncRule budget) b j / budget j) * b t j ≤
      msvvStepScore (msvvTruncRule budget) b budget t := by
  classical
  set rule := msvvTruncRule budget
  have hsafe : StepSafe budget rule := stepSafe_msvvTrunc budget
  have hinv := hsafe.spent_mem (fun k => (hB k).le) hb0
  have hmono := hsafe.spentAt_le_final (fun k => (hB k).le) hb0 t j
  rcases lt_or_ge (spentAt rule b t.castSucc j) (budget j) with hlt | hge
  · exact msvvStepScore_ge_of_mem (hB j) (hb0 t j) hmono rfl (mem_filter.mpr ⟨mem_univ j, hlt⟩)
  · rw [show finalSpent rule b j = budget j from
        le_antisymm (hinv (Fin.last T) j).2 (hge.trans hmono),
      div_self (hB j).ne', msvvWeight, sub_self, Real.exp_zero, sub_self, zero_mul]
    exact msvvStepScore_nonneg hB hb0 (fun t' k => (hinv t' k).2) t

/-- **Continuous trade-off inequality** for **MSVV Algorithm 1** (truncated spend), the continuous
analogue of [LahaiePennockSaberiVohra2007], Lemma 28.4, Eq. (28.13), p. 710. Holds against every
LP-feasible fractional solution `x` without assuming that `OPT` exhausts every budget. -/
theorem msvvTrunc_tradeoff {T : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    {b : Fin T → ι → ℝ} {budget : ι → ℝ} {x : Fin T → ι → ℝ}
    (hB : ∀ j, 0 < budget j) (hb0 : ∀ t j, 0 ≤ b t j)
    (hx : (LP.unit b budget).IsPrimalFeasible x) :
    ∑ j, msvvWeight (finalSpent (msvvTruncRule budget) b j / budget j) *
        (∑ t : Fin T, b t j * x t j) ≤
      ∑ t : Fin T,
        match choiceAt (msvvTruncRule budget) b t with
        | none => 0
        | some j =>
            msvvWeight (spentAt (msvvTruncRule budget) b t.castSucc j / budget j) * b t j := by
  have hinv := msvvTrunc_spent_mem (b := b) (fun k => (hB k).le) hb0
  change _ ≤ ∑ t : Fin T, msvvStepScore (msvvTruncRule budget) b budget t
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  refine (Finset.sum_le_sum (g := fun j => msvvStepScore (msvvTruncRule budget) b budget t * x t j)
    fun j _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (msvvTrunc_pointwise_le hB hb0 t j) (hx.nonneg t j)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hx.demand_le t)
    (msvvStepScore_nonneg hB hb0 (fun t' k => (hinv t' k).2) t)).trans_eq (mul_one _)

/-- **MSVV Algorithm 1 competitive-ratio upper bound (truncated spend)** — the revenue lower bound
half of [LahaiePennockSaberiVohra2007], Theorem 28.3 (pp. 709–711) and Exercise 28.6 (p. 716).

For every finite bid ratio `R ≥ 0` with `b t j ≤ R * budget j`, every positive budget profile
`budget`, and **every** feasible fractional LP solution `x` to Eq. (28.11) (**without** assuming
`OPT` exhausts budgets):
`(1 - exp (-1)) * exp (-R) * primalObj x ≤ revenue (msvvTruncRule budget) b`.

The companion optimality lower bound ("no deterministic or randomized online algorithm beats
`1 - 1/e`") is **not** proved here and stays open under issue `#7789`. No running-time claim is
made. -/
theorem msvvTrunc_competitive {T : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    {b : Fin T → ι → ℝ} {budget : ι → ℝ} {x : Fin T → ι → ℝ} {R : ℝ}
    (hB : ∀ j, 0 < budget j) (hb0 : ∀ t j, 0 ≤ b t j)
    (hbR : ∀ t j, b t j ≤ R * budget j)
    (hx : (LP.unit b budget).IsPrimalFeasible x) :
    (1 - Real.exp (-1)) * Real.exp (-R) * (LP.unit b budget).primalObj x ≤
      revenue (msvvTruncRule budget) b := by
  classical
  set rule := msvvTruncRule budget
  have hsafe : StepSafe budget rule := stepSafe_msvvTrunc budget
  have hinv := hsafe.spent_mem (fun j => (hB j).le) hb0
  refine msvv_rescale_le <| (LP.primalObj_le_dualObj hx
    ⟨msvvDualAlpha_nonneg hB hb0 fun t j => (hinv t j).2,
      msvvDualBeta_nonneg hB fun j => (hinv (Fin.last T) j).1,
      fun t j => msvvDual_bid_le_of_score (msvvTrunc_pointwise_le hB hb0 t j)⟩).trans ?_
  simp only [LP.dualObj, LP.unit, one_mul]
  exact msvv_dual_sum_le hsafe hB hb0 hbR fun _ _ hch =>
    (argmaxStep_choice_eq_some (by simpa only [choiceAt, rule, msvvTruncRule] using hch)).2

/-- **MSVV Algorithm 1 competitive-ratio upper bound (truncated spend)** lifted directly to the
keyword-frequency LP relaxation (28.11) `countLP` (`demand i = #{t | queries t = i}`). -/
theorem msvvTrunc_competitive_countLP {T : ℕ} {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [LinearOrder ι] {bid : κ → ι → ℝ} {budget : ι → ℝ}
    (queries : Fin T → κ) {x : κ → ι → ℝ} {R : ℝ}
    (hB : ∀ j, 0 < budget j) (hb0 : ∀ i j, 0 ≤ bid i j)
    (hbR : ∀ i j, bid i j ≤ R * budget j)
    (hx : (LP.countLP bid budget queries).IsPrimalFeasible x) :
    (1 - Real.exp (-1)) * Real.exp (-R) *
        (LP.countLP bid budget queries).primalObj x ≤
      revenue (msvvTruncRule budget) (fun t j => bid (queries t) j) := by
  obtain ⟨y, hy, hobj⟩ := LP.exists_unitPrimal_of_countLP queries hx
  rw [← hobj]
  exact msvvTrunc_competitive hB (fun t j => hb0 (queries t) j) (fun t j => hbR (queries t) j) hy

/-- **MSVV Algorithm 1 competitive-ratio upper bound (all-or-nothing spend)** — the revenue lower
bound half of [LahaiePennockSaberiVohra2007], Theorem 28.3 (pp. 709–711) and Exercise 28.6
(p. 716), when a query is assigned to `j` only if `s j + b t j ≤ budget j`.

For every `0 ≤ R ≤ 1` with `b t j ≤ R * budget j` and **every** feasible fractional LP solution `x`
to Eq. (28.11) (**without** assuming `OPT` exhausts budgets):
`(1 - exp (-1)) * (1 - R) * exp (-R) * primalObj x ≤ revenue (msvvAllOrNothingRule budget) b`.

The matching optimality lower bound stays open under issue `#7789`. No running-time claim is made.
-/
theorem msvvAllOrNothing_competitive {T : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    {b : Fin T → ι → ℝ} {budget : ι → ℝ} {x : Fin T → ι → ℝ} {R : ℝ}
    (hB : ∀ j, 0 < budget j) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hb0 : ∀ t j, 0 ≤ b t j) (hbR : ∀ t j, b t j ≤ R * budget j)
    (hx : (LP.unit b budget).IsPrimalFeasible x) :
    (1 - Real.exp (-1)) * (1 - R) * Real.exp (-R) * (LP.unit b budget).primalObj x ≤
      revenue (msvvAllOrNothingRule budget) b := by
  classical
  set rule := msvvAllOrNothingRule budget
  have hB0 : ∀ j, 0 ≤ budget j := fun j => (hB j).le
  have hsafe : StepSafe budget rule := stepSafe_msvvAllOrNothing budget
  have hinv := hsafe.spent_mem hB0 hb0
  let α : Fin T → ℝ := msvvDualAlpha rule b budget
  let βT : ι → ℝ := msvvDualBeta budget (finalSpent rule b)
  let β : ι → ℝ := fun j => if (1 - R) * budget j < finalSpent rule b j then 1 else βT j
  have hdual : (LP.unit b budget).IsDualFeasible α β :=
    aon_isDualFeasible (msvvDualAlpha_nonneg hB hb0 fun t j => (hinv t j).2)
      (msvvDualBeta_nonneg hB fun k => (hinv (Fin.last T) k).1) hbR
      (hsafe.spentAt_le_final hB0 hb0) fun t j hfit =>
        msvvDual_bid_le_of_score <| msvvStepScore_ge_of_mem (hB j) (hb0 t j)
          (hsafe.spentAt_le_final hB0 hb0 t j) rfl (mem_filter.mpr ⟨mem_univ j, hfit⟩)
  have hbase : ∑ j, budget j * βT j + ∑ t : Fin T, α t ≤
      revenue rule b * (Real.exp 1 / (Real.exp 1 - 1)) * Real.exp R :=
    msvv_dual_sum_le hsafe hB hb0 hbR fun t j hch => by
      obtain ⟨harg, hpay⟩ := argmaxStep_choice_eq_some
        (by simpa only [choiceAt, rule, msvvAllOrNothingRule] using hch)
      rw [show paymentAt rule b t = b t j from hpay,
        min_eq_left (by linarith [(mem_filter.mp (argmaxOver_mem harg)).2])]
  have hboost : (1 - R) * ∑ j, budget j * (β j - βT j) ≤
      R * (Real.exp 1 / (Real.exp 1 - 1)) * revenue rule b := by
    rw [Finset.mul_sum, revenue, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hfin : 0 ≤ finalSpent rule b j ∧ finalSpent rule b j ≤ budget j := hinv (Fin.last T) j
    by_cases hhigh : (1 - R) * budget j < finalSpent rule b j
    · simp only [β, βT, hhigh, ↓reduceIte, one_sub_msvvDualBeta, msvvWeight_eq_dual_factor]
      simp only [← mul_div_assoc, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ exp_one_sub_one_pos.le
      have hsub : Real.exp 1 - Real.exp (finalSpent rule b j / budget j) ≤ R * Real.exp 1 :=
        (exp_one_sub_exp_le _).trans
          (by nlinarith [(le_div_iff₀ (hB j)).mpr hhigh.le, Real.exp_pos 1])
      have hnn : 0 ≤ Real.exp 1 - Real.exp (finalSpent rule b j / budget j) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr ((div_le_one (hB j)).mpr hfin.2))
      nlinarith [mul_le_mul_of_nonneg_right hhigh.le hnn, mul_le_mul_of_nonneg_left hsub hfin.1]
    · simp only [β, hhigh, ↓reduceIte, sub_self, mul_zero]
      exact mul_nonneg
        (mul_nonneg hR0 (div_nonneg (Real.exp_pos 1).le exp_one_sub_one_pos.le)) hfin.1
  have h1 := mul_le_mul_of_nonneg_left (LP.primalObj_le_dualObj hx hdual) (sub_nonneg.mpr hR1)
  have h2 := mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hR1)
  have hc : 0 ≤ revenue rule b * (Real.exp 1 / (Real.exp 1 - 1)) :=
    mul_nonneg (Finset.sum_nonneg fun j _ => (hinv (Fin.last T) j).1)
      (div_nonneg (Real.exp_pos 1).le exp_one_sub_one_pos.le)
  have hR : (1 - R) * Real.exp R + R ≤ Real.exp R := by nlinarith [Real.one_le_exp hR0]
  rw [show (LP.unit b budget).dualObj α β = ∑ j, budget j * β j + ∑ t, α t by
    simp [LP.dualObj, LP.unit]] at h1
  simp only [mul_sub, Finset.sum_sub_distrib] at hboost
  simpa [mul_assoc, mul_left_comm] using msvv_rescale_le
    (a := (1 - R) * (LP.unit b budget).primalObj x)
    (by nlinarith [mul_le_mul_of_nonneg_left hR hc])

/-- **MSVV Algorithm 1 competitive-ratio upper bound (all-or-nothing spend)** lifted directly to the
keyword-frequency LP relaxation (28.11) `countLP` (`demand i = #{t | queries t = i}`). -/
theorem msvvAllOrNothing_competitive_countLP {T : ℕ} {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [LinearOrder ι] {bid : κ → ι → ℝ} {budget : ι → ℝ}
    (queries : Fin T → κ) {x : κ → ι → ℝ} {R : ℝ}
    (hB : ∀ j, 0 < budget j) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hb0 : ∀ i j, 0 ≤ bid i j) (hbR : ∀ i j, bid i j ≤ R * budget j)
    (hx : (LP.countLP bid budget queries).IsPrimalFeasible x) :
    (1 - Real.exp (-1)) * (1 - R) * Real.exp (-R) *
        (LP.countLP bid budget queries).primalObj x ≤
      revenue (msvvAllOrNothingRule budget) (fun t j => bid (queries t) j) := by
  obtain ⟨y, hy, hobj⟩ := LP.exists_unitPrimal_of_countLP queries hx
  rw [← hobj]
  exact msvvAllOrNothing_competitive hB hR0 hR1
    (fun t j => hb0 (queries t) j) (fun t j => hbR (queries t) j) hy

/-- As the bid-to-budget ratio `R → 0`, the truncated-spend MSVV competitive factor converges to
`1 - exp (-1)` (`1 - 1 / e`). -/
theorem tendsto_msvvTrunc_factor :
    Filter.Tendsto (fun R : ℝ => (1 - Real.exp (-1)) * Real.exp (-R))
      (nhds 0) (nhds (1 - Real.exp (-1))) := by
  simpa using tendsto_const_nhds.mul ((Real.continuous_exp.comp continuous_neg).tendsto 0)

/-- As the bid-to-budget ratio `R → 0`, the all-or-nothing MSVV competitive factor converges to
`1 - exp (-1)` (`1 - 1 / e`). -/
theorem tendsto_msvvAllOrNothing_factor :
    Filter.Tendsto (fun R : ℝ => (1 - Real.exp (-1)) * (1 - R) * Real.exp (-R))
      (nhds 0) (nhds (1 - Real.exp (-1))) := by
  simpa using ((tendsto_const_nhds (x := 1 - Real.exp (-1))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (Filter.tendsto_id (x := nhds 0)))).mul
    ((Real.continuous_exp.comp continuous_neg).tendsto 0)

/-! ### Discrete `k`-bucket geometric series (NRTV displays 28.12–28.13, pp. 710–711) -/

/-- Discrete trade-off function `Φ(s) = 1 - (1 - 1 / k) ^ (k - s)`
([LahaiePennockSaberiVohra2007], §28.4.1, display (28.12), p. 710). -/
@[expose] noncomputable def discretePhi (k s : ℕ) : ℝ :=
  1 - (1 - 1 / (k : ℝ)) ^ (k - s)

private theorem discretePhi_nonneg {k : ℕ} (hk : 0 < k) (s : ℕ) : 0 ≤ discretePhi k s := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [discretePhi, sub_nonneg]
  exact pow_le_one₀ (sub_nonneg.mpr ((div_le_one hkpos).mpr (by exact_mod_cast hk)))
    (sub_le_self _ (by positivity))

private theorem sum_discretePhi_range_eq (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j ≤ k) :
    (1 / (k : ℝ)) * ∑ i ∈ Finset.range j, discretePhi k (i + 1) =
      (j : ℝ) / k + discretePhi k j - discretePhi k 0 := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih (Nat.le_of_succ_le hj)]
    have hpow : (1 - 1 / (k : ℝ)) ^ (k - m) =
        (1 - 1 / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ (k - (m + 1)) := by
      rw [← pow_succ', show k - (m + 1) + 1 = k - m by omega]
    simp only [discretePhi, Nat.cast_add, Nat.cast_one, hpow]
    field_simp [(Nat.cast_pos.mpr hk).ne']
    ring

private theorem discretePhi_sum_w_le {k : ℕ} (hk : 0 < k) {s w : Fin (k + 1) → ℝ}
    (hw : ∀ i : Fin (k + 1), 0 < i.val → w i ≤ (∑ j : Fin (k + 1) with i ≤ j, s j) / k) :
    ∑ i : Fin (k + 1), discretePhi k i.val * w i ≤
      discretePhi k 0 * w 0 + (∑ j, (j.val : ℝ) / k * s j) +
        (∑ j, discretePhi k j.val * s j) - discretePhi k 0 * (∑ j, s j) := by
  rw [Fin.sum_univ_succ, Fin.val_zero]
  have h1 : ∑ i : Fin k, discretePhi k i.succ.val * w i.succ ≤
      ∑ j : Fin (k + 1), ((j.val : ℝ) / k + discretePhi k j.val - discretePhi k 0) * s j := by
    refine (Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (hw i.succ (Nat.succ_pos _)) (discretePhi_nonneg hk _)).trans_eq
        (by rw [Fin.val_succ, div_eq_inv_mul, ← one_div, mul_left_comm])).trans_eq ?_
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sum_discretePhi_range_eq k hk j.val (Nat.le_of_lt_succ j.isLt), ← Finset.sum_filter]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_filter,
      show ∑ i : Fin k, (if i.succ ≤ j then discretePhi k (i.val + 1) else 0) =
        ∑ i ∈ Finset.range j.val, discretePhi k (i + 1) by
          simp_rw [Fin.le_def, Fin.val_succ]
          rw [Fin.sum_univ_eq_sum_range
              (fun i => if i + 1 ≤ j.val then discretePhi k (i + 1) else 0) k,
            ← Finset.sum_filter]
          congr 1
          ext i
          simp only [mem_filter, mem_range]
          omega]
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  linarith

/-- The exact discrete geometric-series step proving NRTV p. 710–711 from display (28.13)
(correcting the printed inner index typo `∑_{j=0}^i Φ(i)` → `∑_{j=0}^i Φ(j)` on p. 710).
Given `∑ i, Φ(i) s_i ≤ ∑ i, Φ(i) w_i` and `w_i ≤ (∑_{j ≥ i} s_j) / k`, yields
`(1 - 1 / k) * Φ(0) * ∑ s_i ≤ ∑ (i / k) * s_i`. -/
theorem discretePhi_tradeoff {k : ℕ} (hk : 0 < k) {s w : Fin (k + 1) → ℝ}
    (htrade : ∑ i, discretePhi k i.val * s i ≤ ∑ i, discretePhi k i.val * w i)
    (hw : ∀ i : Fin (k + 1), w i ≤ (∑ j : Fin (k + 1) with i ≤ j, s j) / k) :
    (1 - 1 / (k : ℝ)) * discretePhi k 0 * (∑ i, s i) ≤
      ∑ i, (i.val : ℝ) / k * s i := by
  have h0 := mul_le_mul_of_nonneg_left (hw 0) (discretePhi_nonneg hk 0)
  simp only [Fin.zero_le, filter_true] at h0
  linarith [discretePhi_sum_w_le hk (fun i _ => hw i),
    show discretePhi k 0 * ((∑ j, s j) / k) = (1 / (k : ℝ)) * discretePhi k 0 * ∑ j, s j by ring]

/-- Exact error-free version of `discretePhi_tradeoff` when no budget is spent inside the empty
zero-interval `(-1/k, 0]` (`w 0 = 0`): `Φ(0) * ∑ s_i ≤ ∑ (i / k) * s_i`. -/
theorem discretePhi_tradeoff_zero {k : ℕ} (hk : 0 < k) {s w : Fin (k + 1) → ℝ}
    (htrade : ∑ i, discretePhi k i.val * s i ≤ ∑ i, discretePhi k i.val * w i)
    (hw0 : w 0 = 0)
    (hw : ∀ i : Fin (k + 1), 0 < i.val → w i ≤ (∑ j : Fin (k + 1) with i ≤ j, s j) / k) :
    discretePhi k 0 * (∑ i, s i) ≤ ∑ i, (i.val : ℝ) / k * s i := by
  linarith [discretePhi_sum_w_le hk hw, show discretePhi k 0 * w 0 = 0 by simp [hw0]]

/-- As the discretization `k → ∞`, `discretePhi k 0 = 1 - (1 - 1 / k) ^ k` converges to
`1 - exp (-1)` ([LahaiePennockSaberiVohra2007], §28.4.1, p. 711). -/
theorem tendsto_discretePhi_zero :
    Filter.Tendsto (fun k : ℕ => discretePhi k 0) Filter.atTop (nhds (1 - Real.exp (-1))) :=
  (tendsto_const_nhds.sub (Real.tendsto_one_add_div_pow_exp (-1))).congr fun _ => by
    simp only [discretePhi, Nat.sub_zero, sub_eq_add_neg, neg_div]

end Cslib.Algorithms.Lean.OnlineMatching.AdWords
