/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.MultiUnit
public import CslibFrontier.GameTheory.Mechanism.OptimalAuction
public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.GSP
public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.VCG
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separable-CTR sponsored search, weighted ranking auctions, and Myerson's optimal slot auction

This module extends the unit-weight bidder-independent sponsored search model of
`CslibFrontier.GameTheory.Mechanism.SponsoredSearch.{EnvyFree,GSP,VCG}` to separable
click-through rates `αᵢⱼ = μᵢ βⱼ`, weighted ranking mechanisms, quality-weighted GSP, and
Myerson's revenue-maximizing slot auction, following [LahaiePennockSaberiVohra2007], Chapter 28,
§§28.2–28.3 (pp. 701–707) and Exercises 28.1–28.4 (p. 715):

1. **Exercise 28.1 (p. 715):** under any strictly decreasing positive CTRs `μ : Fin 2 → ℝ`, there
   exists a tie-robust, no-overbidding unit-weight GSP Nash equilibrium that is neither optimal
   nor locally envy-free (`exists_isGSPEquilibrium_not_isLocallyEnvyFree`).
2. **Separable CTRs & Exercise 28.2 (p. 715):** with `αᵢⱼ = μᵢ βⱼ`, social welfare
   `sepWelfare μ β v σ = ∑ i, μ i * β (σ i) * v (σ i)` is maximized iff `σ` ranks bidders in
   decreasing order of `β j * v j` (`isSepOptimal_iff_isAssortative`), and Clarke-pivot VCG
   payments equal `minEnvyFreePrice μ (fun j => β j * v j) σ` on assigned bidders and `0` on
   unassigned bidders (`vcg_sepSlot_payment_eq`, `vcg_sepSlot_payment_unassigned_eq_zero`).
3. **Weighted ranking auctions, Eq. (28.8), & Exercise 28.3 (pp. 704–705, 715):** ranking bidders
   by score `w j * b j` (`w j > 0`) induces a monotone expected-CTR allocation rule
   `weightedRankingAlloc μ β w` that decomposes as a nonnegative combination of
   `SingleParameter.MultiUnit.allocation (r + 1)` scaled by `w`. Evaluating Myerson's payment
   integral (28.8) gives the closed-form step-sum rule `weightedRankingPayment`
   (`weightedRankingPayment_eq_myersonPayment`), yielding the unique normalized DSIC mechanism
   for this allocation rule (`weightedRankingMechanism_isDSIC`, `weightedRankingMechanism_isIR`,
   `weightedRankingMechanism_isNormalized`, `isDSIC_weightedRanking_payment_unique`). When
   `w = β`, this recovers the VCG payments of Exercise 28.2
   (`weightedRankingPayment_eq_minEnvyFreePrice_of_rank`).
4. **Quality-weighted GSP (`wⱼ = βⱼ`) & Exercise 28.4(a,b,c) (p. 715):** exact inequality
   characterization of tie-robust full-information Nash equilibria
   (`isWeightedGSPEquilibrium_iff`, reducing to the unit-weight `isGSPEquilibrium_iff` of
   `CslibFrontier.GameTheory.Mechanism.SponsoredSearch.GSP`), and, for strictly decreasing
   positive `μ`, strengthening to locally envy-free equilibria
   (`isWeightedGSPEquilibrium_of_isLocallyEnvyFree`), `βⱼ vⱼ` ordering and welfare optimality
   (`isSepOptimal_of_isLocallyEnvyFree`), and the minimum-revenue locally envy-free equilibrium
   `weightedMinEnvyFreeBid` (`weightedGspRevenue_minEnvyFreeBid_le`), whose slot payments match
   VCG.
5. **Myerson's revenue-maximizing slot auction (§28.3.1, p. 703):** instantiates
   `SingleParameter.integral_sum_payment_le_myerson` to the feasible slot CTR set
   `slotFeasible μ β` (`integral_sum_payment_le_myersonSlot`), proves DSIC and IR for independent
   regular value distributions (`myersonSlotMechanism_isDSIC`, `myersonSlotMechanism_isIR`), and
   identifies the i.i.d. bidder-independent Myerson payment with the generalized Vickrey slot
   payment with reserve price `r` (`myersonPayment_myersonSlotAlloc_iid`).

No running-time claims are made.

## Main definitions

* `Cslib.GameTheory.SponsoredSearch.sepSlotAlloc`, `sepWelfare`, `IsSepOptimal`: separable-CTR
  expected clicks, social welfare, and welfare optimality (`αᵢⱼ = μᵢ βⱼ`).
* `Cslib.GameTheory.SponsoredSearch.slotStep`: CTR drop `μ r - μ (r + 1)` (`μ k = 0`).
* `Cslib.GameTheory.SponsoredSearch.weightedRankingAlloc`, `weightedRankingPayment`,
  `weightedRankingMechanism`: score-weighted ranking allocation (`sⱼ = wⱼ bⱼ`) and its unique
  normalized DSIC payment rule (Eq. 28.8, Exercise 28.3).
* `Cslib.GameTheory.SponsoredSearch.weightedGspPerClickPrice`, `weightedGspSlotPrice`,
  `weightedGspUtility`, `IsWeightedGSPEquilibrium`, `weightedMinEnvyFreeBid`: Google
  quality-weighted GSP (`wⱼ = βⱼ`) model and minimum-revenue equilibrium (Exercise 28.4).
* `Cslib.GameTheory.SponsoredSearch.slotFeasible`, `myersonSlotAlloc`: partial slot-assignment
  CTR feasibility set and virtual-welfare-maximizing slot allocation (§28.3.1).

## Main results

* `Cslib.GameTheory.SponsoredSearch.exists_isGSPEquilibrium_not_isLocallyEnvyFree`: Exercise 28.1.
* `Cslib.GameTheory.SponsoredSearch.isSepOptimal_iff_isAssortative`, `vcg_sepSlot_payment_eq`:
  Exercise 28.2.
* `Cslib.GameTheory.SponsoredSearch.weightedRankingPayment_eq_myersonPayment`,
  `weightedRankingMechanism_isDSIC`, `weightedRankingPayment_eq_minEnvyFreePrice_of_rank`:
  Eq. (28.8) and Exercise 28.3.
* `Cslib.GameTheory.SponsoredSearch.isWeightedGSPEquilibrium_iff`,
  `isWeightedGSPEquilibrium_of_isLocallyEnvyFree`, `isSepOptimal_of_isLocallyEnvyFree`,
  `weightedGspRevenue_minEnvyFreeBid_le`:
  Exercise 28.4(a,b,c).
* `Cslib.GameTheory.SponsoredSearch.integral_sum_payment_le_myersonSlot`,
  `myersonPayment_myersonSlotAlloc_iid`: §28.3.1 Myerson optimal slot auction and reserve-price
  generalized Vickrey characterization.

## References

* [S. Lahaie, D. M. Pennock, A. Saberi, and R. V. Vohra, *Sponsored Search Auctions*, Ch. 28 in
  *Algorithmic Game Theory*][LahaiePennockSaberiVohra2007]
* [R. B. Myerson, *Optimal auction design*][Myerson1981]
-/

open MeasureTheory Set

public section

namespace Cslib.GameTheory.SponsoredSearch

open Cslib.GameTheory.SingleParameter

variable {k : ℕ} {ι : Type*}

/-! ### Exercise 28.1: A non-locally-envy-free GSP Nash equilibrium -/

/-- **Exercise 28.1** ([LahaiePennockSaberiVohra2007], p. 715): under *any* strictly decreasing
positive CTRs `μ : Fin 2 → ℝ`, not every full-information equilibrium of the unit-weight GSP
auction is locally envy-free. Specifically, with `r = μ 1 / μ 0 ∈ (0, 1)`, values
`v = ![1, 1 - r / 2]`, and no-overbidding bids `b = ![0, 1 - r / 2]`, the reversed assignment
`swap` (`0 ↦ 1, 1 ↦ 0`) is a tie-robust GSP equilibrium (`IsGSPEquilibrium`) that is neither
optimal nor locally envy-free for any slot prices. -/
theorem exists_isGSPEquilibrium_not_isLocallyEnvyFree {μ : Fin 2 → ℝ}
    (hμ : StrictAnti μ) (hμ_pos : ∀ i, 0 < μ i) :
    ∃ (v b : Fin 2 → ℝ) (σ : Fin 2 ↪ Fin 2),
      (∀ j, 0 ≤ v j) ∧
      (∀ j, b j ≤ v j) ∧
      IsGSPEquilibrium μ v b σ ∧
      ¬IsOptimal μ v σ ∧
      ¬∃ p : Fin 2 → ℝ, IsLocallyEnvyFree μ v σ p := by
  have hμ0 : 0 < μ 0 := hμ_pos 0
  have hμ1 : 0 < μ 1 := hμ_pos 1
  have hμlt : μ 1 < μ 0 := hμ (by decide : (0 : Fin 2) < 1)
  set r : ℝ := μ 1 / μ 0
  have hr_pos : 0 < r := div_pos hμ1 hμ0
  have hr_lt : r < 1 := (div_lt_one hμ0).mpr hμlt
  let v : Fin 2 → ℝ := ![1, 1 - r / 2]
  let b : Fin 2 → ℝ := ![0, 1 - r / 2]
  let σ : Fin 2 ↪ Fin 2 := (Equiv.swap (0 : Fin 2) 1).toEmbedding
  have hσ0 : σ 0 = 1 := rfl
  have hσ1 : σ 1 = 0 := rfl
  have hall (j : Fin 2) : j ∈ Set.range σ := (Equiv.swap (0 : Fin 2) 1).surjective j
  -- Both slots pay `0` per click: `b (σ 1) = 0`, and no bidder is left unassigned.
  have hmax : maxUnassignedValue b σ = 0 := dite_eq_right fun ⟨j, hj⟩ => (Finset.mem_sdiff.mp hj).2
    (Finset.mem_map.mpr <| (hall j).imp fun _ h => ⟨Finset.mem_univ _, h⟩)
  have hp (i : Fin 2) : gspPerClickPrice b σ i = 0 := by
    fin_cases i <;> simp [gspPerClickPrice, nextSlotValue, hmax, hσ1, b]
  have heq : IsGSPEquilibrium μ v b σ := by
    refine (isGSPEquilibrium_iff fun i => (hμ_pos i).le).mpr ⟨fun j => ?_,
      ⟨fun a c hac => ?_, fun _ x hx => (hx (hall x)).elim⟩, fun i s hsi => ?_, fun i s his => ?_,
      fun _ ⟨j, hj⟩ => (hj (hall j)).elim, fun j hj => (hj (hall j)).elim⟩
    · fin_cases j <;> simp [b]; linarith
    · rcases (by decide : ∀ a c : Fin 2, a ≤ c → a = c ∨ a = 0 ∧ c = 1) a c hac with
        rfl | ⟨rfl, rfl⟩
      · exact le_rfl
      · change b (σ 1) ≤ b (σ 0)
        simp only [hσ0, hσ1, b, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
    · obtain ⟨rfl, rfl⟩ : i = 1 ∧ s = 0 := by revert i s; decide
      simp only [hp, hσ0, hσ1, v, b, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [mul_div_cancel₀ (μ 1) hμ0.ne']
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ s = 1 := by revert i s; decide
      simp only [hp, hσ0, v, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact mul_le_mul_of_nonneg_right hμlt.le (by linarith)
  have hnotopt : ¬IsOptimal μ v σ := by
    intro hopt
    have h := hopt (Function.Embedding.refl (Fin 2))
    have h1 : welfare μ v σ = μ 0 * (1 - r / 2) + μ 1 * 1 := by
      simp only [welfare, Fin.sum_univ_two, hσ0, hσ1, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : welfare μ v (Function.Embedding.refl (Fin 2)) = μ 0 * 1 + μ 1 * (1 - r / 2) := by
      simp only [welfare, Fin.sum_univ_two, Function.Embedding.refl_apply, v,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  refine ⟨v, b, σ, ?_, ?_, heq, hnotopt, fun h =>
    hnotopt ((isOptimal_iff_exists_isLocallyEnvyFree hμ hμ_pos).mpr h)⟩
  · intro j; match j with | 0 => exact zero_le_one | 1 => change 0 ≤ 1 - r / 2; linarith
  · intro j; match j with | 0 => exact zero_le_one | 1 => exact le_rfl

/-! ### Separable CTRs `αᵢⱼ = μᵢ βⱼ` and Exercise 28.2 -/

/-- Expected click-through rate allocated to bidder `j` under separable CTRs `αᵢⱼ = μᵢ βⱼ` and
slot assignment `σ : Fin k ↪ ι` ([LahaiePennockSaberiVohra2007], Exercise 28.2, p. 715). -/
@[expose] def sepSlotAlloc [DecidableEq ι] (μ : Fin k → ℝ) (β : ι → ℝ) (σ : Fin k ↪ ι) (j : ι) :
    ℝ :=
  β j * slotAlloc μ σ j

/-- An assigned bidder `σ i` receives expected CTR `μ i * β (σ i)`. -/
@[simp]
theorem sepSlotAlloc_apply_slot [DecidableEq ι] (μ : Fin k → ℝ) (β : ι → ℝ) (σ : Fin k ↪ ι)
    (i : Fin k) : sepSlotAlloc μ β σ (σ i) = μ i * β (σ i) := by
  rw [sepSlotAlloc, slotAlloc_apply_slot, mul_comm]

/-- An unassigned bidder `j ∉ Set.range σ` receives expected CTR `0`. -/
theorem sepSlotAlloc_of_not_mem_range [DecidableEq ι] (μ : Fin k → ℝ) (β : ι → ℝ)
    (σ : Fin k ↪ ι) {j : ι} (hj : j ∉ Set.range σ) : sepSlotAlloc μ β σ j = 0 := by
  rw [sepSlotAlloc, slotAlloc_of_not_mem_range μ σ hj, mul_zero]

/-- Social welfare `∑ i, μ i * β (σ i) * v (σ i)` under separable CTRs `αᵢⱼ = μᵢ βⱼ`. -/
@[expose] def sepWelfare (μ : Fin k → ℝ) (β v : ι → ℝ) (σ : Fin k ↪ ι) : ℝ :=
  ∑ i : Fin k, μ i * β (σ i) * v (σ i)

/-- Separable-CTR welfare equals bidder-independent welfare with quality-weighted values
`fun j => β j * v j`. -/
theorem sepWelfare_eq_welfare (μ : Fin k → ℝ) (β v : ι → ℝ) (σ : Fin k ↪ ι) :
    sepWelfare μ β v σ = welfare μ (fun j => β j * v j) σ :=
  Finset.sum_congr rfl fun _ _ => by ring

/-- An assignment `σ : Fin k ↪ ι` is **separably optimal** if it maximizes `sepWelfare μ β v`
over all full assignments `Fin k ↪ ι`. -/
@[expose] def IsSepOptimal (μ : Fin k → ℝ) (β v : ι → ℝ) (σ : Fin k ↪ ι) : Prop :=
  ∀ τ : Fin k ↪ ι, sepWelfare μ β v τ ≤ sepWelfare μ β v σ

theorem isSepOptimal_iff_isOptimal (μ : Fin k → ℝ) (β v : ι → ℝ) (σ : Fin k ↪ ι) :
    IsSepOptimal μ β v σ ↔ IsOptimal μ (fun j => β j * v j) σ := by
  simp only [IsSepOptimal, IsOptimal, sepWelfare_eq_welfare]

/-- **Exercise 28.2 (efficiency)** ([LahaiePennockSaberiVohra2007], p. 715): under separable CTRs
`αᵢⱼ = μᵢ βⱼ` with strictly decreasing positive position effects `μ`, an assignment is efficient
if and only if it ranks bidders in decreasing order of `β j * v j`. -/
theorem isSepOptimal_iff_isAssortative [Finite ι] {μ : Fin k → ℝ} {β v : ι → ℝ} {σ : Fin k ↪ ι}
    (hμ : StrictAnti μ) (hμ_pos : ∀ i, 0 < μ i) :
    IsSepOptimal μ β v σ ↔ IsAssortative (fun j => β j * v j) σ :=
  (isSepOptimal_iff_isOptimal μ β v σ).trans (isOptimal_iff_isAssortative hμ hμ_pos)

/-- Under separable CTRs, the linear valuation profile with per-click values `v` equals the
bidder-independent linear valuation profile with effective values `fun j => β j * v j`. -/
theorem linearProfile_sepSlotAlloc_eq [DecidableEq ι] (μ : Fin k → ℝ) (β v : ι → ℝ) :
    Mechanism.linearProfile (sepSlotAlloc μ β) v =
      Mechanism.linearProfile (slotAlloc μ) (fun j => β j * v j) := by
  funext j ω
  simp only [Mechanism.linearProfile_apply, Mechanism.linearValuation_apply, sepSlotAlloc]
  ring

/-- **Exercise 28.2 (VCG payments)** ([LahaiePennockSaberiVohra2007], p. 715): under separable
CTRs `αᵢⱼ = μᵢ βⱼ`, for any outcome rule `f` returning an assortative assignment `σ` for
`fun j => β j * v j`, bidder `σ t`'s Clarke-pivot VCG payment equals
`minEnvyFreePrice μ (fun j => β j * v j) σ t`. -/
theorem vcg_sepSlot_payment_eq [Fintype ι] [DecidableEq ι]
    [Fintype (Fin k ↪ ι)] [Nonempty (Fin k ↪ ι)]
    (f : (ι → (Fin k ↪ ι) → ℝ) → Fin k ↪ ι) {μ : Fin k → ℝ} {β v : ι → ℝ} {σ : Fin k ↪ ι}
    (hfσ : f (Mechanism.linearProfile (sepSlotAlloc μ β) v) = σ)
    (hσ : IsAssortative (fun j => β j * v j) σ)
    (hμ : Antitone μ) (hμ_nonneg : ∀ i, 0 ≤ μ i)
    (hβ : ∀ j, 0 ≤ β j) (hv : ∀ j, 0 ≤ v j) (t : Fin k) :
    (Mechanism.vcg f).payment (Mechanism.linearProfile (sepSlotAlloc μ β) v) (σ t) =
      minEnvyFreePrice μ (fun j => β j * v j) σ t := by
  rw [linearProfile_sepSlotAlloc_eq] at hfσ ⊢
  exact vcg_payment_slot_eq_minEnvyFreePrice f hfσ hσ hμ hμ_nonneg
    (fun j => mul_nonneg (hβ j) (hv j)) t

/-- Under separable CTRs, every unassigned bidder pays `0` in the Clarke-pivot VCG mechanism. -/
theorem vcg_sepSlot_payment_unassigned_eq_zero [Fintype ι] [DecidableEq ι]
    [Fintype (Fin k ↪ ι)] [Nonempty (Fin k ↪ ι)]
    (f : (ι → (Fin k ↪ ι) → ℝ) → Fin k ↪ ι) {μ : Fin k → ℝ} {β v : ι → ℝ} {σ : Fin k ↪ ι}
    (hfσ : f (Mechanism.linearProfile (sepSlotAlloc μ β) v) = σ)
    (hσ : IsAssortative (fun j => β j * v j) σ)
    (hμ : Antitone μ) (hμ_nonneg : ∀ i, 0 ≤ μ i)
    (hβ : ∀ j, 0 ≤ β j) (hv : ∀ j, 0 ≤ v j) {x : ι} (hx : x ∉ Set.range σ) :
    (Mechanism.vcg f).payment (Mechanism.linearProfile (sepSlotAlloc μ β) v) x = 0 := by
  rw [linearProfile_sepSlotAlloc_eq] at hfσ ⊢
  exact vcg_payment_unassigned_eq_zero f hfσ hσ hμ hμ_nonneg
    (fun j => mul_nonneg (hβ j) (hv j)) hx

/-! ### Weighted ranking auctions, Eq. (28.8), and Exercise 28.3 -/

/-- Position CTR step drop `μ r - μ (r + 1)` at slot `r : Fin k` (with `μ k = 0`). -/
@[expose] def slotStep (μ : Fin k → ℝ) (r : Fin k) : ℝ :=
  μ r - if h : r.val + 1 < k then μ ⟨r.val + 1, h⟩ else 0

theorem slotStep_nonneg {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nonneg : ∀ i, 0 ≤ μ i) (r : Fin k) :
    0 ≤ slotStep μ r := by
  unfold slotStep
  split_ifs with h
  · exact sub_nonneg.mpr (hμ (Fin.le_def.mpr (Nat.le_succ r.val)))
  · rw [sub_zero]; exact hμ_nonneg r

/-- Telescoping sum: summing `slotStep μ r` over `r ≥ i` recovers `μ i`. -/
theorem sum_Ici_slotStep (μ : Fin k → ℝ) (i : Fin k) :
    ∑ r ∈ Finset.Ici i, slotStep μ r = μ i := by
  have hdown (d : ℕ) : ∀ hd : d < k,
      ∑ r ∈ Finset.Ici (⟨k - 1 - d, by omega⟩ : Fin k), slotStep μ r =
        μ ⟨k - 1 - d, by omega⟩ := by
    induction d with
    | zero =>
      intro hd
      have hIci : Finset.Ici (⟨k - 1 - 0, by omega⟩ : Fin k) = {⟨k - 1 - 0, by omega⟩} := by
        ext r; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
      rw [hIci, Finset.sum_singleton, slotStep]
      have hnot : ¬(k - 1 - 0 + 1 < k) := by omega
      simp only [hnot, ↓reduceDIte, sub_zero]
    | succ n ih =>
      intro hd
      let cur : Fin k := ⟨k - 1 - (n + 1), by omega⟩
      let nxt : Fin k := ⟨k - 1 - n, by omega⟩
      have hIci : Finset.Ici cur = insert cur (Finset.Ici nxt) := by
        ext r; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff, cur, nxt]
        omega
      have hnotmem : cur ∉ Finset.Ici nxt := by
        simp only [Finset.mem_Ici, Fin.le_def, cur, nxt]; omega
      rw [hIci, Finset.sum_insert hnotmem, ih (by omega)]
      have hlt : cur.val + 1 < k := by dsimp [cur]; omega
      have hnxt : (⟨cur.val + 1, hlt⟩ : Fin k) = nxt := Fin.ext (by dsimp [cur, nxt]; omega)
      simp only [slotStep, hlt, ↓reduceDIte, hnxt]
      ring
  have heq : (⟨k - 1 - (k - 1 - i.val), by omega⟩ : Fin k) = i :=
    Fin.ext (by dsimp; omega)
  simpa only [heq] using hdown (k - 1 - i.val) (by omega)

private theorem slotStep_sum_ind (μ : Fin k → ℝ) (c : ℝ) (m : ℕ) (P : Prop) [Decidable P] :
    (if h : m < k ∧ P then μ ⟨m, h.1⟩ * c else 0) =
      ∑ r : Fin k, (slotStep μ r * c) * (if m < r.val + 1 ∧ P then 1 else 0) := by
  by_cases hP : P
  · by_cases hm : m < k
    · rw [dite_eq_left ⟨hm, hP⟩]
      let i : Fin k := ⟨m, hm⟩
      calc μ i * c
          = (∑ r ∈ Finset.Ici i, slotStep μ r) * c := by rw [sum_Ici_slotStep]
        _ = ∑ r ∈ Finset.Ici i, slotStep μ r * c := Finset.sum_mul ..
        _ = ∑ r : Fin k, (slotStep μ r * c) * (if m < r.val + 1 ∧ P then 1 else 0) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici i))]
            · refine Finset.sum_congr rfl fun r hr => ?_
              have hle : i ≤ r := Finset.mem_Ici.mp hr
              have hle' : m ≤ r.val := hle
              rw [ite_eq_left ⟨by omega, hP⟩, mul_one]
            · intro r _ hr
              have hgt : r < i := not_le.mp (Finset.mem_Ici.not.mp hr)
              have hgt' : r.val < m := hgt
              rw [ite_eq_right (fun h => by omega), mul_zero]
    · rw [dite_eq_right (fun h => hm h.1)]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [ite_eq_right (fun h => by omega), mul_zero]
  · rw [dite_eq_right (fun h => hP h.2)]
    symm
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [ite_eq_right (fun h => hP h.2), mul_zero]

section WeightedRanking

variable [Fintype ι] [LinearOrder ι]

/-- Expected click-through rate allocated to bidder `j` in the score-weighted ranking auction
([LahaiePennockSaberiVohra2007], §28.2, p. 702 & Exercise 28.3, p. 715): bidders are ordered by
decreasing score `s l = w l * b l` (ties broken in favor of smaller indices via
`PriorityOrder.rank`), and slot `i` awards expected CTR `μ i * β j`. -/
noncomputable def weightedRankingAlloc (μ : Fin k → ℝ) (β w : ι → ℝ) (b : ι → ℝ) (j : ι) : ℝ :=
  if h : PriorityOrder.rank (fun l => w l * b l) j < k then
    μ ⟨PriorityOrder.rank (fun l => w l * b l) j, h⟩ * β j
  else 0

/-- Telescoping decomposition of `weightedRankingAlloc` into a linear combination of scaled
`MultiUnit.allocation (r + 1)` indicators. -/
theorem weightedRankingAlloc_eq_sum_multiUnit (μ : Fin k → ℝ) (β w : ι → ℝ) (b : ι → ℝ) (j : ι) :
    weightedRankingAlloc μ β w b j =
      ∑ r : Fin k, (slotStep μ r * β j) *
        MultiUnit.allocation (r.val + 1) (fun l => w l * b l) j := by
  have h := slotStep_sum_ind μ (β j) (PriorityOrder.rank (fun l => w l * b l) j) True
  unfold weightedRankingAlloc
  simpa only [and_true] using h.trans (Finset.sum_congr rfl fun r _ => by
    congr 1
    by_cases hlt : PriorityOrder.rank (fun l => w l * b l) j < r.val + 1
    · rw [ite_eq_left ⟨hlt, trivial⟩, (MultiUnit.allocation_eq_one_iff.mpr hlt).symm]
    · rw [ite_eq_right (fun h' => hlt h'.1), (MultiUnit.allocation_eq_zero_iff.mpr hlt).symm])

private noncomputable def scaledMultiUnitAlloc (m : ℕ) (w : ι → ℝ) (b : ι → ℝ) (j : ι) : ℝ :=
  MultiUnit.allocation m (fun l => w l * b l) j

omit [Fintype ι] [LinearOrder ι] in
private theorem mul_update_eq [DecidableEq ι] (w b : ι → ℝ) (i : ι) (z : ℝ) :
    (fun l => w l * Function.update b i z l) =
      Function.update (fun l => w l * b l) i (w i * z) := by
  funext l
  rcases eq_or_ne l i with rfl | hne
  · simp
  · simp [hne]

private theorem isBinary_scaledMultiUnitAlloc (m : ℕ) (w : ι → ℝ) :
    IsBinary (scaledMultiUnitAlloc m w) :=
  fun b _ j => MultiUnit.allocation_binary m (fun l => w l * b l) j

private theorem isMonotone_scaledMultiUnitAlloc (m : ℕ) {w : ι → ℝ} (hw : ∀ l, 0 < w l) :
    IsMonotone (scaledMultiUnitAlloc m w) := by
  intro i b hb z hz z' hz' hzz'
  change MultiUnit.allocation m (fun l => w l * Function.update b i z l) i ≤
    MultiUnit.allocation m (fun l => w l * Function.update b i z' l) i
  rw [mul_update_eq, mul_update_eq]
  exact MultiUnit.isMonotone_allocation m i (fun l => w l * b l)
    (fun l => mul_nonneg (hw l).le (hb l)) (mul_nonneg (hw i).le hz) (mul_nonneg (hw i).le hz')
    (mul_le_mul_of_nonneg_left hzz' (hw i).le)

private theorem criticalBid_scaledMultiUnitAlloc_of_wins {m : ℕ} {w : ι → ℝ} (hw : ∀ l, 0 < w l)
    {b : ι → ℝ} (hb : 0 ≤ b) {i : ι} (hwin : MultiUnit.Wins m (fun l => w l * b l) i) :
    criticalBid (scaledMultiUnitAlloc m w) b i =
      MultiUnit.bidAtRank m (fun l => w l * b l) / w i := by
  set s : ι → ℝ := fun l => w l * b l
  have hs : 0 ≤ s := fun l => mul_nonneg (hw l).le (hb l)
  have hcrit : criticalBid (MultiUnit.allocation m) s i = MultiUnit.bidAtRank m s :=
    MultiUnit.criticalBid_allocation_of_wins hs hwin
  have hbid_nn : 0 ≤ MultiUnit.bidAtRank m s := hcrit ▸ criticalBid_nonneg _ s i
  refine criticalBid_eq_of_threshold (div_nonneg hbid_nn (hw i).le) (fun z hz => ?_)
    (fun z hz h1 => ?_)
  · change MultiUnit.allocation m (fun l => w l * Function.update b i z l) i = 1
    rw [mul_update_eq]
    have hlt : criticalBid (MultiUnit.allocation m) s i < w i * z := by
      rw [hcrit]; exact ((div_lt_iff₀ (hw i)).mp hz).trans_eq (mul_comm _ _)
    have hzw : 0 ≤ w i * z := mul_nonneg (hw i).le ((div_nonneg hbid_nn (hw i).le).trans hz.le)
    have hwin_self : MultiUnit.allocation m (Function.update s i (s i)) i = 1 := by
      rw [Function.update_eq_self]
      exact MultiUnit.allocation_eq_one_iff.mpr hwin
    exact eq_one_of_criticalBid_lt (MultiUnit.isMonotone_allocation m)
      (MultiUnit.isBinary_allocation m) hs (hs i) hwin_self hzw hlt
  · change MultiUnit.allocation m (fun l => w l * Function.update b i z l) i = 1 at h1
    rw [mul_update_eq] at h1
    rw [div_le_iff₀ (hw i), ← hcrit]
    exact (criticalBid_le (mul_nonneg (hw i).le hz) h1).trans_eq (mul_comm _ _)

private theorem myersonPayment_scaledMultiUnitAlloc {m : ℕ} {w : ι → ℝ} (hw : ∀ l, 0 < w l)
    {b : ι → ℝ} (hb : 0 ≤ b) (i : ι) :
    myersonPayment (scaledMultiUnitAlloc m w) b i =
      (MultiUnit.bidAtRank m (fun l => w l * b l) / w i) * scaledMultiUnitAlloc m w b i := by
  rw [← criticalBid_mul_eq_myersonPayment (isMonotone_scaledMultiUnitAlloc m hw)
    (isBinary_scaledMultiUnitAlloc m w) hb i]
  by_cases hwin : MultiUnit.Wins m (fun l => w l * b l) i
  · rw [criticalBid_scaledMultiUnitAlloc_of_wins hw hb hwin]
  · simp only [scaledMultiUnitAlloc, MultiUnit.allocation_eq_zero_iff.mpr hwin, mul_zero]

omit [Fintype ι] [LinearOrder ι] in
/-- Linearity of `myersonPayment` at coordinate `i` when an allocation rule decomposes into a finite
linear combination of monotone allocation curves along `i`. -/
private theorem myersonPayment_eq_sum_of_monotone [DecidableEq ι] {α : Type*} (s : Finset α)
    (c : α → ℝ) (x : α → (ι → ℝ) → ι → ℝ) (y : (ι → ℝ) → ι → ℝ) {b : ι → ℝ} (hb : 0 ≤ b) (i : ι)
    (hxy : ∀ z, 0 ≤ z → y (Function.update b i z) i = ∑ a ∈ s, c a * x a (Function.update b i z) i)
    (hx : ∀ a ∈ s, IsMonotone (x a)) :
    myersonPayment y b i = ∑ a ∈ s, c a * myersonPayment (x a) b i := by
  have hint : ∀ a ∈ s, IntervalIntegrable (fun z => c a * x a (Function.update b i z) i)
      volume 0 (b i) := fun a ha => by
    have hmono : MonotoneOn (fun z => x a (Function.update b i z) i) (Set.uIcc 0 (b i)) :=
      (hx a ha i b hb).mono fun t ht => (Set.uIcc_of_le (hb i) ▸ ht).1
    exact hmono.intervalIntegrable.const_mul (c a)
  have hself : y b i = ∑ a ∈ s, c a * x a b i := by
    simpa only [Function.update_eq_self] using hxy (b i) (hb i)
  have hint_eq : ∫ z in (0 : ℝ)..b i, y (Function.update b i z) i =
      ∫ z in (0 : ℝ)..b i, ∑ a ∈ s, c a * x a (Function.update b i z) i :=
    intervalIntegral.integral_congr fun z hz => hxy z (Set.uIcc_of_le (hb i) ▸ hz).1
  simp only [myersonPayment, hself, hint_eq, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum hint, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The score-weighted ranking allocation rule is monotone on nonnegative bids whenever slot CTRs
are weakly decreasing and nonnegative, bidder effects are nonnegative, and weights are positive. -/
theorem isMonotone_weightedRankingAlloc {μ : Fin k → ℝ} {β w : ι → ℝ}
    (hμ : Antitone μ) (hμ_nonneg : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j) (hw : ∀ j, 0 < w j) :
    IsMonotone (weightedRankingAlloc μ β w) := by
  intro i b hb z hz z' hz' hzz'
  simp only [weightedRankingAlloc_eq_sum_multiUnit]
  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    (isMonotone_scaledMultiUnitAlloc (r.val + 1) hw i b hb hz hz' hzz')
    (mul_nonneg (slotStep_nonneg hμ hμ_nonneg r) (hβ i))

/-- Explicit step-sum DSIC payment rule for the weighted ranking auction
([LahaiePennockSaberiVohra2007], §28.3.1, Eq. (28.8), p. 705 & Exercise 28.3, p. 715): a bidder
ranked in slot `i < k` pays `∑ r ≥ i, (μ r - μ (r + 1)) * β j * (s_{(r + 1)} / w j)` where
`s_{(r + 1)} = MultiUnit.bidAtRank (r + 1) (fun l => w l * b l)` is the `(r + 2)`-nd highest score
(or `0` when `Fintype.card ι ≤ r + 1`), and an unassigned bidder pays `0`. -/
noncomputable def weightedRankingPayment (μ : Fin k → ℝ) (β w : ι → ℝ) (b : ι → ℝ) (j : ι) : ℝ :=
  if h : PriorityOrder.rank (fun l => w l * b l) j < k then
    ∑ r ∈ Finset.Ici (⟨PriorityOrder.rank (fun l => w l * b l) j, h⟩ : Fin k),
      slotStep μ r * β j * (MultiUnit.bidAtRank (r.val + 1) (fun l => w l * b l) / w j)
  else 0

/-- Specification of `weightedRankingPayment` for a bidder ranked in slot `i < k`. -/
theorem weightedRankingPayment_of_rank_lt (μ : Fin k → ℝ) (β w b : ι → ℝ) {j : ι}
    (h : PriorityOrder.rank (fun l => w l * b l) j < k) :
    weightedRankingPayment μ β w b j =
      ∑ r ∈ Finset.Ici (⟨PriorityOrder.rank (fun l => w l * b l) j, h⟩ : Fin k),
        slotStep μ r * β j * (MultiUnit.bidAtRank (r.val + 1) (fun l => w l * b l) / w j) := by
  simp only [weightedRankingPayment, h, ↓reduceDIte]

/-- Specification of `weightedRankingPayment` for an unassigned bidder (`k ≤ rank`). -/
theorem weightedRankingPayment_of_rank_ge (μ : Fin k → ℝ) (β w b : ι → ℝ) {j : ι}
    (h : k ≤ PriorityOrder.rank (fun l => w l * b l) j) :
    weightedRankingPayment μ β w b j = 0 := by
  simp only [weightedRankingPayment, Nat.not_lt.mpr h, ↓reduceDIte]

/-- The DSIC weighted ranking mechanism pairing `weightedRankingAlloc` with
`weightedRankingPayment`. -/
@[expose] noncomputable def weightedRankingMechanism (μ : Fin k → ℝ) (β w : ι → ℝ) :
    SingleParameter.Mechanism ι where
  allocation := weightedRankingAlloc μ β w
  payment := weightedRankingPayment μ β w

/-- **Eq. (28.8) & Exercise 28.3** ([LahaiePennockSaberiVohra2007], pp. 705 & 715): for any
positive weights `w`, the explicit step-sum payment `weightedRankingPayment μ β w` equals
Myerson's integral payment (28.8) `bⱼ xⱼ(b) - ∫₀^{bⱼ} xⱼ(t, b₋ⱼ) dt` on every nonnegative bid
profile. -/
theorem weightedRankingPayment_eq_myersonPayment (μ : Fin k → ℝ) (β : ι → ℝ) {w : ι → ℝ}
    (hw : ∀ j, 0 < w j) {b : ι → ℝ} (hb : 0 ≤ b) (j : ι) :
    weightedRankingPayment μ β w b j = myersonPayment (weightedRankingAlloc μ β w) b j := by
  rw [myersonPayment_eq_sum_of_monotone (Finset.univ : Finset (Fin k))
    (fun r => slotStep μ r * β j) (fun r => scaledMultiUnitAlloc (r.val + 1) w)
    (weightedRankingAlloc μ β w) hb j
    (fun z _ => weightedRankingAlloc_eq_sum_multiUnit μ β w (Function.update b j z) j)
    (fun r _ => isMonotone_scaledMultiUnitAlloc (r.val + 1) hw)]
  simp_rw [myersonPayment_scaledMultiUnitAlloc hw hb j]
  unfold weightedRankingPayment
  set m := PriorityOrder.rank (fun l => w l * b l) j
  split_ifs with hm
  · let i : Fin k := ⟨m, hm⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici i))]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hle : i ≤ r := Finset.mem_Ici.mp hr
      have hle' : m ≤ r.val := hle
      simp only [scaledMultiUnitAlloc,
        MultiUnit.allocation_eq_one_iff.mpr (show m < r.val + 1 by omega), mul_one]
    · intro r _ hr
      have hgt : r < i := not_le.mp (Finset.mem_Ici.not.mp hr)
      have hgt' : r.val < m := hgt
      simp only [scaledMultiUnitAlloc,
        MultiUnit.allocation_eq_zero_iff.mpr (show ¬(m < r.val + 1) by omega), mul_zero]
  · symm
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [scaledMultiUnitAlloc,
      MultiUnit.allocation_eq_zero_iff.mpr (show ¬(m < r.val + 1) by omega), mul_zero]

/-- **DSIC of weighted ranking auctions** ([LahaiePennockSaberiVohra2007], §28.3.1, p. 705 &
Exercise 28.3, p. 715): `weightedRankingMechanism μ β w` is dominant-strategy incentive compatible
whenever slot CTRs are weakly decreasing and nonnegative, bidder effects are nonnegative, and
weights are positive. -/
theorem weightedRankingMechanism_isDSIC {μ : Fin k → ℝ} {β w : ι → ℝ}
    (hμ : Antitone μ) (hμ_nonneg : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j) (hw : ∀ j, 0 < w j) :
    (weightedRankingMechanism μ β w).IsDSIC :=
  (myerson_isDSIC (isMonotone_weightedRankingAlloc hμ hμ_nonneg hβ hw)).congr fun _ hb =>
    ⟨rfl, funext fun j => (weightedRankingPayment_eq_myersonPayment μ β hw hb j).symm⟩

/-- `weightedRankingMechanism μ β w` is individually rational on nonnegative bids. -/
theorem weightedRankingMechanism_isIR {μ : Fin k → ℝ} {β w : ι → ℝ}
    (hμ_nonneg : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j) (hw : ∀ j, 0 < w j) :
    (weightedRankingMechanism μ β w).IsIR :=
  (myerson_isIR fun b _ j => by
    unfold weightedRankingAlloc
    split_ifs
    exacts [mul_nonneg (hμ_nonneg _) (hβ j), le_rfl]).congr fun _ hb =>
      ⟨rfl, funext fun j => (weightedRankingPayment_eq_myersonPayment μ β hw hb j).symm⟩

/-- `weightedRankingMechanism μ β w` is normalized (a zero bid pays zero). -/
theorem weightedRankingMechanism_isNormalized (μ : Fin k → ℝ) (β : ι → ℝ) {w : ι → ℝ}
    (hw : ∀ j, 0 < w j) : (weightedRankingMechanism μ β w).IsNormalized := by
  intro i b hb
  change weightedRankingPayment μ β w (Function.update b i 0) i = 0
  rw [weightedRankingPayment_eq_myersonPayment μ β hw (update_nonneg hb i le_rfl)]
  exact myerson_isNormalized _ i b hb

/-- **Uniqueness of the DSIC payment rule** (Eq. 28.8 & Exercise 28.3): any normalized DSIC
mechanism implementing `weightedRankingAlloc μ β w` charges `weightedRankingPayment μ β w` on
every nonnegative bid profile. -/
theorem isDSIC_weightedRanking_payment_unique {μ : Fin k → ℝ} {β w : ι → ℝ} (hw : ∀ j, 0 < w j)
    {M : SingleParameter.Mechanism ι} (hM : M.IsDSIC) (hN : M.IsNormalized)
    (halloc : M.allocation = weightedRankingAlloc μ β w) {b : ι → ℝ} (hb : 0 ≤ b) (j : ι) :
    M.payment b j = weightedRankingPayment μ β w b j := by
  rw [hM.payment_eq_myersonPayment hN j hb, halloc,
    weightedRankingPayment_eq_myersonPayment μ β hw hb j]

/-- **Google rank-by-revenue (`w = β`) matches VCG** (Exercises 28.2 & 28.3): when `w = β`
(`∀ j, 0 < β j`) and `σ : Fin k ↪ ι` is the rank-ordered assignment
(`PriorityOrder.rank (β * b) (σ i) = i`), the DSIC weighted-ranking payment for bidder `σ i` equals
`minEnvyFreePrice μ (fun l => β l * b l) σ i` (the Clarke-pivot VCG payment of
`vcg_sepSlot_payment_eq`). -/
theorem weightedRankingPayment_eq_minEnvyFreePrice_of_rank {μ : Fin k → ℝ} {β b : ι → ℝ}
    (hβ : ∀ j, 0 < β j) (hb : 0 ≤ b) {σ : Fin k ↪ ι}
    (hσ : ∀ r : Fin k, PriorityOrder.rank (fun l => β l * b l) (σ r) = r.val) (i : Fin k) :
    weightedRankingPayment μ β β b (σ i) = minEnvyFreePrice μ (fun l => β l * b l) σ i := by
  set s : ι → ℝ := fun l => β l * b l
  have hs : 0 ≤ s := fun l => mul_nonneg (hβ l).le (hb l)
  have hmem_range_iff : ∀ l : ι, l ∈ Set.range σ ↔ PriorityOrder.rank s l < k := fun l => by
    constructor
    · rintro ⟨r, rfl⟩; rw [hσ r]; exact r.isLt
    · intro hlt
      exact ⟨⟨PriorityOrder.rank s l, hlt⟩,
        PriorityOrder.rank_injective s (hσ ⟨PriorityOrder.rank s l, hlt⟩)⟩
  have hbid_k : MultiUnit.bidAtRank k s = maxUnassignedValue s σ := by
    rcases le_or_gt (Fintype.card ι) k with hnk | hkn
    · rw [MultiUnit.bidAtRank_of_card_le s hnk]
      have hnot : ¬(Finset.univ \ Finset.univ.map σ).Nonempty := by
        rintro ⟨l, hl⟩
        have hlnot : l ∉ Set.range σ := by simpa [Set.mem_range] using (Finset.mem_sdiff.mp hl).2
        exact hlnot ((hmem_range_iff l).mpr ((PriorityOrder.rank_lt_card s l).trans_le hnk))
      unfold maxUnassignedValue; simp only [hnot, ↓reduceDIte]
    · obtain ⟨jk, hjk⟩ := PriorityOrder.exists_rank_eq (s := s) hkn
      rw [MultiUnit.bidAtRank_eq_of_rank_nonneg hs hjk]
      have hjk_not : jk ∉ Set.range σ := fun h => by
        have := (hmem_range_iff jk).mp h; omega
      refine le_antisymm (le_maxUnassignedValue s σ hjk_not) ?_
      refine maxUnassignedValue_le (fun _ l hl => ?_) (fun h => by
        exfalso; apply h
        exact ⟨jk, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ jk, by simpa [Set.mem_range] using hjk_not⟩⟩)
      have hge : k ≤ PriorityOrder.rank s l := not_lt.mp fun hlt => hl ((hmem_range_iff l).mpr hlt)
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [PriorityOrder.rank_injective s (hjk.trans heq)]
      · exact PriorityOrder.le_of_beats (PriorityOrder.beats_iff_rank_lt.mpr (hjk ▸ hgt))
  unfold weightedRankingPayment
  rw [minEnvyFreePrice_eq_sum]
  have hi : PriorityOrder.rank s (σ i) < k := (hσ i).symm ▸ i.isLt
  rw [dite_eq_left hi]
  have hfin : (⟨PriorityOrder.rank s (σ i), hi⟩ : Fin k) = i := Fin.ext (hσ i)
  rw [hfin]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcancel : slotStep μ r * β (σ i) * (MultiUnit.bidAtRank (r.val + 1) s / β (σ i)) =
      slotStep μ r * MultiUnit.bidAtRank (r.val + 1) s := by
    field_simp [(hβ (σ i)).ne']
  rw [hcancel]
  refine congrArg (slotStep μ r * ·) ?_
  unfold nextSlotValue
  split_ifs with hlt
  · exact MultiUnit.bidAtRank_eq_of_rank_nonneg hs (hσ ⟨r.val + 1, hlt⟩)
  · have hrk : r.val + 1 = k := by omega
    rw [hrk]; exact hbid_k

end WeightedRanking

/-! ### Quality-weighted GSP (`wⱼ = βⱼ`) and Exercise 28.4 -/

section QualityWeightedGSP

variable [Fintype ι] [DecidableEq ι]

/-- Per-click price charged to slot `i : Fin k` under Google quality-weighted GSP (`wⱼ = βⱼ`):
the lowest bid necessary to retain slot `i`, namely `(β (σ (i + 1)) * b (σ (i + 1))) / β (σ i)`
(or `maxUnassignedValue (fun j => β j * b j) σ / β (σ (k - 1))` at the last slot)
([LahaiePennockSaberiVohra2007], §28.2, p. 702 & Exercise 28.4, p. 715). -/
@[expose] noncomputable def weightedGspPerClickPrice (β b : ι → ℝ) (σ : Fin k ↪ ι) (i : Fin k) :
    ℝ :=
  gspPerClickPrice (fun j => β j * b j) σ i / β (σ i)

/-- Expected total payment per impression of slot `i : Fin k` under quality-weighted GSP:
`μ i * β (σ i) * weightedGspPerClickPrice β b σ i`. -/
@[expose] noncomputable def weightedGspSlotPrice (μ : Fin k → ℝ) (β b : ι → ℝ) (σ : Fin k ↪ ι)
    (i : Fin k) : ℝ :=
  μ i * β (σ i) * weightedGspPerClickPrice β b σ i

/-- When `β (σ i) ≠ 0`, the expected total payment of slot `i` in quality-weighted GSP equals the
unit-weight GSP slot price on score profile `fun j => β j * b j`. -/
theorem weightedGspSlotPrice_eq (μ : Fin k → ℝ) {β : ι → ℝ} (b : ι → ℝ) (σ : Fin k ↪ ι)
    (i : Fin k) (hβ : β (σ i) ≠ 0) :
    weightedGspSlotPrice μ β b σ i = gspSlotPrice μ (fun j => β j * b j) σ i := by
  simp only [weightedGspSlotPrice, weightedGspPerClickPrice, gspSlotPrice]
  field_simp [hβ]

/-- Expected quasilinear utility per impression of bidder `j` in the quality-weighted GSP auction
with separable CTRs `αᵢⱼ = μᵢ βⱼ` and weights `wⱼ = βⱼ`. -/
@[expose] noncomputable def weightedGspUtility (μ : Fin k → ℝ) (β v b : ι → ℝ) (σ : Fin k ↪ ι)
    (j : ι) : ℝ :=
  ∑ i : Fin k, if σ i = j then μ i * β j * (v j - weightedGspPerClickPrice β b σ i) else 0

/-- Under nonzero bidder effects `β`, quality-weighted GSP utility equals unit-weight GSP utility
with effective values `fun l => β l * v l` and score bids `fun l => β l * b l`. -/
theorem weightedGspUtility_eq (μ : Fin k → ℝ) {β : ι → ℝ} (hβ : ∀ l, β l ≠ 0) (v b : ι → ℝ)
    (σ : Fin k ↪ ι) (j : ι) :
    weightedGspUtility μ β v b σ j =
      gspUtility μ (fun l => β l * v l) (fun l => β l * b l) σ j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · subst h
    simp only [weightedGspPerClickPrice]
    field_simp [hβ (σ i)]
  · rfl

/-- Tie-robust full-information Nash equilibrium of the quality-weighted GSP auction (`wⱼ = βⱼ`)
under separable CTRs `αᵢⱼ = μᵢ βⱼ` ([LahaiePennockSaberiVohra2007], Exercise 28.4, p. 715). -/
structure IsWeightedGSPEquilibrium (μ : Fin k → ℝ) (β v b : ι → ℝ) (σ : Fin k ↪ ι) : Prop where
  /-- Every bid is nonnegative. -/
  nonneg : ∀ j, 0 ≤ b j
  /-- `σ` is a valid quality-weighted GSP outcome (non-increasing scores `β j * b j`). -/
  outcome : IsAssortative (fun j => β j * b j) σ
  /-- No unilateral deviation to a nonnegative bid `z` improves utility under any consistent
  tie-breaking outcome `σ'`. -/
  noDeviation : ∀ (j : ι) (z : ℝ), 0 ≤ z → ∀ (σ' : Fin k ↪ ι),
    IsAssortative (fun l => β l * Function.update b j z l) σ' →
    weightedGspUtility μ β v (Function.update b j z) σ' j ≤ weightedGspUtility μ β v b σ j

/-- Under strictly positive bidder effects `β`, `(b, σ)` is a quality-weighted GSP equilibrium iff
`(fun j => β j * b j, σ)` is a unit-weight GSP equilibrium for effective values
`fun j => β j * v j`. -/
theorem isWeightedGSPEquilibrium_iff_isGSPEquilibrium {μ : Fin k → ℝ} {β v b : ι → ℝ}
    {σ : Fin k ↪ ι} (hβ : ∀ j, 0 < β j) :
    IsWeightedGSPEquilibrium μ β v b σ ↔
      IsGSPEquilibrium μ (fun j => β j * v j) (fun j => β j * b j) σ := by
  have hβne : ∀ j, β j ≠ 0 := fun j => (hβ j).ne'
  constructor
  · intro h
    refine ⟨fun j => mul_nonneg (hβ j).le (h.nonneg j), h.outcome, fun j z' hz' σ' hσ' => ?_⟩
    have hupd : (fun l => β l * Function.update b j (z' / β j) l) =
        Function.update (fun l => β l * b l) j z' := by
      funext l
      rcases eq_or_ne l j with rfl | hne
      · simp [mul_div_cancel₀ _ (hβne l)]
      · simp [hne]
    have hdev := h.noDeviation j (z' / β j) (div_nonneg hz' (hβ j).le) σ' (hupd.symm ▸ hσ')
    rwa [weightedGspUtility_eq μ hβne, weightedGspUtility_eq μ hβne, hupd] at hdev
  · intro h
    refine ⟨fun j => nonneg_of_mul_nonneg_right (h.nonneg j) (hβ j), h.outcome,
      fun j z hz σ' hσ' => ?_⟩
    have hupd : (fun l => β l * Function.update b j z l) =
        Function.update (fun l => β l * b l) j (β j * z) := by
      funext l
      rcases eq_or_ne l j with rfl | hne
      · simp
      · simp [hne]
    rw [weightedGspUtility_eq μ hβne, weightedGspUtility_eq μ hβne, hupd]
    exact h.noDeviation j (β j * z) (mul_nonneg (hβ j).le hz) σ' (hupd ▸ hσ')

/-- **Exercise 28.4(a) — Nash equilibrium inequalities for quality-weighted GSP**
([LahaiePennockSaberiVohra2007], p. 715): under separable CTRs `αᵢⱼ = μᵢ βⱼ` with `μ i ≥ 0` and
`β j > 0` and weights `wⱼ = βⱼ`, `(b, σ)` is a tie-robust full-information Nash equilibrium if and
only if `b ≥ 0`, scores `s j = β j * b j` are assortative along `σ`, and the four deviation
inequalities hold (moving up to `r < i` pays `s (σ r)`, moving down to `r > i` pays
`gspPerClickPrice s σ r`, dropping out when unassigned bidders exist gives `≤` current utility,
and no unassigned bidder envies entering slot `r` at score price `s (σ r)`). -/
theorem isWeightedGSPEquilibrium_iff {μ : Fin k → ℝ} (hμ_nonneg : ∀ i, 0 ≤ μ i)
    {β v b : ι → ℝ} (hβ : ∀ j, 0 < β j) {σ : Fin k ↪ ι} :
    IsWeightedGSPEquilibrium μ β v b σ ↔
      (∀ j, 0 ≤ b j) ∧
      IsAssortative (fun j => β j * b j) σ ∧
      (∀ (i r : Fin k), r < i →
        μ r * (β (σ i) * v (σ i) - β (σ r) * b (σ r)) ≤
          μ i * (β (σ i) * v (σ i) - gspPerClickPrice (fun j => β j * b j) σ i)) ∧
      (∀ (i r : Fin k), i < r →
        μ r * (β (σ i) * v (σ i) - gspPerClickPrice (fun j => β j * b j) σ r) ≤
          μ i * (β (σ i) * v (σ i) - gspPerClickPrice (fun j => β j * b j) σ i)) ∧
      (∀ (i : Fin k), (∃ j, j ∉ Set.range σ) →
        0 ≤ μ i * (β (σ i) * v (σ i) - gspPerClickPrice (fun j => β j * b j) σ i)) ∧
      (∀ (j : ι), j ∉ Set.range σ → ∀ (r : Fin k),
        μ r * (β j * v j - β (σ r) * b (σ r)) ≤ 0) := by
  rw [isWeightedGSPEquilibrium_iff_isGSPEquilibrium hβ, isGSPEquilibrium_iff hμ_nonneg]
  refine and_congr ?_ Iff.rfl
  exact forall_congr' fun j => ⟨fun h => nonneg_of_mul_nonneg_right h (hβ j),
    fun h => mul_nonneg (hβ j).le h⟩

/-- **Exercise 28.4(a) (strengthening to locally envy-free)** ([LahaiePennockSaberiVohra2007],
p. 715): under separable CTRs `αᵢⱼ = μᵢ βⱼ` with strictly decreasing positive `μ` and `β j > 0`, any
nonnegative bid profile whose scores `β j * b j` are assortative along `σ` and whose actual slot
prices `weightedGspSlotPrice μ β b σ` are locally envy-free for `(μ, fun j => β j * v j)` is a
tie-robust full-information quality-weighted GSP Nash equilibrium. -/
theorem isWeightedGSPEquilibrium_of_isLocallyEnvyFree {μ : Fin k → ℝ} (hμ : StrictAnti μ)
    (hμ_pos : ∀ i, 0 < μ i) {β v b : ι → ℝ} (hβ : ∀ j, 0 < β j) (hb : ∀ j, 0 ≤ b j)
    {σ : Fin k ↪ ι} (hσ : IsAssortative (fun j => β j * b j) σ)
    (hlef : IsLocallyEnvyFree μ (fun j => β j * v j) σ (weightedGspSlotPrice μ β b σ)) :
    IsWeightedGSPEquilibrium μ β v b σ := by
  rw [isWeightedGSPEquilibrium_iff_isGSPEquilibrium hβ]
  have hp : weightedGspSlotPrice μ β b σ = gspSlotPrice μ (fun j => β j * b j) σ :=
    funext fun i => weightedGspSlotPrice_eq μ b σ i (hβ (σ i)).ne'
  exact isGSPEquilibrium_of_isLocallyEnvyFree hμ hμ_pos (fun j => mul_nonneg (hβ j).le (hb j)) hσ
    (hp ▸ hlef)

omit [Fintype ι] [DecidableEq ι] in
/-- **Exercise 28.4(b)** ([LahaiePennockSaberiVohra2007], p. 715): in any locally envy-free
equilibrium under separable CTRs `αᵢⱼ = μᵢ βⱼ` with strictly decreasing positive `μ`, bidders are
ranked in decreasing order of `β j * v j` and the assignment maximizes separable social welfare. -/
theorem isSepOptimal_of_isLocallyEnvyFree [Finite ι] {μ : Fin k → ℝ} (hμ : StrictAnti μ)
    (hμ_pos : ∀ i, 0 < μ i) {β v : ι → ℝ} {σ : Fin k ↪ ι} {p : Fin k → ℝ}
    (hlef : IsLocallyEnvyFree μ (fun j => β j * v j) σ p) :
    IsAssortative (fun j => β j * v j) σ ∧ IsSepOptimal μ β v σ :=
  ⟨hlef.isAssortative hμ hμ_pos,
    (isSepOptimal_iff_isAssortative hμ hμ_pos).mpr (hlef.isAssortative hμ hμ_pos)⟩

/-- Any two assortative assignments for the same value vector produce the exact same
`minEnvyFreePrice` vector (even when values tie). -/
theorem minEnvyFreePrice_eq_of_isAssortative (μ : Fin k → ℝ) {v : ι → ℝ} {σ τ : Fin k ↪ ι}
    (hσ : IsAssortative v σ) (hτ : IsAssortative v τ) :
    minEnvyFreePrice μ v σ = minEnvyFreePrice μ v τ := by
  have hval_le : ∀ {σ₁ σ₂ : Fin k ↪ ι}, IsAssortative v σ₁ → IsAssortative v σ₂ →
      ∀ i : Fin k, v (σ₁ i) ≤ v (σ₂ i) := by
    intro σ₁ σ₂ h₁ h₂ i
    let S : Finset ι := (Finset.Iic i).map σ₁
    let T : Finset ι := (Finset.Iio i).map σ₂
    have hlt : T.card < S.card := by
      rw [Finset.card_map, Finset.card_map, Fin.card_Iio, Fin.card_Iic]; omega
    obtain ⟨x, hxS, hxT⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hxS
    refine (h₁.antitone (Finset.mem_Iic.mp hr)).trans ?_
    by_cases hxr : σ₁ r ∈ Set.range σ₂
    · obtain ⟨s, hs⟩ := hxr
      have his : i ≤ s := not_lt.mp fun hlt =>
        hxT (Finset.mem_map.mpr ⟨s, Finset.mem_Iio.mpr hlt, hs⟩)
      change v (σ₁ r) ≤ v (σ₂ i)
      rw [← hs]; exact h₂.antitone his
    · exact h₂.unassigned_le i (σ₁ r) hxr
  have hval_eq : ∀ i : Fin k, v (σ i) = v (τ i) := fun i =>
    le_antisymm (hval_le hσ hτ i) (hval_le hτ hσ i)
  have hmax_le : ∀ {σ₁ σ₂ : Fin k ↪ ι}, IsAssortative v σ₁ → IsAssortative v σ₂ →
      maxUnassignedValue v σ₁ ≤ maxUnassignedValue v σ₂ := by
    intro σ₁ σ₂ h₁ h₂
    have hcard_eq : (Finset.univ \ Finset.univ.map σ₁).card =
        (Finset.univ \ Finset.univ.map σ₂).card := by
      simp [Finset.card_sdiff]
    by_cases hne₁ : (Finset.univ \ Finset.univ.map σ₁).Nonempty
    · refine maxUnassignedValue_le (fun _ j hj => ?_) (fun h => (h hne₁).elim)
      by_cases hj₂ : j ∈ Set.range σ₂
      · have hnot_sub : ¬(Finset.univ.map σ₁ ⊆ Finset.univ.map σ₂) := fun hsub => by
          have heq := Finset.eq_of_subset_of_card_le hsub (by simp)
          have hmem : j ∈ Finset.univ.map σ₂ := by simpa [Set.mem_range] using hj₂
          rw [← heq] at hmem
          exact hj (by simpa [Set.mem_range] using hmem)
        obtain ⟨x, hx₁, hx₂⟩ := Finset.not_subset.mp hnot_sub
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx₁
        have hi₂ : σ₁ i ∉ Set.range σ₂ := by simpa [Set.mem_range] using hx₂
        exact (h₁.unassigned_le i j hj).trans (le_maxUnassignedValue v σ₂ hi₂)
      · exact le_maxUnassignedValue v σ₂ hj₂
    · have hne₂ : ¬(Finset.univ \ Finset.univ.map σ₂).Nonempty := by
        rw [← Finset.card_pos, ← hcard_eq, Finset.card_pos]; exact hne₁
      simp only [maxUnassignedValue, hne₁, hne₂, ↓reduceDIte, le_refl]
  have hmax_eq : maxUnassignedValue v σ = maxUnassignedValue v τ :=
    le_antisymm (hmax_le hσ hτ) (hmax_le hτ hσ)
  funext i
  rw [minEnvyFreePrice_eq_sum, minEnvyFreePrice_eq_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold nextSlotValue
  split_ifs with hlt
  · rw [hval_eq ⟨r.val + 1, hlt⟩]
  · rw [hmax_eq]

/-- Minimum-revenue locally envy-free bid profile for quality-weighted GSP (`wⱼ = βⱼ`,
[LahaiePennockSaberiVohra2007], Exercise 28.4(c), p. 715): bidder `j` bids
`minEnvyFreeBid μ (fun l => β l * v l) σ j / β j`. -/
@[expose] noncomputable def weightedMinEnvyFreeBid (μ : Fin k → ℝ) (β v : ι → ℝ)
    (σ : Fin k ↪ ι) (j : ι) : ℝ :=
  minEnvyFreeBid μ (fun l => β l * v l) σ j / β j

/-- Under `weightedMinEnvyFreeBid`, the quality-weighted GSP slot payments equal the minimal
locally envy-free (VCG) slot prices `minEnvyFreePrice μ (fun l => β l * v l) σ`. -/
theorem weightedGspSlotPrice_weightedMinEnvyFreeBid {μ : Fin k → ℝ} (hμ_pos : ∀ i, 0 < μ i)
    {β v : ι → ℝ} (hβ : ∀ j, 0 < β j) (σ : Fin k ↪ ι) :
    weightedGspSlotPrice μ β (weightedMinEnvyFreeBid μ β v σ) σ =
      minEnvyFreePrice μ (fun l => β l * v l) σ := by
  have hsc : (fun j => β j * weightedMinEnvyFreeBid μ β v σ j) =
      minEnvyFreeBid μ (fun l => β l * v l) σ :=
    funext fun j => mul_div_cancel₀ _ (hβ j).ne'
  funext i
  rw [weightedGspSlotPrice_eq μ _ σ i (hβ (σ i)).ne', hsc]
  exact congrFun (gspSlotPrice_minEnvyFreeBid hμ_pos) i

/-- **Exercise 28.4(c) — Equilibrium & revenue minimality** ([LahaiePennockSaberiVohra2007],
p. 715): under strictly decreasing positive `μ`, positive bidder effects `β`, and nonnegative
values `v`, for any assortative assignment `σ` of `fun l => β l * v l`:
1. `(weightedMinEnvyFreeBid μ β v σ, σ)` is a tie-robust quality-weighted GSP equilibrium;
2. its slot prices are locally envy-free and equal the VCG payments
   `minEnvyFreePrice μ (fun l => β l * v l) σ`;
3. it achieves the **smallest possible auctioneer revenue** among *all* nonnegative locally
   envy-free quality-weighted GSP equilibria `(b', σ')`. -/
theorem weightedGspRevenue_minEnvyFreeBid_le {μ : Fin k → ℝ} (hμ : StrictAnti μ)
    (hμ_pos : ∀ i, 0 < μ i) {β v : ι → ℝ} (hβ : ∀ j, 0 < β j) (hv : ∀ j, 0 ≤ v j)
    {σ : Fin k ↪ ι} (hσ : IsAssortative (fun l => β l * v l) σ) :
    IsWeightedGSPEquilibrium μ β v (weightedMinEnvyFreeBid μ β v σ) σ ∧
    IsLocallyEnvyFree μ (fun l => β l * v l) σ
      (weightedGspSlotPrice μ β (weightedMinEnvyFreeBid μ β v σ) σ) ∧
    ∀ (b' : ι → ℝ) (σ' : Fin k ↪ ι), (∀ j, 0 ≤ b' j) →
      IsLocallyEnvyFree μ (fun l => β l * v l) σ' (weightedGspSlotPrice μ β b' σ') →
      ∑ i : Fin k, weightedGspSlotPrice μ β (weightedMinEnvyFreeBid μ β v σ) σ i ≤
        ∑ i : Fin k, weightedGspSlotPrice μ β b' σ' i := by
  have hsc : (fun j => β j * weightedMinEnvyFreeBid μ β v σ j) =
      minEnvyFreeBid μ (fun l => β l * v l) σ :=
    funext fun j => mul_div_cancel₀ _ (hβ j).ne'
  have hprice := weightedGspSlotPrice_weightedMinEnvyFreeBid hμ_pos hβ (v := v) σ
  refine ⟨?_, ?_, fun b' σ' hb' hlef' => ?_⟩
  · rw [isWeightedGSPEquilibrium_iff_isGSPEquilibrium hβ, hsc]
    exact isGSPEquilibrium_minEnvyFreeBid hσ hμ hμ_pos (fun j => mul_nonneg (hβ j).le (hv j))
  · rw [hprice]
    exact isLocallyEnvyFree_minEnvyFreePrice hσ hμ.antitone (fun i => (hμ_pos i).le)
      (fun j => mul_nonneg (hβ j).le (hv j))
  · rw [hprice]
    have hσ' : IsAssortative (fun l => β l * v l) σ' := hlef'.isAssortative hμ hμ_pos
    rw [minEnvyFreePrice_eq_of_isAssortative μ hσ hσ']
    refine Finset.sum_le_sum fun i _ => minEnvyFreePrice_le hlef' (fun r => ?_) i
    rw [weightedGspSlotPrice_eq μ b' σ' r (hβ (σ' r)).ne', gspSlotPrice]
    refine mul_nonneg (hμ_pos r).le ?_
    unfold gspPerClickPrice nextSlotValue
    split_ifs
    exacts [mul_nonneg (hβ _).le (hb' _),
      maxUnassignedValue_nonneg (fun l => mul_nonneg (hβ l).le (hb' l)) σ']

end QualityWeightedGSP

/-! ### Myerson's revenue-maximizing slot auction (§28.3.1, p. 703) -/

section MyersonSlotAuction

/-- The feasible set of expected-CTR allocation vectors `x : ι → ℝ` for `k` slots with position
effects `μ : Fin k → ℝ` and bidder effects `β : ι → ℝ` ([LahaiePennockSaberiVohra2007], §28.3.1,
p. 703): a partial injective assignment `assign : ι → Option (Fin k)` awards bidder `j` expected
CTR `μ i * β j` if `assign j = some i` and `0` if `assign j = none` (allowing slots to remain
unallocated when virtual valuations are negative). -/
@[expose] def slotFeasible (μ : Fin k → ℝ) (β : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∃ assign : ι → Option (Fin k),
    (∀ j₁ j₂ i, assign j₁ = some i → assign j₂ = some i → j₁ = j₂) ∧
    ∀ j, x j = match assign j with | some i => μ i * β j | none => 0}

variable [Fintype ι] [LinearOrder ι]

/-- Active virtual score for bidder `l`: `β l * φ l (b l)` when `b l > 0` and `φ l (b l) ≥ 0`,
and `-1` otherwise (so every active bidder strictly beats every inactive bidder under
`PriorityOrder.Beats`). -/
private noncomputable def activeScore (β : ι → ℝ) (φ : ι → ℝ → ℝ) (b : ι → ℝ) (l : ι) : ℝ :=
  if 0 < b l ∧ 0 ≤ φ l (b l) then β l * φ l (b l) else -1

/-- **Myerson virtual-welfare-maximizing slot allocation rule** ([LahaiePennockSaberiVohra2007],
§28.3.1, p. 703): ranks active bidders (`0 < b j ∧ 0 ≤ φ j (b j)`) in decreasing order of
weighted virtual valuation `β j * φ j (b j)` (ties broken by smaller index), assigning the top
`≤ k` active bidders to slots `0, …, k - 1` and leaving inactive or lower-ranked bidders
unassigned. Requiring `0 < b j` avoids the `f(0) = 0 ⇒ φ(0) = 0` division-by-zero artifact,
matching `SingleParameter.Vickrey.reserveAllocation`. -/
noncomputable def myersonSlotAlloc (μ : Fin k → ℝ) (β : ι → ℝ) (φ : ι → ℝ → ℝ)
    (b : ι → ℝ) (j : ι) : ℝ :=
  if h : PriorityOrder.rank (activeScore β φ b) j < k ∧ 0 < b j ∧ 0 ≤ φ j (b j) then
    μ ⟨PriorityOrder.rank (activeScore β φ b) j, h.1⟩ * β j
  else 0

/-- `myersonSlotAlloc` always returns a feasible slot CTR vector in `slotFeasible μ β`. -/
theorem myersonSlotAlloc_mem_slotFeasible (μ : Fin k → ℝ) (β : ι → ℝ) (φ : ι → ℝ → ℝ)
    (b : ι → ℝ) : myersonSlotAlloc μ β φ b ∈ slotFeasible μ β := by
  refine ⟨fun j =>
    if h : PriorityOrder.rank (activeScore β φ b) j < k ∧ 0 < b j ∧ 0 ≤ φ j (b j) then
      some ⟨PriorityOrder.rank (activeScore β φ b) j, h.1⟩
    else none, ?_, fun j => ?_⟩
  · intro j₁ j₂ i h1 h2
    dsimp only at h1 h2
    split_ifs at h1 with hj1
    split_ifs at h2 with hj2
    have hval : PriorityOrder.rank (activeScore β φ b) j₁ =
        PriorityOrder.rank (activeScore β φ b) j₂ :=
      congrArg Fin.val ((Option.some.inj h1).trans (Option.some.inj h2).symm)
    exact PriorityOrder.rank_injective _ hval
  · unfold myersonSlotAlloc
    dsimp only
    split_ifs <;> rfl

private noncomputable def myersonStepInd (r : Fin k) (β : ι → ℝ) (φ : ι → ℝ → ℝ)
    (b : ι → ℝ) (j : ι) : ℝ :=
  if PriorityOrder.rank (activeScore β φ b) j < r.val + 1 ∧ 0 < b j ∧ 0 ≤ φ j (b j) then 1 else 0

private theorem myersonSlotAlloc_eq_sum_stepInd (μ : Fin k → ℝ) (β : ι → ℝ) (φ : ι → ℝ → ℝ)
    (b : ι → ℝ) (j : ι) :
    myersonSlotAlloc μ β φ b j =
      ∑ r : Fin k, (slotStep μ r * β j) * myersonStepInd r β φ b j :=
  slotStep_sum_ind μ (β j) (PriorityOrder.rank (activeScore β φ b) j) (0 < b j ∧ 0 ≤ φ j (b j))

private theorem isMonotone_myersonStepInd (r : Fin k) {β : ι → ℝ} (hβ : ∀ j, 0 ≤ β j)
    {φ : ι → ℝ → ℝ} (hφ : ∀ j, MonotoneOn (φ j) (Ioi 0)) :
    IsMonotone (myersonStepInd r β φ) := by
  intro j b _ z _ z' _ hzz'
  change myersonStepInd r β φ (Function.update b j z) j ≤
    myersonStepInd r β φ (Function.update b j z') j
  unfold myersonStepInd
  by_cases h1 : PriorityOrder.rank (activeScore β φ (Function.update b j z)) j < r.val + 1 ∧
      0 < Function.update b j z j ∧ 0 ≤ φ j (Function.update b j z j)
  · rw [ite_eq_left h1]
    obtain ⟨h1rank, h1pos, h1φ⟩ := h1
    rw [Function.update_self] at h1pos h1φ
    have hz'pos : 0 < z' := h1pos.trans_le hzz'
    have hφz' : 0 ≤ φ j z' := h1φ.trans (hφ j h1pos hz'pos hzz')
    have hrank_le : PriorityOrder.rank (activeScore β φ (Function.update b j z')) j ≤
        PriorityOrder.rank (activeScore β φ (Function.update b j z)) j := by
      classical
      simp only [PriorityOrder.rank, PriorityOrder.rankIn]
      refine Finset.card_le_card fun l hl => ?_
      have hbeat : PriorityOrder.Beats (activeScore β φ (Function.update b j z')) l j :=
        (Finset.mem_filter.mp hl).2
      have hlj : l ≠ j := fun h => PriorityOrder.beats_irrefl _ j (h ▸ hbeat)
      have hsc_l : activeScore β φ (Function.update b j z') l =
          activeScore β φ (Function.update b j z) l := by
        simp only [activeScore, Function.update_of_ne hlj]
      have hsc_j : activeScore β φ (Function.update b j z) j ≤
          activeScore β φ (Function.update b j z') j := by
        simp only [activeScore, Function.update_self, h1pos, h1φ, hz'pos, hφz', and_self,
          ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (hφ j h1pos hz'pos hzz') (hβ j)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
      rcases hbeat with hlt | ⟨heq, hord⟩
      · exact Or.inl (hsc_j.trans_lt (hsc_l ▸ hlt))
      · rcases eq_or_lt_of_le hsc_j with hjeq | hjlt
        · exact Or.inr ⟨hjeq.trans (heq.trans hsc_l), hord⟩
        · exact Or.inl (hjlt.trans_eq (heq.trans hsc_l))
    rw [ite_eq_left ⟨hrank_le.trans_lt h1rank, by simpa only [Function.update_self] using hz'pos,
      by simpa only [Function.update_self] using hφz'⟩]
  · rw [ite_eq_right h1]
    split_ifs <;> norm_num

/-- `myersonSlotAlloc` is monotone on nonnegative bid profiles whenever slot CTRs are weakly
decreasing and nonnegative, bidder effects are nonnegative, and each virtual valuation is
nondecreasing on `(0, ∞)`. -/
theorem isMonotone_myersonSlotAlloc {μ : Fin k → ℝ} {β : ι → ℝ} {φ : ι → ℝ → ℝ}
    (hμ : Antitone μ) (hμ_nonneg : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j)
    (hφ : ∀ j, MonotoneOn (φ j) (Ioi 0)) :
    IsMonotone (myersonSlotAlloc μ β φ) := by
  intro j b hb z hz z' hz' hzz'
  simp only [myersonSlotAlloc_eq_sum_stepInd]
  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    (isMonotone_myersonStepInd r hβ hφ j b hb hz hz' hzz')
    (mul_nonneg (slotStep_nonneg hμ hμ_nonneg r) (hβ j))

/-- `myersonSlotAlloc` maximizes virtual welfare `∑ j, φ j (b j) * x j` over `slotFeasible μ β`
on every nonnegative bid profile whenever `φ j 0 ≤ 0` (which holds for every `virtualValue` by
`virtualValue_le`). -/
theorem isVirtualWelfareMaximizing_myersonSlotAlloc {μ : Fin k → ℝ} {β : ι → ℝ} {φ : ι → ℝ → ℝ}
    (hμ : Antitone μ) (hμ_nonneg : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j) (hφ0 : ∀ j, φ j 0 ≤ 0) :
    IsVirtualWelfareMaximizing φ (slotFeasible μ β) (myersonSlotAlloc μ β φ) := by
  classical
  intro b hb
  refine ⟨myersonSlotAlloc_mem_slotFeasible μ β φ b, fun y hy => ?_⟩
  obtain ⟨assign, hinj, hy_eq⟩ := hy
  let posScore : ι → ℝ := fun j => if 0 < b j ∧ 0 ≤ φ j (b j) then β j * φ j (b j) else 0
  have hpos_nn : ∀ j, 0 ≤ posScore j := fun j => by
    dsimp only [posScore]; split_ifs with h
    exacts [mul_nonneg (hβ j) h.2, le_rfl]
  have hφ_le_pos : ∀ j, β j * φ j (b j) ≤ posScore j := fun j => by
    dsimp only [posScore]
    split_ifs with h
    · exact le_rfl
    · rcases (hb j).eq_or_lt with h0 | hpos
      · exact mul_nonpos_of_nonneg_of_nonpos (hβ j) (h0 ▸ hφ0 j)
      · have hneg : φ j (b j) < 0 := lt_of_not_ge fun hge => h ⟨hpos, hge⟩
        exact mul_nonpos_of_nonneg_of_nonpos (hβ j) hneg.le
  -- Decompose `y j = ∑ r : Fin k, slotStep μ r * β j * z r j`.
  let z : Fin k → ι → ℝ := fun r j => if ∃ i ≤ r, assign j = some i then 1 else 0
  have hy_decomp : ∀ j, y j = ∑ r : Fin k, (slotStep μ r * β j) * z r j := fun j => by
    rw [hy_eq j]
    cases ha : assign j with
    | none => simp [z, ha]
    | some i =>
      simpa only [z, ha, Option.some.injEq, exists_eq_right', and_true, i.isLt, ↓reduceDIte,
        Nat.lt_succ_iff, Fin.le_def] using
        (slotStep_sum_ind μ (β j) i.val True)
  have hz_sum_le : ∀ r : Fin k, ∑ j : ι, z r j ≤ (r.val + 1 : ℝ) := fun r => by
    simp only [z, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun j => ∃ i ≤ r, assign j = some i).card ≤
        (Finset.Iic r).card := by
      refine Finset.card_le_card_of_injOn (fun j => (assign j).getD r) (fun j hj => ?_)
        (fun j₁ hj₁ j₂ hj₂ heq => ?_)
      · obtain ⟨i, hir, hi⟩ := (Finset.mem_filter.mp hj).2
        simp only [hi, Option.getD_some, Finset.mem_coe, Finset.mem_Iic]
        exact hir
      · obtain ⟨i₁, -, h1⟩ := (Finset.mem_filter.mp hj₁).2
        obtain ⟨i₂, -, h2⟩ := (Finset.mem_filter.mp hj₂).2
        simp only [h1, h2, Option.getD_some] at heq
        exact hinj j₁ j₂ i₂ (heq ▸ h1) h2
    rw [Fin.card_Iic] at hcard
    exact_mod_cast hcard
  -- Each slot prefix is a feasible multi-unit allocation. Only strictly positive scores
  -- contribute to welfare; ranking those bidders is unaffected by ties at zero.
  have hstep (r : Fin k) :
      ∑ j : ι, posScore j * z r j ≤ ∑ j : ι, posScore j * myersonStepInd r β φ b j := by
    have hz : z r ∈ MultiUnit.multiUnitFeasible (r.val + 1) := by
      refine MultiUnit.mem_multiUnitFeasible.mpr ⟨fun j => ?_, by exact_mod_cast hz_sum_le r⟩
      dsimp only [z]
      split_ifs <;> simp
    have htop := (MultiUnit.isWelfareMaximizing_allocation (r.val + 1) posScore hpos_nn).2 _ hz
    refine htop.trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases (hpos_nn j).eq_or_lt with hj | hj
    · rw [← hj, zero_mul, zero_mul]
    have hact : 0 < b j ∧ 0 ≤ φ j (b j) := by
      by_contra h
      simp [posScore, h] at hj
    have hscore : 0 < β j * φ j (b j) := by simpa [posScore, hact] using hj
    have hrank : PriorityOrder.rank posScore j = PriorityOrder.rank (activeScore β φ b) j := by
      simp only [PriorityOrder.rank, PriorityOrder.rankIn]
      apply congrArg Finset.card
      refine Finset.filter_congr fun a _ => ?_
      by_cases ha : 0 < b a ∧ 0 ≤ φ a (b a)
      · simp [PriorityOrder.Beats, posScore, activeScore, hact, ha]
      · have hneg : (-1 : ℝ) < β j * φ j (b j) := (neg_lt_zero.mpr zero_lt_one).trans hscore
        simp [PriorityOrder.Beats, posScore, activeScore, hact, ha, hscore.not_gt, hscore.ne',
          hneg.not_gt, hneg.ne']
    congr 1
    simp only [myersonStepInd, ← hrank, hact, and_true]
    split_ifs with h
    exacts [MultiUnit.allocation_eq_one_iff.mpr h, MultiUnit.allocation_eq_zero_iff.mpr h]
  -- Combine across slots `r : Fin k`.
  have hlhs : ∑ j, φ j (b j) * y j ≤ ∑ r : Fin k, slotStep μ r * ∑ j, posScore j * z r j := by
    calc ∑ j, φ j (b j) * y j
        = ∑ j, ∑ r : Fin k, slotStep μ r * ((β j * φ j (b j)) * z r j) := by
          sum_ring [hy_decomp]
      _ ≤ ∑ j, ∑ r : Fin k, slotStep μ r * (posScore j * z r j) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hφ_le_pos j) (by dsimp [z]; split_ifs <;> norm_num))
              (slotStep_nonneg hμ hμ_nonneg r)
      _ = ∑ r : Fin k, slotStep μ r * ∑ j, posScore j * z r j := by
          sum_ring
  have hrhs : ∑ r : Fin k, slotStep μ r * ∑ j, posScore j * myersonStepInd r β φ b j =
      ∑ j, φ j (b j) * myersonSlotAlloc μ β φ b j := by
    calc ∑ r : Fin k, slotStep μ r * ∑ j, posScore j * myersonStepInd r β φ b j
        = ∑ j, ∑ r : Fin k, slotStep μ r * (posScore j * myersonStepInd r β φ b j) := by
          sum_ring
      _ = ∑ j, φ j (b j) * myersonSlotAlloc μ β φ b j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [myersonSlotAlloc_eq_sum_stepInd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          unfold myersonStepInd
          dsimp only [posScore]
          by_cases hact : 0 < b j ∧ 0 ≤ φ j (b j)
          · simp only [hact, and_true, ↓reduceIte]; split_ifs <;> ring
          · simp only [hact, and_false, ↓reduceIte, mul_zero]
  exact hlhs.trans ((Finset.sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (hstep r) (slotStep_nonneg hμ hμ_nonneg r)).trans_eq hrhs)

omit [Fintype ι] [LinearOrder ι] in
private theorem measurable_activeScore {β : ι → ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ j, Measurable (φ j)) (l : ι) :
    Measurable fun b : ι → ℝ => activeScore β φ b l := by
  unfold activeScore
  exact Measurable.ite
    ((measurableSet_lt measurable_const (measurable_pi_apply l)).inter
      (measurableSet_le measurable_const ((hφ l).comp (measurable_pi_apply l))))
    (measurable_const.mul ((hφ l).comp (measurable_pi_apply l)))
    measurable_const

private theorem measurable_rank_activeScore {β : ι → ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ j, Measurable (φ j)) (j : ι) :
    Measurable fun b : ι → ℝ => PriorityOrder.rank (activeScore β φ b) j := by
  classical
  have heq : (fun b : ι → ℝ => PriorityOrder.rank (activeScore β φ b) j) =
      fun b => ∑ l : ι, if PriorityOrder.Beats (activeScore β φ b) l j then (1 : ℕ) else 0 := by
    funext b; simp [PriorityOrder.rank, PriorityOrder.rankIn]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun l _ => ?_
  have hm : MeasurableSet {b : ι → ℝ | PriorityOrder.Beats (activeScore β φ b) l j} := by
    simp only [PriorityOrder.Beats]
    exact (measurableSet_lt (measurable_activeScore hφ j) (measurable_activeScore hφ l)).union
      ((measurableSet_eq_fun (measurable_activeScore hφ j) (measurable_activeScore hφ l)).inter
        (MeasurableSet.const (l < j)))
  exact Measurable.ite hm measurable_const measurable_const

/-- `myersonSlotAlloc` is measurable in the bid profile whenever every `φ j` is measurable. -/
theorem measurable_myersonSlotAlloc {μ : Fin k → ℝ} {β : ι → ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ j, Measurable (φ j)) (j : ι) :
    Measurable fun b : ι → ℝ => myersonSlotAlloc μ β φ b j := by
  have heq : (fun b : ι → ℝ => myersonSlotAlloc μ β φ b j) =
      fun b => ∑ r : Fin k, (slotStep μ r * β j) * myersonStepInd r β φ b j :=
    funext fun b => myersonSlotAlloc_eq_sum_stepInd μ β φ b j
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun r _ => measurable_const.mul ?_
  unfold myersonStepInd
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt (measurable_rank_activeScore hφ j) measurable_const).inter
    ((measurableSet_lt measurable_const (measurable_pi_apply j)).inter
      (measurableSet_le measurable_const ((hφ j).comp (measurable_pi_apply j))))

/-- For independent regular value distributions, `myerson (myersonSlotAlloc ...)` is DSIC. -/
theorem myersonSlotMechanism_isDSIC {μ : Fin k → ℝ} {β : ι → ℝ}
    {ν : ι → Measure ℝ} {f : ι → ℝ → NNReal} {h : ι → ℝ}
    (hμ : Antitone μ) (hμ_nonneg : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j)
    (hreg : ∀ j, IsRegular (ν j) (f j) (h j)) :
    (myerson (myersonSlotAlloc μ β fun j => virtualValue (ν j) (f j))).IsDSIC :=
  myerson_isDSIC (isMonotone_myersonSlotAlloc hμ hμ_nonneg hβ
    fun j => (hreg j).strictMonoOn_Ioi.monotoneOn)

/-- `myerson (myersonSlotAlloc ...)` is individually rational for nonnegative CTRs. -/
theorem myersonSlotMechanism_isIR {μ : Fin k → ℝ} {β : ι → ℝ} {φ : ι → ℝ → ℝ}
    (hμ_nonneg : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j) :
    (myerson (myersonSlotAlloc μ β φ)).IsIR :=
  myerson_isIR fun b _ j => by
    unfold myersonSlotAlloc
    split_ifs
    exacts [mul_nonneg (hμ_nonneg _) (hβ j), le_rfl]

/-- **Myerson's revenue-maximizing slot auction** ([LahaiePennockSaberiVohra2007], §28.3.1,
p. 703; [Myerson1981]): for independent value distributions `ν j` with densities `f j` on
`[0, h j]` and separable CTRs `αᵢⱼ = μᵢ βⱼ ∈ [0, 1]` (`Antitone μ`), every DSIC, individually
rational slot mechanism `M` with measurable feasible allocations in `slotFeasible μ β` has
expected revenue at most that of
`myerson (myersonSlotAlloc μ β (fun j => virtualValue (ν j) (f j)))`
(which is itself DSIC and IR when each `ν j` is regular, by `myersonSlotMechanism_isDSIC` and
`myersonSlotMechanism_isIR`). As in `Mechanism.IsDSIC.integral_sum_payment_le`, no `Integrable`
hypothesis is required on `M.payment`: if `fun v => ∑ j, M.payment v j` is not integrable (for
example, due to a non-integrable negative subsidy), the Bochner integral on the left is `0` by
`MeasureTheory.integral_undef` and the bound still holds because the right-hand side is
nonnegative and integrable. -/
theorem integral_sum_payment_le_myersonSlot {μ : Fin k → ℝ} {β : ι → ℝ}
    {ν : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] {f : ι → ℝ → NNReal} {h : ι → ℝ}
    (hμ : Antitone μ) (hμ01 : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1) (hβ01 : ∀ j, 0 ≤ β j ∧ β j ≤ 1)
    (hν : ∀ j, HasValueDensity (ν j) (f j) (h j))
    {M : SingleParameter.Mechanism ι} (hM : M.IsDSIC) (hIR : M.IsIR)
    (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ slotFeasible μ β)
    (hMm : ∀ j, Measurable fun v => M.allocation v j) :
    ∫ v, ∑ j, M.payment v j ∂Measure.pi ν ≤
      ∫ v, ∑ j, (myerson (myersonSlotAlloc μ β fun l => virtualValue (ν l) (f l))).payment v j
        ∂Measure.pi ν := by
  refine integral_sum_payment_le_myerson hν (X := slotFeasible μ β) ?_
    (isVirtualWelfareMaximizing_myersonSlotAlloc hμ (fun i => (hμ01 i).1) (fun j => (hβ01 j).1)
      (fun j => virtualValue_le (ν j) (f j) 0))
    (fun j => measurable_myersonSlotAlloc (fun l => (hν l).measurable_virtualValue) j)
    hM hIR hMX hMm
  rintro y ⟨assign, -, hy⟩ j
  rw [hy j]
  cases assign j with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some i =>
    exact ⟨mul_nonneg (hμ01 i).1 (hβ01 j).1,
      (mul_le_mul_of_nonneg_left (hβ01 j).2 (hμ01 i).1).trans (by linarith [(hμ01 i).2])⟩

/-- **Generalized Vickrey slot payments with reserve price `r`** ([LahaiePennockSaberiVohra2007],
§28.3.1, p. 703): for bidder-independent CTRs (`β = fun _ => 1`) and a common virtual valuation
`φ` strictly increasing on `(0, ∞)` with reserve threshold `r` (`IsReserveThreshold φ r`), the
Myerson payment of `myersonSlotAlloc` charges every assigned active bidder `j` (ranked in slot
`i = PriorityOrder.rank b j < k` with `0 < b j ∧ 0 ≤ φ (b j)`) the exact generalized Vickrey slot
payment with reserve price `r`:
`∑ s ≥ i, (μ s - μ (s + 1)) * max r (MultiUnit.bidAtRank (s + 1) b)`,
and charges every other bidder `0`. -/
theorem myersonPayment_myersonSlotAlloc_iid {μ : Fin k → ℝ} {φ : ℝ → ℝ} {r : ℝ}
    (hφ : StrictMonoOn φ (Ioi 0)) (hr : IsReserveThreshold φ r)
    {b : ι → ℝ} (hb : 0 ≤ b) (j : ι) :
    myersonPayment (myersonSlotAlloc μ (fun _ => 1) (fun _ => φ)) b j =
      if h : PriorityOrder.rank b j < k ∧ 0 < b j ∧ 0 ≤ φ (b j) then
        ∑ s ∈ Finset.Ici (⟨PriorityOrder.rank b j, h.1⟩ : Fin k),
          slotStep μ s * max r (MultiUnit.bidAtRank (s.val + 1) b)
      else 0 := by
  have hrank_active : ∀ {b' : ι → ℝ}, 0 ≤ b' → ∀ {x : ι}, 0 < b' x → 0 ≤ φ (b' x) →
      PriorityOrder.rank (activeScore (fun _ => 1) (fun _ => φ) b') x =
        PriorityOrder.rank b' x := by
    intro b' hb' x hxp hφx
    classical
    simp only [PriorityOrder.rank, PriorityOrder.rankIn]
    congr 1; ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hxsc : activeScore (fun _ => 1) (fun _ => φ) b' x = φ (b' x) := by
      simp [activeScore, hxp, hφx]
    by_cases hl : 0 < b' l ∧ 0 ≤ φ (b' l)
    · have hlsc : activeScore (fun _ => 1) (fun _ => φ) b' l = φ (b' l) := by
        simp [activeScore, hl]
      have heq_iff : φ (b' x) = φ (b' l) ↔ b' x = b' l :=
        ⟨fun h => hφ.injOn hxp hl.1 h, congrArg φ⟩
      simp only [PriorityOrder.Beats, hxsc, hlsc, hφ.lt_iff_lt hxp hl.1, heq_iff]
    · have hlsc : activeScore (fun _ => 1) (fun _ => φ) b' l = -1 := by
        simp [activeScore, hl]
      have hbl_lt : b' l < b' x := by
        rcases (hb' l).eq_or_lt with h0 | hpos
        · exact h0 ▸ hxp
        · have hφl : φ (b' l) < 0 := lt_of_not_ge fun hge => hl ⟨hpos, hge⟩
          exact (hφ.lt_iff_lt hpos hxp).mp (hφl.trans_le hφx)
      constructor
      · intro hbeat
        have := PriorityOrder.le_of_beats hbeat
        rw [hxsc, hlsc] at this; linarith
      · intro hbeat
        exact absurd (PriorityOrder.le_of_beats hbeat) (not_le_of_gt hbl_lt)
  have hstep_pay : ∀ s : Fin k,
      myersonPayment (myersonStepInd s (fun _ => 1) (fun _ => φ)) b j =
        max r (MultiUnit.bidAtRank (s.val + 1) b) *
          myersonStepInd s (fun _ => 1) (fun _ => φ) b j := by
    intro s
    have hbin : IsBinary (myersonStepInd (ι := ι) s (fun _ => 1) (fun _ => φ)) := fun b' _ l => by
      unfold myersonStepInd; split_ifs <;> simp
    have hmono : IsMonotone (myersonStepInd (ι := ι) s (fun _ => 1) (fun _ => φ)) :=
      isMonotone_myersonStepInd s (fun _ => zero_le_one) (fun _ => hφ.monotoneOn)
    rw [← criticalBid_mul_eq_myersonPayment hmono hbin hb j]
    by_cases hwin : PriorityOrder.rank (activeScore (fun _ : ι => (1 : ℝ)) (fun _ => φ) b) j <
        s.val + 1 ∧ 0 < b j ∧ 0 ≤ φ (b j)
    · obtain ⟨hwin_r, hwin_pos, hwin_φ⟩ := hwin
      obtain ⟨hr0, hr_hi, hr_lo⟩ := hr
      have hwin_b : MultiUnit.Wins (s.val + 1) b j := by
        rw [MultiUnit.Wins, ← hrank_active hb hwin_pos hwin_φ]; exact hwin_r
      have hcrit_b : criticalBid (MultiUnit.allocation (s.val + 1)) b j =
          MultiUnit.bidAtRank (s.val + 1) b :=
        MultiUnit.criticalBid_allocation_of_wins hb hwin_b
      have hcrit : criticalBid (myersonStepInd s (fun _ => 1) (fun _ => φ)) b j =
          max r (MultiUnit.bidAtRank (s.val + 1) b) := by
        refine criticalBid_eq_of_threshold (le_max_of_le_left hr0) (fun z hz => ?_)
          (fun z hz h1 => ?_)
        · have hzpos : 0 < z := (hr0.trans (le_max_left _ _)).trans_lt hz
          have hφz : 0 ≤ φ z := hr_hi z ((le_max_left _ _).trans_lt hz)
          have hzb : criticalBid (MultiUnit.allocation (s.val + 1)) b j < z :=
            hcrit_b ▸ (le_max_right _ _).trans_lt hz
          have hwin_self : MultiUnit.allocation (s.val + 1) (Function.update b j (b j)) j = 1 := by
            rw [Function.update_eq_self]
            exact MultiUnit.allocation_eq_one_iff.mpr hwin_b
          have halloc1 := eq_one_of_criticalBid_lt (MultiUnit.isMonotone_allocation (s.val + 1))
            (MultiUnit.isBinary_allocation (s.val + 1)) hb (hb j) hwin_self hzpos.le hzb
          have hrank_lt : PriorityOrder.rank (Function.update b j z) j < s.val + 1 :=
            MultiUnit.allocation_eq_one_iff.mp halloc1
          have hact_upd : 0 < Function.update b j z j ∧ 0 ≤ φ (Function.update b j z j) := by
            simpa only [Function.update_self] using And.intro hzpos hφz
          have hrank_eq := hrank_active (update_nonneg hb j hzpos.le) hact_upd.1 hact_upd.2
          unfold myersonStepInd
          rw [ite_eq_left ⟨hrank_eq ▸ hrank_lt, hact_upd⟩]
        · unfold myersonStepInd at h1
          have hcond : PriorityOrder.rank (activeScore (fun _ => 1) (fun _ => φ)
              (Function.update b j z)) j < s.val + 1 ∧
              0 < Function.update b j z j ∧ 0 ≤ φ (Function.update b j z j) := by
            by_contra hnot; rw [ite_eq_right hnot] at h1; norm_num at h1
          obtain ⟨hc_r, hc_pos, hc_φ⟩ := hcond
          have hrank_eq := hrank_active (update_nonneg hb j hz) hc_pos hc_φ
          rw [hrank_eq] at hc_r
          rw [Function.update_self] at hc_pos hc_φ
          refine max_le (hr_lo z hc_pos hc_φ) ?_
          rw [← hcrit_b]
          exact criticalBid_le hz (MultiUnit.allocation_eq_one_iff.mpr hc_r)
      rw [hcrit]
    · simp only [myersonStepInd, ite_eq_right hwin, mul_zero]
  rw [myersonPayment_eq_sum_of_monotone (Finset.univ : Finset (Fin k))
    (fun s => slotStep μ s * 1) (fun s => myersonStepInd s (fun _ => 1) (fun _ => φ))
    (myersonSlotAlloc μ (fun _ => 1) (fun _ => φ)) hb j
    (fun z _ => myersonSlotAlloc_eq_sum_stepInd μ (fun _ => 1) (fun _ => φ)
      (Function.update b j z) j)
    (fun s _ => isMonotone_myersonStepInd s (fun _ => zero_le_one) (fun _ => hφ.monotoneOn))]
  simp_rw [mul_one, hstep_pay]
  by_cases hact : 0 < b j ∧ 0 ≤ φ (b j)
  · have hreq := hrank_active hb hact.1 hact.2
    by_cases hlt : PriorityOrder.rank b j < k
    · have hcond : PriorityOrder.rank b j < k ∧ 0 < b j ∧ 0 ≤ φ (b j) := ⟨hlt, hact⟩
      rw [dite_eq_left hcond]
      let i : Fin k := ⟨PriorityOrder.rank b j, hlt⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici i))]
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hle : i ≤ s := Finset.mem_Ici.mp hs
        have hle' : PriorityOrder.rank b j ≤ s.val := hle
        rw [myersonStepInd, hreq,
          ite_eq_left ⟨show PriorityOrder.rank b j < s.val + 1 by omega, hact⟩, mul_one]
      · intro s _ hs
        have hgt : s < i := not_le.mp (Finset.mem_Ici.not.mp hs)
        have hgt' : s.val < PriorityOrder.rank b j := hgt
        rw [myersonStepInd, hreq,
          ite_eq_right (fun h : PriorityOrder.rank b j < s.val + 1 ∧ _ => by omega),
          mul_zero, mul_zero]
    · rw [dite_eq_right (fun h => hlt h.1)]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [myersonStepInd, hreq,
        ite_eq_right (fun h : PriorityOrder.rank b j < s.val + 1 ∧ _ => by omega),
        mul_zero, mul_zero]
  · rw [dite_eq_right (fun h => hact h.2)]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [myersonStepInd,
      ite_eq_right (fun h : PriorityOrder.rank (activeScore (fun _ => 1) (fun _ => φ) b) j <
        s.val + 1 ∧ _ => hact h.2),
      mul_zero, mul_zero]

end MyersonSlotAuction

end Cslib.GameTheory.SponsoredSearch
