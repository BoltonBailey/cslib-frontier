/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.EnvyFree
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Generalized second price (GSP) sponsored search auction

The unit-weight generalized second price (GSP) auction ("rank by bid", Overture mechanism) in the
static full-information model with bidder-independent click-through rates `μ : Fin k → ℝ`
([LahaiePennockSaberiVohra2007], Chapter 28, §§28.2–28.3, pp. 701–707).

Rather than choosing a fixed tie-breaking bid-ranking function, the auction is formulated via the
outcome relation `IsAssortative b σ` (`EnvyFree`): an assignment `σ : Fin k ↪ ι` is a valid
unit-weight GSP outcome of a bid profile `b : ι → ℝ` whenever bids are non-increasing along the
slots and every unassigned bidder bids at most every assigned bidder's bid (ties may be broken
arbitrarily). The per-click price charged to slot `i` is `gspPerClickPrice b σ i`: the bid of the
bidder in slot `i + 1`, or the highest unassigned bid (`0` if all bidders are assigned) for the
last slot (`nextSlotValue b σ (maxUnassignedValue b σ) i`).

A bid profile and outcome `(b, σ)` form a **tie-robust full-information (Nash) equilibrium**
(`IsGSPEquilibrium`) if `b` is nonnegative, `σ` is a GSP outcome of `b`, and no bidder can raise its
utility by deviating to any nonnegative bid `z ≥ 0` under *any* consistent GSP outcome `σ'` of the
modified profile `Function.update b j z`.

The main theorem `exists_isGSPEquilibrium_locallyEnvyFree` formalizes **Theorem 28.2**
([LahaiePennockSaberiVohra2007], §28.3.2, pp. 706–707): under strictly decreasing positive CTRs
and nonnegative bidder values (`k ≤ Fintype.card ι`), the explicit bid profile `minEnvyFreeBid`
(slot `0` bids `v (σ 0)`, slot `i` (`i ≥ 1`) bids `minEnvyFreePrice μ v σ (i - 1) / μ (i - 1)`,
and every unassigned bidder bids its true value `v j`) supports a tie-robust Nash equilibrium whose
allocation is optimal and locally envy-free, and whose total slot payments equal `minEnvyFreePrice`
(the Vickrey prices identified in `CslibFrontier.GameTheory.Mechanism.SponsoredSearch.VCG`).

*Notes on the printed proof of Theorem 28.2*: in [LahaiePennockSaberiVohra2007], p. 706, the
displayed inequality `p*_{j-1}/μ_{j-1} ≥ p*_{j-1}/μ_j` has the wrong direction because
`μ_{j-1} > μ_j > 0`; monotonicity `p*_{j-1}/μ_{j-1} ≥ p*_j/μ_j` holds instead by multiplying the
local envy-freeness inequality (28.9) by `μ_j` and using individual rationality
`μ_j v_j - p*_j ≥ 0`. Also, the printed proof omits the explicit unilateral deviation check on
p. 707; we prove it in full (independently of tie-breaking) through `isGSPEquilibrium_iff`, whose
sufficiency direction is a pigeonhole lower bound on `gspPerClickPrice` after any deviation. No
running-time claim is made.

## Main definitions

* `Cslib.GameTheory.SponsoredSearch.gspPerClickPrice`: per-click price charged to slot `i`.
* `Cslib.GameTheory.SponsoredSearch.gspSlotPrice`: total expected payment `μ i * gspPerClickPrice`.
* `Cslib.GameTheory.SponsoredSearch.gspUtility`: quasilinear utility of bidder `j`.
* `Cslib.GameTheory.SponsoredSearch.IsGSPEquilibrium`: tie-robust full-information Nash equilibrium.
* `Cslib.GameTheory.SponsoredSearch.minEnvyFreeBid`: equilibrium bid profile implementing
  `minEnvyFreePrice`.

## Main results

* `Cslib.GameTheory.SponsoredSearch.isGSPEquilibrium_iff`: exact characterization of tie-robust
  GSP equilibria by four deviation inequalities (move up, move down, drop out, enter)
  ([LahaiePennockSaberiVohra2007], base case of Exercise 28.4(a), p. 715).
* `Cslib.GameTheory.SponsoredSearch.isGSPEquilibrium_of_isLocallyEnvyFree`: under
  strictly decreasing positive CTRs, nonnegative assortative bids with locally envy-free GSP
  payments form a tie-robust equilibrium.
* `Cslib.GameTheory.SponsoredSearch.gspSlotPrice_minEnvyFreeBid`: the GSP slot payments under
  `minEnvyFreeBid` equal `minEnvyFreePrice`.
* `Cslib.GameTheory.SponsoredSearch.isGSPEquilibrium_minEnvyFreeBid`: for every assortative
  assignment `σ`, `(minEnvyFreeBid μ v σ, σ)` is a tie-robust GSP equilibrium.
* `Cslib.GameTheory.SponsoredSearch.exists_isGSPEquilibrium_locallyEnvyFree`: **Theorem 28.2**
  ([LahaiePennockSaberiVohra2007], §28.3.2, pp. 706–707).

## References

* [S. Lahaie, D. M. Pennock, A. Saberi, and R. V. Vohra, *Sponsored Search Auctions*, Ch. 28 in
  *Algorithmic Game Theory*][LahaiePennockSaberiVohra2007]
-/

public section

namespace Cslib.GameTheory.SponsoredSearch

variable {k : ℕ} {ι : Type*}

/-- Per-click price charged to slot `i : Fin k` under the unit-weight GSP auction with bids `b`
and assignment `σ`: the bid of the bidder in slot `i + 1`, or the highest unassigned bid
(`maxUnassignedValue b σ`, which is `0` when all bidders are assigned) for the last slot
([LahaiePennockSaberiVohra2007], §28.2, p. 702). -/
@[expose] noncomputable def gspPerClickPrice [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (σ : Fin k ↪ ι) (i : Fin k) : ℝ :=
  nextSlotValue b σ (maxUnassignedValue b σ) i

/-- Total expected payment per impression for slot `i : Fin k` under GSP
(`μ i * gspPerClickPrice`). -/
@[expose] noncomputable def gspSlotPrice [Fintype ι] [DecidableEq ι]
    (μ : Fin k → ℝ) (b : ι → ℝ) (σ : Fin k ↪ ι) (i : Fin k) : ℝ :=
  μ i * gspPerClickPrice b σ i

/-- Quasilinear expected utility per impression of bidder `j` in the GSP auction with CTRs `μ`,
per-click values `v`, bids `b`, and assignment `σ`: `μ i * (v j - gspPerClickPrice b σ i)` if
`j` sits in slot `i`, and `0` if `j` is unassigned. -/
@[expose] noncomputable def gspUtility [Fintype ι] [DecidableEq ι]
    (μ : Fin k → ℝ) (v b : ι → ℝ) (σ : Fin k ↪ ι) (j : ι) : ℝ :=
  ∑ i : Fin k, if σ i = j then μ i * (v j - gspPerClickPrice b σ i) else 0

/-- Quasilinear utility of the assigned bidder `σ i` under GSP. -/
@[simp]
theorem gspUtility_apply_slot [Fintype ι] [DecidableEq ι]
    (μ : Fin k → ℝ) (v b : ι → ℝ) (σ : Fin k ↪ ι) (i : Fin k) :
    gspUtility μ v b σ (σ i) = μ i * (v (σ i) - gspPerClickPrice b σ i) := by
  simp only [gspUtility, σ.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- An unassigned bidder receives utility `0` under GSP. -/
theorem gspUtility_of_not_mem_range [Fintype ι] [DecidableEq ι]
    (μ : Fin k → ℝ) (v b : ι → ℝ) (σ : Fin k ↪ ι) {j : ι} (hj : j ∉ Set.range σ) :
    gspUtility μ v b σ j = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hj ⟨i, h⟩

private theorem gspPerClickPrice_nonneg [Fintype ι] [DecidableEq ι]
    {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) (σ : Fin k ↪ ι) (i : Fin k) :
    0 ≤ gspPerClickPrice b σ i := by
  simp only [gspPerClickPrice, nextSlotValue]
  split_ifs
  exacts [hb _, maxUnassignedValue_nonneg hb σ]

private theorem bid_le_gspPerClickPrice_of_lt [Fintype ι] [DecidableEq ι] {b : ι → ℝ}
    {σ : Fin k ↪ ι} (hσ : IsAssortative b σ) {s r : Fin k} (hsr : s < r) :
    b (σ r) ≤ gspPerClickPrice b σ s := by
  simp only [gspPerClickPrice, nextSlotValue, lt_of_le_of_lt hsr r.isLt, ↓reduceDIte]
  exact hσ.antitone hsr

private theorem unassigned_le_gspPerClickPrice [Fintype ι] [DecidableEq ι] {b : ι → ℝ}
    {σ : Fin k ↪ ι} (hσ : IsAssortative b σ) (s : Fin k) {y : ι} (hy : y ∉ Set.range σ) :
    b y ≤ gspPerClickPrice b σ s := by
  simp only [gspPerClickPrice, nextSlotValue]
  split_ifs with hlt
  exacts [hσ.unassigned_le ⟨s.val + 1, hlt⟩ y hy, le_maxUnassignedValue b σ hy]

/-- Pigeonhole lower bound on the per-click price of slot `s` in any GSP outcome `σ'` of `b'`:
if `x` sits in slot `s` and there is a set `T` of at least `s + 1` *other* bidders each bidding
at least `c`, then the per-click price paid by slot `s` is at least `c` (any tie-breaking). -/
theorem le_gspPerClickPrice_of_card_le [Fintype ι] [DecidableEq ι]
    {b' : ι → ℝ} {σ' : Fin k ↪ ι} (hσ' : IsAssortative b' σ') {s : Fin k} {x : ι}
    (hsx : σ' s = x) {T : Finset ι} (hxT : x ∉ T) (hcard : s.val + 1 ≤ T.card)
    {c : ℝ} (hbid : ∀ y ∈ T, c ≤ b' y) :
    c ≤ gspPerClickPrice b' σ' s := by
  have hU_card : ((Finset.Iio s).map σ').card < T.card := by
    rw [Finset.card_map, Fin.card_Iio]
    omega
  obtain ⟨y, hyT, hyU⟩ : ∃ y ∈ T, y ∉ (Finset.Iio s).map σ' :=
    Finset.not_subset.mp fun hsub => hU_card.not_ge (Finset.card_le_card hsub)
  by_cases hyrange : y ∈ Set.range σ'
  · obtain ⟨r, rfl⟩ := hyrange
    exact (hbid _ hyT).trans (bid_le_gspPerClickPrice_of_lt hσ' (lt_of_le_of_ne
      (not_lt.mp fun hlt => hyU (Finset.mem_map.mpr ⟨r, Finset.mem_Iio.mpr hlt, rfl⟩))
      (Ne.symm fun h => hxT (hsx ▸ h ▸ hyT))))
  · exact (hbid _ hyT).trans (unassigned_le_gspPerClickPrice hσ' s hyrange)

/-- In a GSP outcome, the bidder in slot `i` pays at most its own (nonnegative) bid per click. -/
private theorem gspPerClickPrice_le_of_isAssortative [Fintype ι] [DecidableEq ι] {b : ι → ℝ}
    {σ : Fin k ↪ ι} (hσ : IsAssortative b σ) {i : Fin k} (hi : 0 ≤ b (σ i)) :
    gspPerClickPrice b σ i ≤ b (σ i) := by
  simp only [gspPerClickPrice, nextSlotValue]
  split_ifs
  exacts [hσ.antitone (Fin.le_def.mpr (Nat.le_succ _)),
    maxUnassignedValue_le (fun _ y hy => hσ.unassigned_le i y hy) fun _ => hi]

/-- **Moving up costs the incumbent's bid**: if bidder `x` deviates to bid `z` and lands in slot `s`
of a GSP outcome `σ'`, while `x` held none of the slots `0, …, s` of the GSP outcome `σ` of `b`,
then `x` pays at least `b (σ s)` per click (whatever the tie-breaking). -/
private theorem le_gspPerClickPrice_update_of_forall_ne [Fintype ι] [DecidableEq ι] {b : ι → ℝ}
    {σ σ' : Fin k ↪ ι} {x : ι} {z : ℝ} (hσ : IsAssortative b σ)
    (hσ' : IsAssortative (Function.update b x z) σ') {s : Fin k} (hsx : σ' s = x)
    (hnot : ∀ r ≤ s, σ r ≠ x) :
    b (σ s) ≤ gspPerClickPrice (Function.update b x z) σ' s :=
  le_gspPerClickPrice_of_card_le hσ' hsx (T := (Finset.Iic s).map σ)
    (mt Finset.mem_map.mp fun ⟨r, hr, hrx⟩ => hnot r (Finset.mem_Iic.mp hr) hrx)
    (by rw [Finset.card_map, Fin.card_Iic]) fun y hy => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hy
      update_simp [hnot r (Finset.mem_Iic.mp hr)] using hσ.antitone (Finset.mem_Iic.mp hr)

/-- **Moving down does not lower the price**: if bidder `x = σ t` of the GSP outcome `σ` of
nonnegative bids `b` deviates to a bid `z ≥ 0` and lands in slot `s ≥ t` of a GSP outcome `σ'`,
then `x` pays at least the current per-click price of slot `s` (whatever the tie-breaking). -/
private theorem gspPerClickPrice_le_update_of_le [Fintype ι] [DecidableEq ι] {b : ι → ℝ}
    {σ σ' : Fin k ↪ ι} {x : ι} {z : ℝ} (hb : ∀ j, 0 ≤ b j) (hz : 0 ≤ z)
    (hσ : IsAssortative b σ) (hσ' : IsAssortative (Function.update b x z) σ') {s t : Fin k}
    (htx : σ t = x) (hsx : σ' s = x) (hts : t ≤ s) :
    gspPerClickPrice b σ s ≤ gspPerClickPrice (Function.update b x z) σ' s := by
  by_cases hlt : s.val + 1 < k
  · let s1 : Fin k := ⟨s.val + 1, hlt⟩
    have hxmem : x ∈ (Finset.Iic s1).map σ :=
      Finset.mem_map.mpr ⟨t, Finset.mem_Iic.mpr (Nat.le_succ_of_le hts), htx⟩
    simpa only [gspPerClickPrice, nextSlotValue, hlt, ↓reduceDIte] using
      le_gspPerClickPrice_of_card_le hσ' hsx (Finset.notMem_erase x ((Finset.Iic s1).map σ))
        (by simp [Finset.card_erase_of_mem hxmem, s1])
        fun y hy => by
          obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp (Finset.mem_of_mem_erase hy)
          update_simp [Finset.ne_of_mem_erase hy] using hσ.antitone (Finset.mem_Iic.mp hr)
  · rw [show gspPerClickPrice b σ s = maxUnassignedValue b σ by
      simp only [gspPerClickPrice, nextSlotValue, hlt, ↓reduceDIte], maxUnassignedValue]
    split_ifs with hne
    · obtain ⟨jstar, hjmem, hjval⟩ := Finset.exists_mem_eq_sup' hne b
      have hjrange : jstar ∉ Set.range σ := by
        simpa [Set.mem_range] using (Finset.mem_sdiff.mp hjmem).2
      have hjx : jstar ≠ x := fun h => hjrange ⟨t, htx.trans h.symm⟩
      rw [hjval]
      refine le_gspPerClickPrice_of_card_le hσ' hsx
        (T := insert jstar ((Finset.univ.map σ).erase x))
        (mt Finset.mem_insert.mp (not_or.mpr ⟨hjx.symm, Finset.notMem_erase _ _⟩)) ?_ fun y hy => ?_
      · have hx : x ∈ Finset.univ.map σ := Finset.mem_map.mpr ⟨t, Finset.mem_univ t, htx⟩
        finset_card
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · rw [Function.update_of_ne hjx]
        · obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_of_mem_erase hy')
          update_simp [Finset.ne_of_mem_erase hy'] using hσ.unassigned_le r jstar hjrange
    · exact gspPerClickPrice_nonneg
        ((Function.forall_update_iff b fun _ y => 0 ≤ y).mpr ⟨hz, fun l _ => hb l⟩) σ' s

/-- A bid profile `b : ι → ℝ` and assignment `σ : Fin k ↪ ι` form a **tie-robust full-information
(Nash) equilibrium** of the unit-weight GSP auction ([LahaiePennockSaberiVohra2007], §28.3.2,
pp. 705–707) if bids are nonnegative, `σ` is a valid unit-weight GSP outcome of `b` (i.e.,
`IsAssortative b σ`: bids are non-increasing along the slots and unassigned bidders bid at most
every assigned bidder's bid, breaking ties arbitrarily), and no bidder can strictly improve its
utility by changing its bid to any `z ≥ 0` under *any* consistent GSP outcome `σ'`
(`IsAssortative (Function.update b j z) σ'`). -/
structure IsGSPEquilibrium [Fintype ι] [DecidableEq ι]
    (μ : Fin k → ℝ) (v b : ι → ℝ) (σ : Fin k ↪ ι) : Prop where
  /-- Every bid is nonnegative. -/
  nonneg : ∀ j, 0 ≤ b j
  /-- `σ` is a valid unit-weight GSP outcome of `b` (`IsAssortative b σ`). -/
  outcome : IsAssortative b σ
  /-- No unilateral deviation to a nonnegative bid `z` helps under any tie-breaking outcome `σ'`. -/
  noDeviation : ∀ (j : ι) (z : ℝ), 0 ≤ z → ∀ (σ' : Fin k ↪ ι),
    IsAssortative (Function.update b j z) σ' →
    gspUtility μ v (Function.update b j z) σ' j ≤ gspUtility μ v b σ j

/-! ### Exact inequality characterization of GSP Nash equilibria (Exercise 28.4(a)) -/

section Characterization

variable [Fintype ι] [DecidableEq ι]

/-- The outcome listing bidder `x` in slot `r` and the bidders of `τ` in order in the other slots:
slot `r.succAbove p` holds `τ p`. Every deviation outcome in `isGSPEquilibrium_iff` has this
shape: `τ` is `σ` with one slot removed (`Fin.succAboveEmb`) or with the last slot cut off
(`Fin.castSuccEmb`). -/
private def insertEmb {n : ℕ} (r : Fin (n + 1)) (x : ι) (τ : Fin n ↪ ι)
    (hx : x ∉ Set.range τ) : Fin (n + 1) ↪ ι :=
  (finSuccEquiv' r).toEmbedding.trans (τ.optionElim x hx)

section InsertEmb

omit [Fintype ι] [DecidableEq ι]

variable {n : ℕ} {r : Fin (n + 1)} {x : ι} {τ : Fin n ↪ ι} {hx : x ∉ Set.range τ}

@[simp] private theorem insertEmb_self : insertEmb r x τ hx r = x := by
  simp [insertEmb, finSuccEquiv'_at]

@[simp] private theorem insertEmb_succAbove (p : Fin n) :
    insertEmb r x τ hx (r.succAbove p) = τ p := by
  simp [insertEmb, finSuccEquiv'_succAbove]

private theorem castSucc_le_succAbove (i : Fin (n + 1)) (p : Fin n) :
    p.castSucc ≤ i.succAbove p ∧ i.succAbove p ≤ p.succ := by
  rcases lt_or_ge p.castSucc i with h | h
  · simpa [Fin.succAbove_of_castSucc_lt _ _ h] using Fin.castSucc_le_succ p
  · simpa [Fin.succAbove_of_le_castSucc _ _ h] using Fin.castSucc_le_succ p

private theorem notMem_range_insertEmb {y : ι} :
    y ∉ Set.range (insertEmb r x τ hx) ↔ y ≠ x ∧ y ∉ Set.range τ := by
  refine ⟨fun hy => ⟨fun h => hy ⟨r, by simp [h]⟩, fun ⟨p, hp⟩ => hy ⟨r.succAbove p, by simp [hp]⟩⟩,
    ?_⟩
  rintro ⟨hyx, hyτ⟩ ⟨s, rfl⟩
  rcases Fin.eq_self_or_eq_succAbove r s with h | ⟨p, h⟩ <;> subst s
  exacts [hyx (by simp), hyτ ⟨p, by simp⟩]

/-- Inserting `x` into slot `r` gives an assortative outcome for `b` as soon as bids along `τ`
are non-increasing, `x` bids between its new neighbours, and every bidder left out bids at most
every bidder placed. -/
private theorem isAssortative_insertEmb {b : ι → ℝ} (hτ : Antitone (b ∘ τ))
    (hlt : ∀ p : Fin n, p.castSucc < r → b x ≤ b (τ p))
    (hgt : ∀ p : Fin n, r ≤ p.castSucc → b (τ p) ≤ b x)
    (hun : ∀ y, y ≠ x → y ∉ Set.range τ → b y ≤ b x ∧ ∀ p, b y ≤ b (τ p)) :
    IsAssortative b (insertEmb r x τ hx) := by
  refine ⟨fun a c hac => ?_, fun s y hy => ?_⟩
  · rcases Fin.eq_self_or_eq_succAbove r a with ha | ⟨p, ha⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove r c with hc | ⟨q, hc⟩ <;> subst a c <;>
      simp only [Function.comp_apply, insertEmb_self, insertEmb_succAbove]
    · exact le_rfl
    · exact hgt q ((Fin.lt_succAbove_iff_le_castSucc _ _).mp
        (lt_of_le_of_ne hac (Fin.ne_succAbove _ _)))
    · exact hlt p ((Fin.succAbove_lt_iff_castSucc_lt _ _).mp
        (lt_of_le_of_ne hac (Fin.succAbove_ne _ _)))
    · exact hτ (Fin.succAbove_le_succAbove_iff.mp hac)
  · obtain ⟨hyx, hyτ⟩ := notMem_range_insertEmb.mp hy
    rcases Fin.eq_self_or_eq_succAbove r s with h | ⟨p, h⟩ <;> subst s <;>
      simp only [insertEmb_self, insertEmb_succAbove]
    exacts [(hun y hyx hyτ).1, (hun y hyx hyτ).2 p]

/-- `isAssortative_insertEmb` for the deviation `Function.update b x z` of the inserted bidder. -/
private theorem isAssortative_update_insertEmb [DecidableEq ι] {b : ι → ℝ} {z : ℝ}
    (hτ : Antitone (b ∘ τ)) (hlt : ∀ p : Fin n, p.castSucc < r → z ≤ b (τ p))
    (hgt : ∀ p : Fin n, r ≤ p.castSucc → b (τ p) ≤ z)
    (hun : ∀ y, y ≠ x → y ∉ Set.range τ → b y ≤ z ∧ ∀ p, b y ≤ b (τ p)) :
    IsAssortative (Function.update b x z) (insertEmb r x τ hx) := by
  have hτx (p : Fin n) : Function.update b x z (τ p) = b (τ p) :=
    Function.update_of_ne (fun h => hx ⟨p, h⟩) _ _
  refine isAssortative_insertEmb (by rwa [Function.update_comp_eq_of_notMem_range _ _ hx])
    (fun p hp => ?_) (fun p hp => ?_) fun y hyx hyτ => ?_
  · simpa only [Function.update_self, hτx] using hlt p hp
  · simpa only [Function.update_self, hτx] using hgt p hp
  · simpa only [Function.update_self, Function.update_of_ne hyx, hτx] using hun y hyx hyτ

end InsertEmb

/-- **Exact Nash equilibrium inequalities for unit-weight GSP** ([LahaiePennockSaberiVohra2007],
base case of Exercise 28.4(a), p. 715): under nonnegative CTRs `μ`, `(b, σ)` is a tie-robust
full-information GSP Nash equilibrium if and only if `b ≥ 0`, `IsAssortative b σ`, and:
1. no assigned bidder `σ i` wants to move up to `r < i` (paying incumbent bid `b (σ r)`),
2. no assigned bidder `σ i` wants to move down to `r > i` (paying `gspPerClickPrice b σ r`),
3. if an unassigned bidder exists, every assigned bidder gets nonnegative utility, and
4. no unassigned bidder wants to enter any slot `r` (paying `b (σ r)`). -/
theorem isGSPEquilibrium_iff {μ : Fin k → ℝ} (hμ_nonneg : ∀ i, 0 ≤ μ i)
    {v b : ι → ℝ} {σ : Fin k ↪ ι} :
    IsGSPEquilibrium μ v b σ ↔
      (∀ j, 0 ≤ b j) ∧
      IsAssortative b σ ∧
      (∀ (i r : Fin k), r < i →
        μ r * (v (σ i) - b (σ r)) ≤ μ i * (v (σ i) - gspPerClickPrice b σ i)) ∧
      (∀ (i r : Fin k), i < r →
        μ r * (v (σ i) - gspPerClickPrice b σ r) ≤ μ i * (v (σ i) - gspPerClickPrice b σ i)) ∧
      (∀ (i : Fin k), (∃ j, j ∉ Set.range σ) →
        0 ≤ μ i * (v (σ i) - gspPerClickPrice b σ i)) ∧
      (∀ (j : ι), j ∉ Set.range σ → ∀ (r : Fin k), μ r * (v j - b (σ r)) ≤ 0) := by
  constructor
  · intro heq
    have hσ := heq.outcome
    rcases k with _ | n
    · exact ⟨heq.nonneg, hσ, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun _ _ r => r.elim0⟩
    have hdev {x : ι} {z : ℝ} (hz : 0 ≤ z) {r : Fin (n + 1)} {τ' : Fin n ↪ ι}
        (hx : x ∉ Set.range τ') (hτ' : Antitone (b ∘ τ'))
        (hlt : ∀ p, p.castSucc < r → z ≤ b (τ' p)) (hgt : ∀ p, r ≤ p.castSucc → b (τ' p) ≤ z)
        (hun : ∀ y, y ≠ x → y ∉ Set.range τ' → b y ≤ z ∧ ∀ p, b y ≤ b (τ' p)) :
        μ r * (v x - z) ≤ gspUtility μ v b σ x := by
      have hσ' := isAssortative_update_insertEmb (hx := hx) hτ' hlt hgt hun
      have hp : gspPerClickPrice (Function.update b x z) (insertEmb r x τ' hx) r ≤ z := by
        simpa only [insertEmb_self, Function.update_self] using
          gspPerClickPrice_le_of_isAssortative hσ' (i := r) (by simp [hz])
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hp _) (hμ_nonneg r)).trans
        ((insertEmb_self (r := r) (x := x) (τ := τ') (hx := hx) ▸
          gspUtility_apply_slot μ v (Function.update b x z) (insertEmb r x τ' hx) r) ▸
          heq.noDeviation x z hz _ hσ')
    let τ (i : Fin (n + 1)) := (Fin.succAboveEmb i).trans σ
    have hτ i : Antitone (b ∘ τ i) :=
      hσ.antitone.comp_monotone (Fin.strictMono_succAbove i).monotone
    have hστ i : σ i ∉ Set.range (τ i) := fun ⟨p, hp⟩ => Fin.succAbove_ne i p (σ.injective hp)
    have hτσ {i y} (hy : y ≠ σ i) (hyτ : y ∉ Set.range (τ i)) : y ∉ Set.range σ := fun ⟨s, hs⟩ =>
      let ⟨p, hp⟩ := Fin.exists_succAbove_eq fun h => hy (hs ▸ congrArg σ h)
      hyτ ⟨p, by simpa [τ, hp] using hs⟩
    refine ⟨heq.nonneg, hσ, fun i r hri => ?_, fun i r hir => ?_, fun i ⟨j0, hj0⟩ => ?_,
      fun j hj r => ?_⟩
    · -- Move up: `σ i` bids `b (σ r)` and takes slot `r < i`.
      exact (hdev (heq.nonneg _) (hστ i) (hτ i)
        (fun p hp => hσ.antitone ((Fin.succAbove_of_castSucc_lt _ _ (hp.trans hri)).trans_le hp.le))
        (fun p hp => hσ.antitone (hp.trans (castSucc_le_succAbove i p).1))
        fun y hy hyτ => ⟨hσ.unassigned_le r y (hτσ hy hyτ),
          fun _ => hσ.unassigned_le _ y (hτσ hy hyτ)⟩).trans_eq (gspUtility_apply_slot μ v b σ i)
    · -- Move down: `σ i` bids the price of slot `r > i` and takes that slot.
      exact (hdev (gspPerClickPrice_nonneg heq.nonneg σ r) (hστ i) (hτ i)
        (fun p hp => (gspPerClickPrice_le_of_isAssortative hσ (heq.nonneg _)).trans
          (hσ.antitone ((castSucc_le_succAbove i p).2.trans (Fin.castSucc_lt_iff_succ_le.mp hp))))
        (fun p hp => bid_le_gspPerClickPrice_of_lt hσ
          ((hp.trans_lt Fin.castSucc_lt_succ).trans_eq
            (Fin.succAbove_of_le_castSucc _ _ (hir.le.trans hp)).symm))
        fun y hy hyτ => ⟨unassigned_le_gspPerClickPrice hσ r (hτσ hy hyτ),
          fun _ => hσ.unassigned_le _ y (hτσ hy hyτ)⟩).trans_eq (gspUtility_apply_slot μ v b σ i)
    · -- Drop out: `σ i` bids `0`; the highest unassigned bidder `jstar` takes the last slot.
      obtain ⟨jstar, hj, hjmax⟩ : ∃ jstar ∉ Set.range σ, ∀ y ∉ Set.range σ, b y ≤ b jstar := by
        simpa [Set.mem_range] using
          Finset.exists_max_image (Finset.univ.map σ)ᶜ b ⟨j0, by simpa [Set.mem_range] using hj0⟩
      have hjσ : jstar ≠ σ i := fun h => hj ⟨i, h.symm⟩
      have hτi (p : Fin n) : τ i p ≠ σ i := fun h => hστ i ⟨p, h⟩
      let σ' := insertEmb (Fin.last n) jstar (τ i) fun ⟨p, hp⟩ => hj ⟨_, hp⟩
      have hσ' : IsAssortative (Function.update b (σ i) 0) σ' := isAssortative_insertEmb
        (by simpa [Function.update_comp_eq_of_notMem_range _ _ (hστ i)] using hτ i)
        (fun p _ => by update_simp [hjσ, hτi p] using hσ.unassigned_le _ _ hj)
        (fun p hp => absurd hp (Fin.castSucc_lt_last p).not_ge) fun y _ hyτ => by
          rcases eq_or_ne y (σ i) with rfl | hyi
          · exact ⟨by update_simp [hjσ] using heq.nonneg jstar, fun p => by
              update_simp [hτi p] using heq.nonneg _⟩
          · exact ⟨by update_simp [hyi, hjσ] using hjmax y (hτσ hyi hyτ), fun p => by
              update_simp [hyi, hτi p] using hσ.unassigned_le _ y (hτσ hyi hyτ)⟩
      have h := heq.noDeviation (σ i) 0 le_rfl σ' hσ'
      rwa [gspUtility_of_not_mem_range μ v _ σ' (notMem_range_insertEmb.mpr ⟨hjσ.symm, hστ i⟩),
        gspUtility_apply_slot] at h
    · -- Entry: unassigned `j` bids `b (σ r)` and takes slot `r`, pushing `σ (last n)` out.
      have hle {y} (hy : y ∉ Set.range (Fin.castSuccEmb.trans σ)) (s : Fin (n + 1)) :
          b y ≤ b (σ s) := by
        rcases em (y ∈ Set.range σ) with ⟨t, rfl⟩ | hyσ
        · exact (by_contra fun ht => hy ⟨t.castPred ht, by simp⟩ : t = Fin.last n) ▸
            hσ.antitone (Fin.le_last s)
        · exact hσ.unassigned_le s y hyσ
      exact (hdev (heq.nonneg _) (τ' := Fin.castSuccEmb.trans σ) (fun ⟨p, hp⟩ => hj ⟨_, hp⟩)
        (hσ.antitone.comp_monotone Fin.strictMono_castSucc.monotone)
        (fun p hp => hσ.antitone hp.le) (fun p hp => hσ.antitone hp)
        fun y _ hy => ⟨hle hy r, fun _ => hle hy _⟩).trans_eq
        (gspUtility_of_not_mem_range μ v b σ hj)
  · -- Sufficiency (`←`): pigeonhole lower bounds on the price `x` pays after deviating.
    rintro ⟨hb0, hσ, hup, hdown, hdrop, hunass⟩
    refine ⟨hb0, hσ, fun x z hz σ' hσ' => ?_⟩
    rcases em (x ∈ Set.range σ') with ⟨s, rfl⟩ | hx'
    · rw [gspUtility_apply_slot]
      have hcap {c : ℝ} (hc : c ≤ gspPerClickPrice (Function.update b (σ' s) z) σ' s) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hc (v (σ' s))) (hμ_nonneg s)
      rcases em (σ' s ∈ Set.range σ) with ⟨t, htx⟩ | hx
      · rw [← htx, gspUtility_apply_slot, htx]
        rcases lt_trichotomy s t with hst | rfl | hts
        · exact (hcap (le_gspPerClickPrice_update_of_forall_ne hσ hσ' rfl fun r hr h =>
            (σ.injective (h.trans htx.symm) ▸ hr).not_gt hst)).trans (htx ▸ hup t s hst)
        · exact hcap (gspPerClickPrice_le_update_of_le hb0 hz hσ hσ' htx rfl le_rfl)
        · exact (hcap (gspPerClickPrice_le_update_of_le hb0 hz hσ hσ' htx rfl hts.le)).trans
            (htx ▸ hdown t s hts)
      · rw [gspUtility_of_not_mem_range μ v b σ hx]
        exact (hcap (le_gspPerClickPrice_update_of_forall_ne hσ hσ' rfl fun r _ h =>
          hx ⟨r, h⟩)).trans (hunass _ hx s)
    · rw [gspUtility_of_not_mem_range μ v _ σ' hx']
      rcases em (x ∈ Set.range σ) with ⟨t, rfl⟩ | hx
      · rw [gspUtility_apply_slot]
        exact hdrop t (not_forall.mp fun h => hx'
          (((Fintype.bijective_iff_injective_and_card σ').mpr
            ⟨σ'.injective, Fintype.card_of_bijective ⟨σ.injective, h⟩⟩).2 (σ t)))
      · rw [gspUtility_of_not_mem_range μ v b σ hx]

/-- **Locally envy-free strengthens Nash (unit-weight)** ([LahaiePennockSaberiVohra2007], §28.3.2
& Exercise 28.4(a), p. 715): under strictly decreasing positive CTRs `μ`, any nonnegative
assortative bid profile whose GSP slot payments are locally envy-free is a tie-robust
full-information GSP Nash equilibrium. Strictness cannot be weakened to `Antitone μ`: across
equal CTRs local envy-freeness does not order the values, so its adjacent-slot conditions need not
rule out a profitable move up several slots. -/
theorem isGSPEquilibrium_of_isLocallyEnvyFree {μ : Fin k → ℝ} (hμ : StrictAnti μ)
    (hμ_pos : ∀ i, 0 < μ i) {v b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) {σ : Fin k ↪ ι}
    (hσ : IsAssortative b σ) (hlef : IsLocallyEnvyFree μ v σ (gspSlotPrice μ b σ)) :
    IsGSPEquilibrium μ v b σ := by
  rw [isGSPEquilibrium_iff fun i => (hμ_pos i).le]
  -- Each slot pays at most its own bid: `μ r * gspPerClickPrice b σ r ≤ μ r * b (σ r)`.
  have hpay (r : Fin k) := mul_le_mul_of_nonneg_left
    (gspPerClickPrice_le_of_isAssortative hσ (hb (σ r))) (hμ_pos r).le
  have hp (r : Fin k) : gspSlotPrice μ b σ r = μ r * gspPerClickPrice b σ r := rfl
  refine ⟨hb, hσ, fun i r _ => ?_, fun i r _ => ?_, fun i _ => ?_, fun j hj r => ?_⟩
  · linarith [hlef.noEnvy hμ hμ_pos i r, hpay r, hp i, hp r]
  · linarith [hlef.noEnvy hμ hμ_pos i r, hp i, hp r]
  · linarith [hlef.utility_nonneg hμ hμ_pos i, hp i]
  · linarith [hlef.unassigned_noEnvy_slot hμ hμ_pos hj r, hpay r, hp r]

end Characterization

/-- Explicit equilibrium bid profile implementing `minEnvyFreePrice μ v σ`
([LahaiePennockSaberiVohra2007], §28.3.2, proof of Theorem 28.2, p. 706):
* slot `0` bids its value `v (σ 0)`;
* slot `i` (`i ≥ 1`) bids `minEnvyFreePrice μ v σ (i - 1) / μ (i - 1)`;
* every unassigned bidder `j ∉ Set.range σ` bids its value `v j`. -/
@[expose] noncomputable def minEnvyFreeBid [Fintype ι] [DecidableEq ι]
    (μ : Fin k → ℝ) (v : ι → ℝ) (σ : Fin k ↪ ι) (j : ι) : ℝ :=
  Function.extend σ
    (fun i => if hi : 0 < i.val then
      minEnvyFreePrice μ v σ ⟨i.val - 1, by omega⟩ / μ ⟨i.val - 1, by omega⟩
    else v (σ i))
    v j

/-- The top-slot bidder bids its true value `v (σ 0)` under `minEnvyFreeBid`. -/
theorem minEnvyFreeBid_slot_zero [Fintype ι] [DecidableEq ι] (μ : Fin k → ℝ) (v : ι → ℝ)
    (σ : Fin k ↪ ι) (hk : 0 < k) :
    minEnvyFreeBid μ v σ (σ ⟨0, hk⟩) = v (σ ⟨0, hk⟩) := by
  simp only [minEnvyFreeBid, σ.injective.extend_apply, lt_self_iff_false, ↓reduceDIte]

/-- Under `minEnvyFreeBid`, the bidder in slot `i + 1` bids the per-click price
`minEnvyFreePrice μ v σ i / μ i` of slot `i`. -/
theorem minEnvyFreeBid_slot_succ [Fintype ι] [DecidableEq ι] (μ : Fin k → ℝ) (v : ι → ℝ)
    (σ : Fin k ↪ ι) (i : ℕ) (hi : i + 1 < k) :
    minEnvyFreeBid μ v σ (σ ⟨i + 1, hi⟩) =
      minEnvyFreePrice μ v σ ⟨i, by omega⟩ / μ ⟨i, by omega⟩ := by
  simp only [minEnvyFreeBid, σ.injective.extend_apply, Nat.succ_pos', ↓reduceDIte,
    Nat.add_sub_cancel]

/-- Under `minEnvyFreeBid`, every unassigned bidder bids its true value `v j`. -/
theorem minEnvyFreeBid_of_not_mem_range [Fintype ι] [DecidableEq ι] (μ : Fin k → ℝ) (v : ι → ℝ)
    (σ : Fin k ↪ ι) {j : ι} (hj : j ∉ Set.range σ) :
    minEnvyFreeBid μ v σ j = v j :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hj ⟨i, hi⟩

/-- On the bid profile `minEnvyFreeBid μ v σ`, the GSP per-click price at slot `i` is
`minEnvyFreePrice μ v σ i / μ i`. -/
theorem gspPerClickPrice_minEnvyFreeBid [Fintype ι] [DecidableEq ι] {μ : Fin k → ℝ} {v : ι → ℝ}
    {σ : Fin k ↪ ι} (hμ_pos : ∀ i, 0 < μ i) (i : Fin k) :
    gspPerClickPrice (minEnvyFreeBid μ v σ) σ i = minEnvyFreePrice μ v σ i / μ i := by
  simp only [gspPerClickPrice, nextSlotValue]
  split_ifs with hlt
  · exact minEnvyFreeBid_slot_succ μ v σ i.val hlt
  · have heq : i = ⟨k - 1, by omega⟩ := Fin.ext (show i.val = k - 1 by omega)
    rw [heq, minEnvyFreePrice_last μ v σ (Fin.pos i),
      maxUnassignedValue_congr fun j hj => minEnvyFreeBid_of_not_mem_range μ v σ hj,
      mul_div_cancel_left₀ _ (hμ_pos ⟨k - 1, by omega⟩).ne']

/-- Under `minEnvyFreeBid`, the total expected GSP slot payment equals `minEnvyFreePrice`. -/
theorem gspSlotPrice_minEnvyFreeBid [Fintype ι] [DecidableEq ι] {μ : Fin k → ℝ} {v : ι → ℝ}
    {σ : Fin k ↪ ι} (hμ_pos : ∀ i, 0 < μ i) :
    gspSlotPrice μ (minEnvyFreeBid μ v σ) σ = minEnvyFreePrice μ v σ := funext fun i => by
  rw [gspSlotPrice, gspPerClickPrice_minEnvyFreeBid hμ_pos i,
    mul_div_cancel₀ _ (ne_of_gt (hμ_pos i))]

private theorem price_div_ctr_antitone {μ : Fin k → ℝ} {v : ι → ℝ} {σ : Fin k ↪ ι}
    {p : Fin k → ℝ} (hlef : IsLocallyEnvyFree μ v σ p) (hμ : StrictAnti μ)
    (hμ_pos : ∀ i, 0 < μ i) (i : ℕ) (hi : i + 1 < k) :
    p ⟨i + 1, hi⟩ / μ ⟨i + 1, hi⟩ ≤ p ⟨i, by omega⟩ / μ ⟨i, by omega⟩ := by
  have hμlt : μ ⟨i + 1, hi⟩ < μ ⟨i, by omega⟩ := hμ (by simp [Fin.lt_def])
  rw [div_le_div_iff₀ (hμ_pos _) (hμ_pos _)]
  nlinarith [hlef.noEnvyAbove i hi, hlef.utility_nonneg hμ hμ_pos ⟨i + 1, hi⟩,
    hμ_pos ⟨i, by omega⟩, hμ_pos ⟨i + 1, hi⟩]

private theorem isAssortative_minEnvyFreeBid [Fintype ι] [DecidableEq ι] {μ : Fin k → ℝ}
    {v : ι → ℝ} {σ : Fin k ↪ ι} (hσ : IsAssortative v σ) (hμ : StrictAnti μ)
    (hμ_pos : ∀ i, 0 < μ i) (hv : ∀ j, 0 ≤ v j) :
    IsAssortative (minEnvyFreeBid μ v σ) σ := by
  have hlef : IsLocallyEnvyFree μ v σ (minEnvyFreePrice μ v σ) :=
    isLocallyEnvyFree_minEnvyFreePrice hσ hμ.antitone (fun i => (hμ_pos i).le) hv
  have hanti : Antitone (minEnvyFreeBid μ v σ ∘ σ) := by
    cases k with
    | zero => exact fun a => a.elim0
    | succ k =>
      refine Fin.antitone_iff_succ_le.mpr ?_
      rintro ⟨_ | m, hi⟩
      · rw [Function.comp_apply, Function.comp_apply, Fin.succ_mk, Fin.castSucc_mk,
          minEnvyFreeBid_slot_succ μ v σ 0, minEnvyFreeBid_slot_zero μ v σ,
          div_le_iff₀ (hμ_pos _)]
        linarith [hlef.utility_nonneg hμ hμ_pos ⟨0, Nat.lt_succ_of_lt hi⟩]
      · rw [Function.comp_apply, Function.comp_apply, Fin.succ_mk, Fin.castSucc_mk,
          minEnvyFreeBid_slot_succ μ v σ (m + 1), minEnvyFreeBid_slot_succ μ v σ m]
        exact price_div_ctr_antitone hlef hμ hμ_pos m _
  refine ⟨hanti, fun i j hj => ?_⟩
  rw [minEnvyFreeBid_of_not_mem_range μ v σ hj]
  rcases k with _ | _ | k
  · exact i.elim0
  · simpa only [Fin.eq_zero i, show (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ from rfl,
      minEnvyFreeBid_slot_zero μ v σ Nat.zero_lt_one] using hσ.unassigned_le 0 j hj
  · have hlast : v j ≤ minEnvyFreeBid μ v σ (σ (Fin.last (k + 1))) := by
      rw [show Fin.last (k + 1) = ⟨k + 1, Nat.lt_succ_self _⟩ from rfl,
        minEnvyFreeBid_slot_succ μ v σ k (Nat.lt_succ_self _)]
      refine (?_ : v j ≤ _).trans (price_div_ctr_antitone hlef hμ hμ_pos k (Nat.lt_succ_self _))
      have hplast : minEnvyFreePrice μ v σ ⟨k + 1, Nat.lt_succ_self _⟩ =
          μ ⟨k + 1, Nat.lt_succ_self _⟩ * maxUnassignedValue v σ :=
        minEnvyFreePrice_last μ v σ (Nat.succ_pos (k + 1))
      rw [hplast, mul_div_cancel_left₀ _ (hμ_pos _).ne']
      exact le_maxUnassignedValue v σ hj
    exact hlast.trans (hanti (Fin.le_last i))

/-- For any assortative assignment `σ`, the bid profile `minEnvyFreeBid μ v σ` together with `σ`
is a tie-robust full-information Nash equilibrium of the unit-weight GSP auction. -/
theorem isGSPEquilibrium_minEnvyFreeBid [Fintype ι] [DecidableEq ι] {μ : Fin k → ℝ} {v : ι → ℝ}
    {σ : Fin k ↪ ι} (hσ : IsAssortative v σ) (hμ : StrictAnti μ) (hμ_pos : ∀ i, 0 < μ i)
    (hv : ∀ j, 0 ≤ v j) :
    IsGSPEquilibrium μ v (minEnvyFreeBid μ v σ) σ := by
  have hb_nonneg (j : ι) : 0 ≤ minEnvyFreeBid μ v σ j := by
    rw [minEnvyFreeBid, Function.extend_def]
    split_ifs <;> first
      | exact div_nonneg (minEnvyFreePrice_nonneg hμ.antitone (fun i => (hμ_pos i).le) hv σ _)
          (hμ_pos _).le
      | exact hv _
  have hprice := gspSlotPrice_minEnvyFreeBid (v := v) (σ := σ) hμ_pos
  exact isGSPEquilibrium_of_isLocallyEnvyFree hμ hμ_pos hb_nonneg
    (isAssortative_minEnvyFreeBid hσ hμ hμ_pos hv)
    (hprice.symm ▸ isLocallyEnvyFree_minEnvyFreePrice hσ hμ.antitone (fun i => (hμ_pos i).le) hv)

/-- **Theorem 28.2** ([LahaiePennockSaberiVohra2007], §28.3.2, pp. 706–707): under strictly
decreasing positive click-through rates `μ` and nonnegative bidder values `v` with at least `k`
bidders, the unit-weight GSP auction admits a tie-robust full-information Nash equilibrium `(b, σ)`
whose allocation `σ` is optimal and locally envy-free at the auction's actual slot payments
`gspSlotPrice μ b σ`, which coincide with the minimal nonnegative locally envy-free (Vickrey)
prices `minEnvyFreePrice μ v σ`.

*Scope*: bidder-independent CTRs `αᵢⱼ = μᵢ`, unit weights `wⱼ = 1`, all `k` slots filled
(`k ≤ Fintype.card ι`), nonnegative bids/values, and tie-robust Nash equilibrium
(`IsGSPEquilibrium`, quantifying over all consistent tie-breaking outcomes `σ'` after every
deviation `z ≥ 0`). -/
theorem exists_isGSPEquilibrium_locallyEnvyFree [Fintype ι] [DecidableEq ι]
    {μ : Fin k → ℝ} {v : ι → ℝ} (hμ : StrictAnti μ) (hμ_pos : ∀ i, 0 < μ i)
    (hv : ∀ j, 0 ≤ v j) (hk : k ≤ Fintype.card ι) :
    ∃ (b : ι → ℝ) (σ : Fin k ↪ ι),
      IsGSPEquilibrium μ v b σ ∧
      IsOptimal μ v σ ∧
      IsLocallyEnvyFree μ v σ (gspSlotPrice μ b σ) ∧
      gspSlotPrice μ b σ = minEnvyFreePrice μ v σ := by
  obtain ⟨σ, hσ⟩ := exists_isAssortative v hk
  have hprice := gspSlotPrice_minEnvyFreeBid (v := v) (σ := σ) hμ_pos
  exact ⟨minEnvyFreeBid μ v σ, σ, isGSPEquilibrium_minEnvyFreeBid hσ hμ hμ_pos hv,
    hσ.isOptimal hμ.antitone fun i => (hμ_pos i).le,
    hprice.symm ▸ isLocallyEnvyFree_minEnvyFreePrice hσ hμ.antitone (fun i => (hμ_pos i).le) hv,
    hprice⟩

end Cslib.GameTheory.SponsoredSearch
