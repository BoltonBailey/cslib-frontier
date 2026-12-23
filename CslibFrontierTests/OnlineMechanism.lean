/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Mechanism.Online.Basic
import CslibFrontier.GameTheory.Mechanism.Online.DynamicVCG
public import CslibFrontier.GameTheory.Mechanism.Online.ExpiringItems
import CslibFrontier.GameTheory.Mechanism.Online.PostedPrice
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Online mechanism design tests and boundary witnesses

Concrete non-vacuous witnesses and negative boundary cases for `Cslib.GameTheory.OnlineMechanism`:

* **`Auction 1` delayed-arrival attack** (cf. [Parkes2007], §16.1, Example 16.1, p. 412): naive
  per-period Vickrey auction fails online truthfulness when Agent 0 delays its arrival from `t = 0`
  to `t = 1`, raising utility from `1` to `2`.
* **Greedy `Auction 2` trace & late-departure attack**: checked allocations and welfare on the
  3-agent instance, plus an explicit counterexample proving `Auction 2` fails
  `IsDSICNoEarlyArrival` when late departures are allowed (`criticalValue` drops from `1` to `0`).
* **Non-monotone policies in departure and arrival dimensions**: policies monotone in value yet
  violating departure or arrival monotonicity are provably non-implementable.
* **Lemma 16.14 `IsNPT` boundary** ([Parkes2007], §16.3.1, pp. 419-420): dropping `IsNPT` breaks
  critical-payment uniqueness.
* **Dynamic Pivot 2-period Markovian private-type ice-cream witness** ([Parkes2007], §16.4.1,
  Example 16.27, p. 432; [BergemannValimaki2010], Cowles DP 1672-R §2 & §4, pp. 4-8, 15-16):
  multi-type private valuations (`{0, 5, 9}`, `{0, 4}`, `{2, 10}`),
  stochastic Markovian private-type transition, exact Bellman values (`11.5`, `10`, `11`),
  mechanism actions and marginal-externality payments (`3.5` for Agent 1, `4` when Agent 0
  overbids), truthful expected utilities (`1.5` and `0.5`), strict utility loss from private-type
  overbidding (`1 < 1.5`), underbidding (`0 < 1.5`), and arrival delay (`0 < 0.5`).
* **Posted-price & geometric threshold witnesses**: critical value formula and `2m`-competitive
  strongly truthful single-item online auction witness.
-/

namespace CslibFrontierTests.OnlineMechanism

open Cslib.GameTheory.OnlineMechanism
open Cslib.GameTheory.OnlineMechanism.DynamicVCG
open scoped ENNReal

private abbrev mkType {T : ℕ} (a d : Fin T) (had : a ≤ d) (v : ℝ) (hv : 0 ≤ v) :
    AgentType (Fin T) :=
  ⟨a, d, v, had, hv⟩

/-! ### 1. Parkes Example 16.1 (`Auction 1`) & Greedy `Auction 2` Trace + Late-Departure Attack -/

section ExpiringWitnesses

open Classical in
/-- Naive per-period Vickrey auction (`Auction 1`, [Parkes2007], §16.1, Example 16.1, p. 412):
uses greedy unit-capacity allocation, but charges each period's winner the
highest bid among other active unallocated agents in that period. -/
private noncomputable def auction1 : Mechanism (Fin 3) (Fin 2) where
  policy := greedyPolicy (fun _ => 1)
  payment θ i :=
    match (greedyPolicy (fun _ => 1)).alloc θ i with
    | none => 0
    | some t =>
      let others : Finset (Fin 3) :=
        Finset.univ.filter fun j =>
          j ≠ i ∧ (θ j).InWindow t ∧
            ∀ s : Fin 2, s < t → (greedyPolicy (fun _ => 1)).alloc θ j ≠ some s
      if h : others.Nonempty then others.sup' h fun j => (θ j).value else 0

/-- Helper: in `Fin 2`, if `(greedyPolicy (fun _ => 1)).alloc θ i = some 0`, no other agent wins
at period `0`. -/
private lemma other_ne_some_zero {θ : Fin 3 → AgentType (Fin 2)} {i j : Fin 3} (hne : j ≠ i)
    (hi : (greedyPolicy (fun _ => 1)).alloc θ i = some 0) :
    (greedyPolicy (fun _ => 1)).alloc θ j ≠ some 0 := by
  intro hj
  have hle :
      (Finset.univ.filter fun x => (greedyPolicy (fun _ => 1)).alloc θ x = some 0).card ≤ 1 :=
    (greedyPolicy_isExpiringFeasible (ι := Fin 3) (T := 2) (fun _ => 1) θ).2 0
  have hsub : ({i, j} : Finset (Fin 3)) ⊆
      Finset.univ.filter fun x => (greedyPolicy (fun _ => 1)).alloc θ x = some 0 := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne.symm] at hcard
  omega

/-- Helper: if agent `i` has window `[0, 0]` and does not win `0`, it gets `none`. -/
private lemma none_of_window_zero {θ : Fin 3 → AgentType (Fin 2)} {i : Fin 3}
    (hd : (θ i).departure = 0)
    (h0 : (greedyPolicy (fun _ => 1)).alloc θ i ≠ some 0) :
    (greedyPolicy (fun _ => 1)).alloc θ i = none := by
  cases h : (greedyPolicy (fun _ => 1)).alloc θ i with
  | none => rfl
  | some t =>
    have ht0 : t = 0 := le_antisymm
      (hd ▸ ((greedyPolicy (fun _ => 1)).alloc_in_window θ i t h).2) (Fin.zero_le t)
    exact absurd (ht0 ▸ h) h0

/-- Checked 3-agent trace of `greedyPolicy` and delayed-arrival attack on `auction1` (cf.
[Parkes2007], §16.1, Example 16.1, p. 412 and §16.3.2, Example 16.16, p. 422, which use buyers
`(1, 2, 100)`, `(1, 2, 80)`, `(2, 2, 60)` where greedy attains optimal welfare `180`; here we test
a smaller suboptimal-greedy instance): on Agent 0 `(0, 1, 5)`, Agent 1 `(0, 0, 4)`, Agent 2
`(1, 1, 3)`, greedy allocates Agent 0 at `0`, leaves Agent 1 unallocated, and allocates Agent 2 at
`1` (welfare `8`, while offline optimal welfare is `9 ≤ 2 * 8`). Under naive per-period Vickrey
(`auction1`), Agent 0's truthful utility is `1`, whereas delaying arrival to `(1, 1, 5)` raises
Agent 0's utility to `2`, proving `¬ auction1.IsDSIC`. -/
theorem auction1_not_isDSIC_and_greedy_trace :
    let h01 : (0 : Fin 2) ≤ 1 := by decide
    let θ_true : Fin 3 → AgentType (Fin 2) :=
      ![mkType 0 1 h01 5 (by norm_num), mkType 0 0 le_rfl 4 (by norm_num),
        mkType 1 1 le_rfl 3 (by norm_num)]
    let θ_delay : Fin 3 → AgentType (Fin 2) :=
      ![mkType 1 1 le_rfl 5 (by norm_num), mkType 0 0 le_rfl 4 (by norm_num),
        mkType 1 1 le_rfl 3 (by norm_num)]
    (greedyPolicy (fun _ => 1)).alloc θ_true 0 = some 0 ∧
    (greedyPolicy (fun _ => 1)).alloc θ_true 1 = none ∧
    (greedyPolicy (fun _ => 1)).alloc θ_true 2 = some 1 ∧
    welfare θ_true ((greedyPolicy (fun _ => 1)).alloc θ_true) = 8 ∧
    auction1.utility 0 (θ_true 0) θ_true = 1 ∧
    auction1.utility 0 (θ_true 0) θ_delay = 2 ∧
    ¬ auction1.IsDSIC := by
  classical
  intro h01 θ_true θ_delay
  have ht0 : (greedyPolicy (fun _ => 1)).alloc θ_true 0 = some 0 := by
    rw [greedyPolicy_alloc_eq_some_iff_priority]
    refine ⟨fun s hs => absurd hs (Fin.not_lt_zero s), ⟨le_rfl, h01⟩, ?_⟩
    have hempty :
        (Finset.univ.filter fun j : Fin 3 =>
          (∀ s : Fin 2, s < 0 → (greedyPolicy (fun _ => 1)).alloc θ_true j ≠ some s) ∧
          (θ_true j).InWindow 0 ∧
          ((θ_true 0).value < (θ_true j).value ∨
            ((θ_true 0).value = (θ_true j).value ∧ j < 0))) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      fin_cases j <;> simp [θ_true, AgentType.InWindow]
      norm_num
    rw [hempty]; decide
  have ht1 : (greedyPolicy (fun _ => 1)).alloc θ_true 1 = none :=
    none_of_window_zero rfl (other_ne_some_zero (by decide) ht0)
  have ht2_ne0 : (greedyPolicy (fun _ => 1)).alloc θ_true 2 ≠ some 0 :=
    other_ne_some_zero (by decide) ht0
  have ht2 : (greedyPolicy (fun _ => 1)).alloc θ_true 2 = some 1 := by
    rw [greedyPolicy_alloc_eq_some_iff_priority]
    refine ⟨fun s hs => ?_, ⟨le_rfl, le_rfl⟩, ?_⟩
    · have hs0 : s = 0 := Fin.ext (by omega)
      exact hs0 ▸ ht2_ne0
    · have hempty :
          (Finset.univ.filter fun j : Fin 3 =>
            (∀ s : Fin 2, s < 1 → (greedyPolicy (fun _ => 1)).alloc θ_true j ≠ some s) ∧
            (θ_true j).InWindow 1 ∧
            ((θ_true 2).value < (θ_true j).value ∨
              ((θ_true 2).value = (θ_true j).value ∧ j < 2))) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        fin_cases j
        · exact fun h => h.1 0 (by decide) ht0
        · simp [θ_true, AgentType.InWindow]
        · simp [θ_true]
      rw [hempty]; decide
  have hw_true : welfare θ_true ((greedyPolicy (fun _ => 1)).alloc θ_true) = 8 := by
    simp only [welfare, Fin.sum_univ_three, ht0, ht1, ht2, AgentType.realizedValue_none]
    rw [AgentType.realizedValue_some_of_inWindow (show (θ_true 0).InWindow 0 from ⟨le_rfl, h01⟩),
      AgentType.realizedValue_some_of_inWindow (show (θ_true 2).InWindow 1 from ⟨le_rfl, le_rfl⟩)]
    simp only [θ_true, Matrix.cons_val_zero, Matrix.cons_val]
    norm_num
  have hd1 : (greedyPolicy (fun _ => 1)).alloc θ_delay 1 = some 0 := by
    rw [greedyPolicy_alloc_eq_some_iff_priority]
    refine ⟨fun s hs => absurd hs (Fin.not_lt_zero s), ⟨le_rfl, le_rfl⟩, ?_⟩
    have hempty :
        (Finset.univ.filter fun j : Fin 3 =>
          (∀ s : Fin 2, s < 0 → (greedyPolicy (fun _ => 1)).alloc θ_delay j ≠ some s) ∧
          (θ_delay j).InWindow 0 ∧
          ((θ_delay 1).value < (θ_delay j).value ∨
            ((θ_delay 1).value = (θ_delay j).value ∧ j < 1))) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      fin_cases j <;> simp [θ_delay, AgentType.InWindow]
    rw [hempty]; decide
  have hd0_ne0 : (greedyPolicy (fun _ => 1)).alloc θ_delay 0 ≠ some 0 :=
    other_ne_some_zero (by decide) hd1
  have hd0 : (greedyPolicy (fun _ => 1)).alloc θ_delay 0 = some 1 := by
    rw [greedyPolicy_alloc_eq_some_iff_priority]
    refine ⟨fun s hs => ?_, ⟨le_rfl, le_rfl⟩, ?_⟩
    · have hs0 : s = 0 := Fin.ext (by omega)
      exact hs0 ▸ hd0_ne0
    · have hempty :
          (Finset.univ.filter fun j : Fin 3 =>
            (∀ s : Fin 2, s < 1 → (greedyPolicy (fun _ => 1)).alloc θ_delay j ≠ some s) ∧
            (θ_delay j).InWindow 1 ∧
            ((θ_delay 0).value < (θ_delay j).value ∨
              ((θ_delay 0).value = (θ_delay j).value ∧ j < 0))) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        fin_cases j
        · simp [θ_delay]
        · simp [θ_delay, AgentType.InWindow]
        · simp [θ_delay]
          norm_num
      rw [hempty]; decide
  have hu_true : auction1.utility 0 (θ_true 0) θ_true = 1 := by
    simp only [Mechanism.utility, auction1, ht0,
      AgentType.realizedValue_some_of_inWindow (show (θ_true 0).InWindow 0 from ⟨le_rfl, h01⟩)]
    have hoth :
        (Finset.univ.filter fun j : Fin 3 =>
          j ≠ 0 ∧ (θ_true j).InWindow 0 ∧
            ∀ s : Fin 2, s < 0 → (greedyPolicy (fun _ => 1)).alloc θ_true j ≠ some s) = {1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases j <;> simp [θ_true, AgentType.InWindow]
    simp only [hoth, Finset.singleton_nonempty, ↓reduceDIte, Finset.sup'_singleton, θ_true,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hu_delay : auction1.utility 0 (θ_true 0) θ_delay = 2 := by
    simp only [Mechanism.utility, auction1, hd0,
      AgentType.realizedValue_some_of_inWindow (show (θ_true 0).InWindow 1 from ⟨h01, le_rfl⟩)]
    have hoth :
        (Finset.univ.filter fun j : Fin 3 =>
          j ≠ 0 ∧ (θ_delay j).InWindow 1 ∧
            ∀ s : Fin 2, s < 1 → (greedyPolicy (fun _ => 1)).alloc θ_delay j ≠ some s) = {2} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      match j with
      | 0 => simp
      | 1 => simp [θ_delay, AgentType.InWindow]
      | 2 =>
        have h2w : (θ_delay 2).InWindow 1 := ⟨le_rfl, le_rfl⟩
        simp only [h2w, ne_eq, Fin.reduceEq, not_false_eq_true, true_and, iff_true]
        intro s hs
        have hs0 : s = 0 := Fin.ext (by omega)
        rw [hs0]
        exact other_ne_some_zero (j := 2) (by decide) hd1
    simp only [hoth, Finset.singleton_nonempty, ↓reduceDIte, Finset.sup'_singleton, θ_true, θ_delay,
      Matrix.cons_val_zero, Matrix.cons_val]
    norm_num
  have hnot_dsic : ¬ auction1.IsDSIC := by
    intro hdsic
    have hmis : (θ_true 0).IsValidMisreport (θ_delay 0) := ⟨h01, le_rfl⟩
    have hupd : Function.update θ_delay 0 (θ_true 0) = θ_true := by
      ext j; fin_cases j <;> rfl
    have hle := hdsic 0 θ_delay (θ_true 0) hmis
    rw [hupd, hu_true, hu_delay] at hle
    linarith
  exact ⟨ht0, ht1, ht2, hw_true, hu_true, hu_delay, hnot_dsic⟩

/-- Late-departure attack on Greedy `Auction 2`: under no-early-arrival and no-late-departure,
`greedyMechanism (fun _ => 1)` is `IsDSIC`, `IsIR`, `IsNPT`, `IsLoserZero`, and `2`-competitive.
However, when *late-departure* misreports are permitted, Agent 1 with true type `(0, 0, 2)` facing
Agent 0 `(0, 0, 1)` and Agent 2 `(1, 1, 0)` raises its utility from `1` to `2` by misreporting
`(0, 1, 2)` (winning at `t = 0` while dropping its critical value from `1` to `0`), proving
`¬ (greedyMechanism (fun _ => 1)).IsDSICNoEarlyArrival`. -/
public theorem greedyMechanism_late_departure_attack :
    (greedyMechanism (ι := Fin 3) (T := 2) (fun _ => 1)).IsDSIC ∧
    ¬ (greedyMechanism (ι := Fin 3) (T := 2) (fun _ => 1)).IsDSICNoEarlyArrival := by
  classical
  refine ⟨greedyMechanism_isDSIC (fun _ => 1), fun hnea => ?_⟩
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  let θ_true : Fin 3 → AgentType (Fin 2) :=
    ![mkType 0 0 le_rfl 1 (by norm_num), mkType 0 0 le_rfl 2 (by norm_num),
      mkType 1 1 le_rfl 0 le_rfl]
  let θ_late : Fin 3 → AgentType (Fin 2) :=
    ![mkType 0 0 le_rfl 1 (by norm_num), mkType 0 1 h01 2 (by norm_num),
      mkType 1 1 le_rfl 0 le_rfl]
  have hupd : Function.update θ_late 1 (θ_true 1) = θ_true := by
    ext j; fin_cases j <;> rfl
  have h1_wins_at_0 : ∀ (d : Fin 2) (hd : (0 : Fin 2) ≤ d) (r : ℝ) (hr : 0 ≤ r), 1 < r →
      (greedyPolicy (fun _ => 1)).alloc
        (Function.update θ_late 1 (mkType 0 d hd r hr)) 1 = some 0 := by
    intro d hd r hr hr1
    set θ' := Function.update θ_late 1 (mkType 0 d hd r hr)
    have h0' : θ' 0 = mkType 0 0 le_rfl 1 (by norm_num) := rfl
    have h1' : θ' 1 = mkType 0 d hd r hr := Function.update_self 1 _ θ_late
    have h2' : θ' 2 = mkType 1 1 le_rfl 0 le_rfl := rfl
    rw [greedyPolicy_alloc_eq_some_iff_priority]
    refine ⟨fun s hs => absurd hs (Fin.not_lt_zero s), by rw [h1']; exact ⟨le_rfl, hd⟩, ?_⟩
    have hempty :
        (Finset.univ.filter fun j : Fin 3 =>
          (∀ s : Fin 2, s < 0 → (greedyPolicy (fun _ => 1)).alloc θ' j ≠ some s) ∧
          (θ' j).InWindow 0 ∧
          ((θ' 1).value < (θ' j).value ∨ ((θ' 1).value = (θ' j).value ∧ j < 1))) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      match j with
      | 0 =>
        rintro ⟨_, _, h | ⟨heq, _⟩⟩
        · rw [h0', h1'] at h; dsimp at h; linarith
        · rw [h0', h1'] at heq; dsimp at heq; linarith
      | 1 =>
        rintro ⟨_, _, h | ⟨_, hlt⟩⟩
        · exact lt_irrefl _ h
        · exact lt_irrefl _ hlt
      | 2 =>
        rintro ⟨_, hw, _⟩
        rw [h2'] at hw; exact absurd hw.1 (by decide)
    rw [hempty]; decide
  have htrue_win : (greedyPolicy (fun _ => 1)).alloc θ_true 1 = some 0 := by
    have hupd' : Function.update θ_late 1 (mkType 0 0 le_rfl 2 (by norm_num)) = θ_true := by
      ext j; match j with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [← hupd']
    exact h1_wins_at_0 0 le_rfl 2 (by norm_num) (by norm_num)
  have hlate_win : (greedyPolicy (fun _ => 1)).alloc θ_late 1 = some 0 := by
    have heq : Function.update θ_late 1 (mkType 0 1 h01 2 (by norm_num)) = θ_late := by
      ext j; match j with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [← heq]
    exact h1_wins_at_0 1 h01 2 (by norm_num) (by norm_num)
  have hcv00 :
      (greedyPolicy (fun _ => 1)).criticalValue θ_late 1 0 0 le_rfl = ENNReal.ofReal 1 := by
    apply Policy.criticalValue_eq_of_threshold (by norm_num)
    · intro r hr hr1
      rw [h1_wins_at_0 0 le_rfl r hr hr1]; rfl
    · intro r hr hwin
      by_contra hlt
      push Not at hlt
      set θ' := Function.update θ_late 1 (mkType 0 0 le_rfl r hr)
      have h0' : θ' 0 = mkType 0 0 le_rfl 1 (by norm_num) := rfl
      have h1' : θ' 1 = mkType 0 0 le_rfl r hr := Function.update_self 1 _ θ_late
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hwin
      have ht0 : t = 0 := le_antisymm
        (by
          have := ((greedyPolicy (fun _ => 1)).alloc_in_window θ' 1 t ht).2
          rw [h1'] at this; exact this)
        (Fin.zero_le t)
      rw [ht0, greedyPolicy_alloc_eq_some_iff_priority] at ht
      have h0mem :
          (0 : Fin 3) ∈ Finset.univ.filter fun j : Fin 3 =>
            (∀ s : Fin 2, s < 0 → (greedyPolicy (fun _ => 1)).alloc θ' j ≠ some s) ∧
            (θ' j).InWindow 0 ∧
            ((θ' 1).value < (θ' j).value ∨ ((θ' 1).value = (θ' j).value ∧ j < 1)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ 0, fun s hs => absurd hs (Fin.not_lt_zero s),
          by rw [h0']; exact ⟨le_rfl, le_rfl⟩, Or.inl (by rw [h0', h1']; exact hlt)⟩
      have hcard := Finset.one_le_card.mpr ⟨0, h0mem⟩
      have hlt1 : _ < 1 := ht.2.2
      omega
  have hcv01 :
      (greedyPolicy (fun _ => 1)).criticalValue θ_late 1 0 1 h01 = ENNReal.ofReal 0 := by
    apply Policy.criticalValue_eq_of_threshold le_rfl
    · intro r hr hrpos
      set θ' := Function.update θ_late 1 (mkType 0 1 h01 r hr)
      have h0' : θ' 0 = mkType 0 0 le_rfl 1 (by norm_num) := rfl
      have h1' : θ' 1 = mkType 0 1 h01 r hr := Function.update_self 1 _ θ_late
      have h2' : θ' 2 = mkType 1 1 le_rfl 0 le_rfl := rfl
      by_cases h10 : (greedyPolicy (fun _ => 1)).alloc θ' 1 = some 0
      · rw [h10]; rfl
      · have h11 : (greedyPolicy (fun _ => 1)).alloc θ' 1 = some 1 := by
          rw [greedyPolicy_alloc_eq_some_iff_priority]
          refine ⟨fun s hs => ?_, by rw [h1']; exact ⟨h01, le_rfl⟩, ?_⟩
          · have hs0 : s = 0 := Fin.ext (by omega)
            exact hs0 ▸ h10
          · have hempty :
                (Finset.univ.filter fun j : Fin 3 =>
                  (∀ s : Fin 2, s < 1 → (greedyPolicy (fun _ => 1)).alloc θ' j ≠ some s) ∧
                  (θ' j).InWindow 1 ∧
                  ((θ' 1).value < (θ' j).value ∨ ((θ' 1).value = (θ' j).value ∧ j < 1))) = ∅ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              match j with
              | 0 =>
                rintro ⟨_, hw, _⟩
                rw [h0'] at hw; exact absurd hw.2 (by decide)
              | 1 =>
                rintro ⟨_, _, h | ⟨_, hlt⟩⟩
                · exact lt_irrefl _ h
                · exact lt_irrefl _ hlt
              | 2 =>
                rintro ⟨_, _, h | ⟨heq, _⟩⟩
                · rw [h1', h2'] at h; dsimp at h; linarith
                · rw [h1', h2'] at heq; dsimp at heq; linarith
            rw [hempty]; decide
        rw [h11]; rfl
    · intro r hr _; exact hr
  have hds := hnea 1 θ_late (θ_true 1) (by simp [AgentType.NoEarlyArrival, θ_true, θ_late])
  rw [hupd] at hds
  have hu_late : (greedyMechanism (fun _ => 1)).utility 1 (θ_true 1) θ_late = 2 := by
    simp only [Mechanism.utility, greedyMechanism, Policy.criticalMechanism, Policy.criticalPayment,
      hlate_win, AgentType.realizedValue_some_of_inWindow
        (show (θ_true 1).InWindow 0 from ⟨le_rfl, le_rfl⟩),
      Option.isSome_some, ↓reduceIte]
    change (2 : ℝ) - ((greedyPolicy (fun _ => 1)).criticalValue θ_late 1 0 1 h01).toReal = 2
    rw [hcv01, ENNReal.ofReal_zero, ENNReal.toReal_zero, sub_zero]
  have hu_true : (greedyMechanism (fun _ => 1)).utility 1 (θ_true 1) θ_true = 1 := by
    simp only [Mechanism.utility, greedyMechanism, Policy.criticalMechanism, Policy.criticalPayment,
      htrue_win, AgentType.realizedValue_some_of_inWindow
        (show (θ_true 1).InWindow 0 from ⟨le_rfl, le_rfl⟩),
      Option.isSome_some, ↓reduceIte]
    have hcv_eq :
        (greedyPolicy (fun _ => 1)).criticalValue θ_true 1 0 0 le_rfl =
          (greedyPolicy (fun _ => 1)).criticalValue θ_late 1 0 0 le_rfl := by
      rw [← hupd, Policy.criticalValue_update]
    change (2 : ℝ) - ((greedyPolicy (fun _ => 1)).criticalValue θ_true 1 0 0 le_rfl).toReal = 1
    rw [hcv_eq, hcv00, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hu_late, hu_true] at hds
  linarith

end ExpiringWitnesses

/-! ### 2. Non-monotone policies in arrival and departure dimensions are non-implementable -/

section NonMonotoneCounterexamples

/-- A single-agent policy on `Fin 2` that allocates at `t = 0` iff the agent's reported departure
is `0`. It is monotone in value and arrival, yet fails monotonicity in the departure dimension. -/
private def impatientOnlyPolicy : Policy Unit (Fin 2) where
  alloc θ _ := if (θ ()).departure = 0 then some 0 else none
  alloc_in_window θ _ t ht := by
    split_ifs at ht with hd
    · have ht0 := Option.some.inj ht
      rw [← ht0]
      exact ⟨(θ ()).arrival_le_departure.trans (le_of_eq hd), le_of_eq hd.symm⟩

/-- `impatientOnlyPolicy` is neither online-monotone nor implementable by any DSIC, IR, NPT,
loser-zero mechanism. -/
theorem impatientOnlyPolicy_not_implementable :
    ¬ impatientOnlyPolicy.IsMonotone ∧ ¬ impatientOnlyPolicy.IsImplementable := by
  have hnot : ¬ impatientOnlyPolicy.IsMonotone := by
    intro hmono
    have h01 : (0 : Fin 2) ≤ 1 := by decide
    let θ₁ : AgentType (Fin 2) := mkType 0 0 le_rfl 1 (by norm_num)
    let θ₂ : AgentType (Fin 2) := mkType 0 1 h01 2 (by norm_num)
    have h := hmono () (fun _ => θ₁) θ₁ θ₂ le_rfl h01 (by dsimp [θ₁, θ₂]; norm_num)
      (by simp [impatientOnlyPolicy, θ₁])
    simp [impatientOnlyPolicy, θ₂] at h
  exact ⟨hnot, fun himp => hnot (Policy.isImplementable_iff_isMonotone.mp himp)⟩

/-- A single-agent policy on `Fin 2` that allocates at `t = 1` iff the agent's reported arrival
is `1`. It is monotone in value and departure, yet fails monotonicity in the arrival dimension
(rewarding delayed arrival). -/
private def lateArrivalOnlyPolicy : Policy Unit (Fin 2) where
  alloc θ _ := if (θ ()).arrival = 1 then some 1 else none
  alloc_in_window θ _ t ht := by
    split_ifs at ht with ha
    · have ht1 := Option.some.inj ht
      rw [← ht1]
      exact ⟨le_of_eq ha, (le_of_eq ha.symm).trans (θ ()).arrival_le_departure⟩

/-- `lateArrivalOnlyPolicy` is neither online-monotone nor implementable. -/
theorem lateArrivalOnlyPolicy_not_implementable :
    ¬ lateArrivalOnlyPolicy.IsMonotone ∧ ¬ lateArrivalOnlyPolicy.IsImplementable := by
  have hnot : ¬ lateArrivalOnlyPolicy.IsMonotone := by
    intro hmono
    have h01 : (0 : Fin 2) ≤ 1 := by decide
    let θ₁ : AgentType (Fin 2) := mkType 1 1 le_rfl 1 (by norm_num)
    let θ₂ : AgentType (Fin 2) := mkType 0 1 h01 2 (by norm_num)
    have h := hmono () (fun _ => θ₁) θ₁ θ₂ h01 le_rfl (by dsimp [θ₁, θ₂]; norm_num)
      (by simp [lateArrivalOnlyPolicy, θ₁])
    simp [lateArrivalOnlyPolicy, θ₂] at h
  exact ⟨hnot, fun himp => hnot (Policy.isImplementable_iff_isMonotone.mp himp)⟩

private def alwaysWinPolicy : Policy Unit (Fin 2) where
  alloc θ _ := some (θ ()).arrival
  alloc_in_window θ _ t ht := by
    have ht' := Option.some.inj ht
    rw [← ht']
    exact ⟨le_rfl, (θ ()).arrival_le_departure⟩

private def subsidizedAlwaysWin : Mechanism Unit (Fin 2) where
  policy := alwaysWinPolicy
  payment _ _ := -1

/-- Boundary witness for Lemma 16.14 (`payment_eq_criticalPayment`): dropping `IsNPT` breaks
uniqueness of critical payments, since `subsidizedAlwaysWin` is `IsDSIC`, `IsIR`, and `IsLoserZero`
while charging `-1 ≠ 0 = criticalPayment`. Also exercises `AgentType.isValidMisreport_refl`. -/
theorem npt_necessary_for_payment_uniqueness :
    subsidizedAlwaysWin.IsDSIC ∧ subsidizedAlwaysWin.IsIR ∧ subsidizedAlwaysWin.IsLoserZero ∧
      ¬ subsidizedAlwaysWin.IsNPT ∧
      ∃ θ, subsidizedAlwaysWin.payment θ () ≠ subsidizedAlwaysWin.policy.criticalPayment θ () := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ θ θ_true hmis
    have _ := θ_true.isValidMisreport_refl
    have hin : θ_true.InWindow (θ ()).arrival :=
      AgentType.InWindow.of_isValidMisreport hmis ⟨le_rfl, (θ ()).arrival_le_departure⟩
    simp only [Mechanism.utility, subsidizedAlwaysWin, alwaysWinPolicy, Function.update_self,
      AgentType.realizedValue_some_of_inWindow hin,
      AgentType.realizedValue_some_of_inWindow
        (show θ_true.InWindow θ_true.arrival from ⟨le_rfl, θ_true.arrival_le_departure⟩), le_rfl]
  · intro _ θ
    simp only [Mechanism.utility, subsidizedAlwaysWin, alwaysWinPolicy,
      AgentType.realizedValue_some_of_inWindow
        (show (θ ()).InWindow (θ ()).arrival from ⟨le_rfl, (θ ()).arrival_le_departure⟩)]
    linarith [(θ ()).value_nonneg]
  · intro _ θ hnone
    simp [subsidizedAlwaysWin, alwaysWinPolicy] at hnone
  · intro hnpt
    have := hnpt () (fun _ => mkType 0 0 le_rfl 0 le_rfl)
    simp [subsidizedAlwaysWin] at this
    linarith
  · refine ⟨fun _ => mkType 0 0 le_rfl 5 (by norm_num), ?_⟩
    have hcv :
        alwaysWinPolicy.criticalValue (fun _ => mkType 0 0 le_rfl 5 (by norm_num)) () 0 0 le_rfl =
          ENNReal.ofReal 0 := by
      apply Policy.criticalValue_eq_of_threshold le_rfl
      · intro r hr _
        simp [alwaysWinPolicy]
      · intro r hr _
        exact hr
    have hsome : (alwaysWinPolicy.alloc (fun _ => mkType 0 0 le_rfl 5 (by norm_num)) ()).isSome =
        true := rfl
    change (-1 : ℝ) ≠
      alwaysWinPolicy.criticalPayment (fun _ => mkType 0 0 le_rfl 5 (by norm_num)) ()
    unfold Policy.criticalPayment
    simp only [hsome, ↓reduceIte]
    change (-1 : ℝ) ≠ (alwaysWinPolicy.criticalValue _ () 0 0 le_rfl).toReal
    rw [hcv, ENNReal.ofReal_zero, ENNReal.toReal_zero]
    norm_num

end NonMonotoneCounterexamples

/-! ### 3. Dynamic Pivot 2-Period Markovian Private-Type Witness ([Parkes2007], Ex. 16.27) -/

section DynamicVCGWitness

/-- Private Markovian agent types for the 2-period ice-cream environment ([Parkes2007], §16.4.1,
Example 16.27, p. 432; [BergemannValimaki2010], Cowles DP 1672-R §2 & §4, pp. 4-8, 15-16):
* Agent `0`: persistent private valuation tier `Fin 3` (`0 ↦ 0`, `1 ↦ 5`, `2 ↦ 9`) for receiving at
  most one unit across `t ∈ {0, 1}`.
* Agent `1`: period-`0` private demand `Bool` (`false ↦ 0`, `true ↦ 4`).
* Agent `2`: period-`1` stochastic Markovian demand `Bool` (`false ↦ 2`, `true ↦ 10`), evolving
  uniformly from `t = 0` to `t = 1`. -/
private abbrev IceCreamType : Fin 3 → Type
  | 0 => Fin 3
  | 1 => Bool
  | 2 => Bool

private instance (i : Fin 3) : Fintype (IceCreamType i) :=
  match i with | 0 => inferInstance | 1 => inferInstance | 2 => inferInstance

private def agent0TierVal : Fin 3 → ℝ
  | 0 => 0
  | 1 => 5
  | 2 => 9

private def mkIceCreamProfile (θ₀ : Fin 3) (θ₁ θ₂ : Bool) : (j : Fin 3) → IceCreamType j
  | 0 => θ₀
  | 1 => θ₁
  | 2 => θ₂

/-- Public center transition tracking whether Agent `0` has already been served (`k = 1`). -/
private noncomputable def iceCreamCenterTrans (served : Bool) (k : Fin 3) : PMF Bool :=
  PMF.pure (served || decide (k = 1))

/-- Conditionally independent private type transitions: Agents `0` and `1` keep persistent types,
while Agent `2`'s period-`1` private demand is drawn uniformly over `Bool`. -/
private noncomputable def iceCreamTypeTrans :
    (i : Fin 3) → Bool → IceCreamType i → Fin 3 → PMF (IceCreamType i)
  | 0, _, θ₀, _ => PMF.pure θ₀
  | 1, _, θ₁, _ => PMF.pure θ₁
  | 2, _, _, _ => Cslib.Probability.PMF.uniformOfFintype Bool

private def iceCreamVal : (i : Fin 3) → ℕ → Bool → IceCreamType i → Fin 3 → ℝ
  | 0, 0, served, θ₀, k => if !served && k = 1 then agent0TierVal θ₀ else 0
  | 0, 1, served, θ₀, k => if !served && k = 1 then agent0TierVal θ₀ else 0
  | 1, 0, _, θ₁, k => if θ₁ && k = 2 then 4 else 0
  | 2, 1, _, θ₂, k => if k = 2 then (if θ₂ then 10 else 2) else 0
  | _, _, _, _, _ => 0

private noncomputable def iceCreamEnv : DynamicEnv (Fin 3) Bool IceCreamType (Fin 3) where
  discount := 1
  discount_nonneg := by norm_num
  centerTrans := iceCreamCenterTrans
  typeTrans := iceCreamTypeTrans
  val := iceCreamVal

@[simp] private lemma iceCreamEnv_discount : iceCreamEnv.discount = 1 := rfl
@[simp] private lemma iceCreamEnv_centerTrans : iceCreamEnv.centerTrans = iceCreamCenterTrans := rfl
@[simp] private lemma iceCreamEnv_val : iceCreamEnv.val = iceCreamVal := rfl

private lemma sum_iceCreamCenterTrans (served : Bool) (k : Fin 3) (f : Bool → ℝ) :
    ∑ s₀' : Bool, (iceCreamCenterTrans served k s₀').toReal * f s₀' =
      f (served || decide (k = 1)) :=
  Cslib.Probability.PMF.sum_pure_toReal_mul (Finset.mem_univ _) f

private lemma iceCream_profileTrans_eq (served : Bool) (θ : (j : Fin 3) → IceCreamType j)
    (k : Fin 3) :
    iceCreamEnv.profileTrans served θ k =
      (Cslib.Probability.PMF.uniformOfFintype Bool).map (mkIceCreamProfile (θ 0) (θ 1)) := by
  ext θ'
  simp only [DynamicEnv.profileTrans, iceCreamEnv, iceCreamTypeTrans,
    Cslib.Probability.PMF.pi_apply, Fin.prod_univ_three, PMF.map_apply, tsum_fintype,
    Fintype.sum_bool, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool]
  by_cases h0 : θ' 0 = θ 0 <;> by_cases h1 : θ' 1 = θ 1
  · have hmk : ∀ b : Bool, (θ' = mkIceCreamProfile (θ 0) (θ 1) b) ↔ θ' 2 = b := by
      intro b
      refine ⟨fun h => by simpa only [mkIceCreamProfile] using congrFun h 2, fun h => ?_⟩
      ext j
      match j with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h
    cases h2 : θ' 2 <;> simp [h0, h1, h2, hmk, PMF.pure_apply]
  · have hne : ∀ b : Bool, θ' ≠ mkIceCreamProfile (θ 0) (θ 1) b := fun b h =>
      h1 (by simpa only [mkIceCreamProfile] using congrFun h 1)
    simp [h0, h1, hne, PMF.pure_apply]
  · have hne : ∀ b : Bool, θ' ≠ mkIceCreamProfile (θ 0) (θ 1) b := fun b h =>
      h0 (by simpa only [mkIceCreamProfile] using congrFun h 0)
    simp [h0, hne, PMF.pure_apply]
  · have hne : ∀ b : Bool, θ' ≠ mkIceCreamProfile (θ 0) (θ 1) b := fun b h =>
      h0 (by simpa only [mkIceCreamProfile] using congrFun h 0)
    simp [h0, hne, PMF.pure_apply]

private lemma sum_iceCream_profileTrans (served : Bool) (θ : (j : Fin 3) → IceCreamType j)
    (k : Fin 3) (f : ((j : Fin 3) → IceCreamType j) → ℝ) :
    ∑ θ', (iceCreamEnv.profileTrans served θ k θ').toReal * f θ' =
      (1 / 2 : ℝ) * f (mkIceCreamProfile (θ 0) (θ 1) false) +
        (1 / 2 : ℝ) * f (mkIceCreamProfile (θ 0) (θ 1) true) := by
  rw [iceCream_profileTrans_eq, Cslib.Probability.PMF.sum_map_mul, Fintype.sum_bool]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private lemma iceCream_val_nonneg (i : Fin 3) (t : ℕ) (served : Bool) (θᵢ : IceCreamType i)
    (k : Fin 3) :
    0 ≤ iceCreamEnv.val i t served θᵢ k := by
  match i with
  | 0 =>
    have htier : 0 ≤ agent0TierVal θᵢ := by fin_cases θᵢ <;> simp [agent0TierVal]
    cases t with
    | zero => simp only [iceCreamEnv_val, iceCreamVal]; split_ifs <;> linarith
    | succ t =>
      cases t with
      | zero => simp only [iceCreamEnv_val, iceCreamVal]; split_ifs <;> linarith
      | succ _ => simp [iceCreamEnv_val, iceCreamVal]
  | 1 =>
    cases t with
    | zero => simp only [iceCreamEnv_val, iceCreamVal]; split_ifs <;> norm_num
    | succ _ => simp [iceCreamEnv_val, iceCreamVal]
  | 2 =>
    cases t with
    | zero => simp [iceCreamEnv_val, iceCreamVal]
    | succ t =>
      cases t with
      | zero => simp only [iceCreamEnv_val, iceCreamVal]; split_ifs <;> norm_num
      | succ _ => simp [iceCreamEnv_val, iceCreamVal]

/-- Checked Bellman values, Dynamic Pivot Mechanism actions, marginal-externality payments,
expected utilities, private-type misreports (`θRep₀ ≠ θ₀`), and arrival-delay witnesses on the
2-period Markovian private-type ice-cream environment ([Parkes2007], §16.4.1, Example 16.27,
p. 432; [BergemannValimaki2010], Cowles DP 1672-R §2 & §4, pp. 4-8, 15-16):
* On true profile `θ_true = (1 [val 5], true [val 4], false)`, optimal welfare is `23 / 2` (`11.5`),
  without Agent `0` is `10`, and without Agent `1` is `11`.
* Under truthful reports, `dynamicPivotMechanism` selects `k = 2` at `t = 0`, charging Agent `1`
  `7 / 2` (`3.5`, expected utility `1 / 2`) and Agent `0` `0` (expected utility `3 / 2`).
* When Agent `0` overbids its private type (`2 [val 9] ≠ 1 [val 5]`), the mechanism switches to
  `k = 1` at `t = 0` and charges Agent `0` `4`, strictly lowering Agent `0`'s expected true utility
  from `3 / 2` to `1`.
* When Agent `0` underbids its private type (`0 [val 0] ≠ 1 [val 5]`), expected utility drops to
  `0 < 3 / 2`.
* When Agent `1` delays arrival by `d = 1` period (`delayedUtility`), the mechanism serves Agent `0`
  at `t = 0` and Agent `1`'s expected utility drops from `1 / 2` to `0`. -/
theorem iceCream_dynamicPivot_witness :
    let θ_true : (j : Fin 3) → IceCreamType j := mkIceCreamProfile 1 true false
    let overbid0 : ReportStrategy (Fin 3) Bool IceCreamType (Fin 3) 0 := fun _ _ _ => 2
    let underbid0 : ReportStrategy (Fin 3) Bool IceCreamType (Fin 3) 0 := fun _ _ _ => 0
    iceCreamEnv.optimalValue 0 2 false θ_true = 23 / 2 ∧
    iceCreamEnv.optimalValueWithout 0 0 2 false (omitAgent 0 θ_true) = 10 ∧
    iceCreamEnv.optimalValueWithout 1 0 2 false (omitAgent 1 θ_true) = 11 ∧
    iceCreamEnv.dynamicPivotMechanism.action 0 1 false θ_true = 2 ∧
    iceCreamEnv.dynamicPivotMechanism.payment 0 1 false θ_true 1 = 7 / 2 ∧
    iceCreamEnv.dynamicPivotMechanism.payment 0 1 false θ_true 0 = 0 ∧
    iceCreamEnv.expectedUtility iceCreamEnv.dynamicPivotMechanism 0 truthfulProfile
      0 2 [] false θ_true = 3 / 2 ∧
    iceCreamEnv.expectedUtility iceCreamEnv.dynamicPivotMechanism 1 truthfulProfile
      0 2 [] false θ_true = 1 / 2 ∧
    iceCreamEnv.dynamicPivotMechanism.action 0 1 false (Function.update θ_true 0 2) = 1 ∧
    iceCreamEnv.dynamicPivotMechanism.payment 0 1 false (Function.update θ_true 0 2) 0 = 4 ∧
    iceCreamEnv.expectedUtility iceCreamEnv.dynamicPivotMechanism 0
      (Function.update truthfulProfile 0 overbid0) 0 2 [] false θ_true = 1 ∧
    iceCreamEnv.expectedUtility iceCreamEnv.dynamicPivotMechanism 0
      (Function.update truthfulProfile 0 underbid0) 0 2 [] false θ_true = 0 ∧
    iceCreamEnv.delayedUtility 1 (truthfulStrategy 1) 1 0 2 [] false θ_true = 0 := by
  intro θ_true overbid0 underbid0
  have hsup3 : ∀ f : Fin 3 → ℝ,
      Finset.univ.sup' Finset.univ_nonempty f = max (max (f 0) (f 1)) (f 2) := by
    intro f
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun x _ => by
        fin_cases x
        · exact le_max_of_le_left (le_max_left _ _)
        · exact le_max_of_le_left (le_max_right _ _)
        · exact le_max_right _ _
    · exact max_le (max_le (Finset.le_sup' f (Finset.mem_univ 0))
        (Finset.le_sup' f (Finset.mem_univ 1))) (Finset.le_sup' f (Finset.mem_univ 2))
  have hothers : ∀ (i : Fin 3) (t : ℕ) (s : Bool) (θ : (j : Fin 3) → IceCreamType j) (k : Fin 3),
      iceCreamEnv.othersVal i t s (omitAgent i θ) k =
        iceCreamEnv.totalVal t s θ k - iceCreamEnv.val i t s (θ i) k := by
    intro i t s θ k
    linarith [iceCreamEnv.val_add_othersVal i t s θ k]
  have h0_cases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by
    intro x
    match x with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr rfl)
  have hW1 : ∀ (s : Bool) (θ : (j : Fin 3) → IceCreamType j),
      iceCreamEnv.optimalValue 1 1 s θ =
        if θ 2 then 10 else if s then 2 else max (agent0TierVal (θ 0)) 2 := by
    intro s θ
    unfold DynamicEnv.optimalValue DynamicEnv.bellmanValue
    rw [hsup3]
    simp only [DynamicEnv.bellmanValue, mul_zero, Finset.sum_const_zero, add_zero,
      DynamicEnv.totalVal, Fin.sum_univ_three, iceCreamEnv, iceCreamVal]
    rcases h0_cases (θ 0) with h0 | h0 | h0 <;> cases s <;> cases h2 : θ 2 <;>
      simp [h0, agent0TierVal] <;> norm_num
  have hW1_no0 : ∀ (s : Bool) (θ : (j : Fin 3) → IceCreamType j),
      iceCreamEnv.optimalValueWithout 0 1 1 s (omitAgent 0 θ) = if θ 2 then 10 else 2 := by
    intro s θ
    unfold DynamicEnv.optimalValueWithout DynamicEnv.bellmanValue
    rw [hsup3]
    simp only [DynamicEnv.bellmanValue, mul_zero, Finset.sum_const_zero, add_zero, hothers]
    simp only [DynamicEnv.totalVal, Fin.sum_univ_three, iceCreamEnv, iceCreamVal]
    cases s <;> cases h2 : θ 2 <;> simp
  have hW1_no1 : ∀ (s : Bool) (θ : (j : Fin 3) → IceCreamType j),
      iceCreamEnv.optimalValueWithout 1 1 1 s (omitAgent 1 θ) =
        if θ 2 then 10 else if s then 2 else max (agent0TierVal (θ 0)) 2 := by
    intro s θ
    unfold DynamicEnv.optimalValueWithout DynamicEnv.bellmanValue
    rw [hsup3]
    simp only [DynamicEnv.bellmanValue, mul_zero, Finset.sum_const_zero, add_zero, hothers]
    simp only [DynamicEnv.totalVal, Fin.sum_univ_three, iceCreamEnv, iceCreamVal]
    rcases h0_cases (θ 0) with h0 | h0 | h0 <;> cases s <;> cases h2 : θ 2 <;>
      simp [h0, agent0TierVal] <;> norm_num
  have hQ_tot0 : ∀ (θ₀ : Fin 3) (k : Fin 3),
      iceCreamEnv.qValue iceCreamEnv.profileTrans iceCreamEnv.totalVal 0 1 false
        (mkIceCreamProfile θ₀ true false) k =
        if k = 0 then (1 / 2 : ℝ) * max (agent0TierVal θ₀) 2 + 5
        else if k = 1 then agent0TierVal θ₀ + 6
        else 4 + ((1 / 2 : ℝ) * max (agent0TierVal θ₀) 2 + 5) := by
    intro θ₀ k
    unfold DynamicEnv.qValue
    have hw_eq :
        iceCreamEnv.bellmanValue iceCreamEnv.profileTrans iceCreamEnv.totalVal =
          iceCreamEnv.optimalValue := rfl
    rw [hw_eq]
    simp only [iceCreamEnv_discount, iceCreamEnv_centerTrans, sum_iceCreamCenterTrans, one_mul,
      Bool.false_or]
    rw [sum_iceCream_profileTrans]
    simp only [hW1, mkIceCreamProfile, DynamicEnv.totalVal, Fin.sum_univ_three, iceCreamEnv_val,
      iceCreamVal]
    fin_cases θ₀ <;> fin_cases k <;> simp [agent0TierVal] <;> norm_num
  have hW0 : iceCreamEnv.optimalValue 0 2 false θ_true = 23 / 2 := by
    unfold DynamicEnv.optimalValue DynamicEnv.bellmanValue
    rw [hsup3]
    change max (max
      (iceCreamEnv.qValue iceCreamEnv.profileTrans iceCreamEnv.totalVal 0 1 false θ_true 0)
      (iceCreamEnv.qValue iceCreamEnv.profileTrans iceCreamEnv.totalVal 0 1 false θ_true 1))
      (iceCreamEnv.qValue iceCreamEnv.profileTrans iceCreamEnv.totalVal 0 1 false θ_true 2) = 23 / 2
    simp only [θ_true, hQ_tot0, agent0TierVal]
    norm_num
  have hQ_no0 : ∀ k : Fin 3,
      iceCreamEnv.qValue (iceCreamEnv.othersProfileTrans 0) (iceCreamEnv.othersVal 0)
        0 1 false (omitAgent 0 θ_true) k = if k = 2 then 10 else 6 := by
    intro k
    unfold DynamicEnv.qValue
    have hw_eq :
        iceCreamEnv.bellmanValue (iceCreamEnv.othersProfileTrans 0) (iceCreamEnv.othersVal 0) =
          iceCreamEnv.optimalValueWithout 0 := rfl
    rw [hw_eq]
    simp only [iceCreamEnv_discount, iceCreamEnv_centerTrans, sum_iceCreamCenterTrans, one_mul,
      Bool.false_or]
    rw [← iceCreamEnv.sum_profileTrans_omitAgent, sum_iceCream_profileTrans, hothers]
    simp only [hW1_no0, θ_true, mkIceCreamProfile, DynamicEnv.totalVal, Fin.sum_univ_three,
      iceCreamEnv_val, iceCreamVal]
    fin_cases k <;> simp <;> norm_num
  have hW0_no0 : iceCreamEnv.optimalValueWithout 0 0 2 false (omitAgent 0 θ_true) = 10 := by
    unfold DynamicEnv.optimalValueWithout DynamicEnv.bellmanValue
    rw [hsup3]
    change max (max
      (iceCreamEnv.qValue (iceCreamEnv.othersProfileTrans 0) (iceCreamEnv.othersVal 0)
        0 1 false (omitAgent 0 θ_true) 0)
      (iceCreamEnv.qValue (iceCreamEnv.othersProfileTrans 0) (iceCreamEnv.othersVal 0)
        0 1 false (omitAgent 0 θ_true) 1))
      (iceCreamEnv.qValue (iceCreamEnv.othersProfileTrans 0) (iceCreamEnv.othersVal 0)
        0 1 false (omitAgent 0 θ_true) 2) = 10
    simp only [hQ_no0]
    norm_num
  have hQ_no1 : ∀ k : Fin 3,
      iceCreamEnv.qValue (iceCreamEnv.othersProfileTrans 1) (iceCreamEnv.othersVal 1)
        0 1 false (omitAgent 1 θ_true) k = if k = 1 then 11 else 15 / 2 := by
    intro k
    unfold DynamicEnv.qValue
    have hw_eq :
        iceCreamEnv.bellmanValue (iceCreamEnv.othersProfileTrans 1) (iceCreamEnv.othersVal 1) =
          iceCreamEnv.optimalValueWithout 1 := rfl
    rw [hw_eq]
    simp only [iceCreamEnv_discount, iceCreamEnv_centerTrans, sum_iceCreamCenterTrans, one_mul,
      Bool.false_or]
    rw [← iceCreamEnv.sum_profileTrans_omitAgent, sum_iceCream_profileTrans, hothers]
    simp only [hW1_no1, θ_true, mkIceCreamProfile, DynamicEnv.totalVal, Fin.sum_univ_three,
      iceCreamEnv_val, iceCreamVal, agent0TierVal]
    fin_cases k <;> simp <;> norm_num
  have hW0_no1 : iceCreamEnv.optimalValueWithout 1 0 2 false (omitAgent 1 θ_true) = 11 := by
    unfold DynamicEnv.optimalValueWithout DynamicEnv.bellmanValue
    rw [hsup3]
    change max (max
      (iceCreamEnv.qValue (iceCreamEnv.othersProfileTrans 1) (iceCreamEnv.othersVal 1)
        0 1 false (omitAgent 1 θ_true) 0)
      (iceCreamEnv.qValue (iceCreamEnv.othersProfileTrans 1) (iceCreamEnv.othersVal 1)
        0 1 false (omitAgent 1 θ_true) 1))
      (iceCreamEnv.qValue (iceCreamEnv.othersProfileTrans 1) (iceCreamEnv.othersVal 1)
        0 1 false (omitAgent 1 θ_true) 2) = 11
    simp only [hQ_no1]
    norm_num
  have hact_true : iceCreamEnv.dynamicPivotMechanism.action 0 1 false θ_true = 2 := by
    simp only [DynamicEnv.dynamicPivotMechanism_action, DynamicEnv.optimalAction]
    apply iceCreamEnv.bellmanAction_eq_of_gt
    intro k hk
    fin_cases k
    · simp only [θ_true, hQ_tot0, agent0TierVal]; norm_num
    · simp only [θ_true, hQ_tot0, agent0TierVal]; norm_num
    · exact absurd rfl hk
  have hp1_true : iceCreamEnv.dynamicPivotMechanism.payment 0 1 false θ_true 1 = 7 / 2 := by
    have hact2 : iceCreamEnv.optimalAction 0 1 false θ_true = 2 := hact_true
    simp only [DynamicEnv.dynamicPivotMechanism_payment, hact2, DynamicEnv.pivotPayment, hW0_no1]
    change (11 : ℝ) -
      iceCreamEnv.qValue (iceCreamEnv.othersProfileTrans 1) (iceCreamEnv.othersVal 1)
        0 1 false (omitAgent 1 θ_true) 2 = 7 / 2
    rw [hQ_no1]
    norm_num
  have hp0_true : iceCreamEnv.dynamicPivotMechanism.payment 0 1 false θ_true 0 = 0 := by
    have hact2 : iceCreamEnv.optimalAction 0 1 false θ_true = 2 := hact_true
    simp only [DynamicEnv.dynamicPivotMechanism_payment, hact2, DynamicEnv.pivotPayment, hW0_no0]
    change (10 : ℝ) -
      iceCreamEnv.qValue (iceCreamEnv.othersProfileTrans 0) (iceCreamEnv.othersVal 0)
        0 1 false (omitAgent 0 θ_true) 2 = 0
    rw [hQ_no0]
    norm_num
  have hu0_true :
      iceCreamEnv.expectedUtility iceCreamEnv.dynamicPivotMechanism 0 truthfulProfile
        0 2 [] false θ_true = 3 / 2 := by
    rw [iceCreamEnv.expectedUtility_truthfulProfile, hW0, hW0_no0]
    norm_num
  have hu1_true :
      iceCreamEnv.expectedUtility iceCreamEnv.dynamicPivotMechanism 1 truthfulProfile
        0 2 [] false θ_true = 1 / 2 := by
    rw [iceCreamEnv.expectedUtility_truthfulProfile, hW0, hW0_no1]
    norm_num
  have hupd_mk : ∀ v : Fin 3, Function.update θ_true 0 v = mkIceCreamProfile v true false := by
    intro v
    ext j
    fin_cases j <;> rfl
  have hact_over :
      iceCreamEnv.dynamicPivotMechanism.action 0 1 false (Function.update θ_true 0 2) = 1 := by
    rw [hupd_mk 2]
    simp only [DynamicEnv.dynamicPivotMechanism_action, DynamicEnv.optimalAction]
    apply iceCreamEnv.bellmanAction_eq_of_gt
    intro k hk
    fin_cases k
    · simp only [hQ_tot0, agent0TierVal]; norm_num
    · exact absurd rfl hk
    · simp only [hQ_tot0, agent0TierVal]; norm_num
  have hp0_over :
      iceCreamEnv.dynamicPivotMechanism.payment 0 1 false (Function.update θ_true 0 2) 0 = 4 := by
    have hact1 : iceCreamEnv.optimalAction 0 1 false (Function.update θ_true 0 2) = 1 := hact_over
    simp only [DynamicEnv.dynamicPivotMechanism_payment, hact1, omitAgent_update_self,
      DynamicEnv.pivotPayment, hW0_no0]
    change (10 : ℝ) -
      iceCreamEnv.qValue (iceCreamEnv.othersProfileTrans 0) (iceCreamEnv.othersVal 0)
        0 1 false (omitAgent 0 θ_true) 1 = 4
    rw [hQ_no0]
    norm_num
  have hact_t1_served : ∀ (θ₀ : Fin 3) (b : Bool),
      iceCreamEnv.optimalAction 1 0 true (mkIceCreamProfile θ₀ true b) = 2 := by
    intro θ₀ b
    unfold DynamicEnv.optimalAction
    apply iceCreamEnv.bellmanAction_eq_of_gt
    intro k hk
    unfold DynamicEnv.qValue
    simp only [DynamicEnv.bellmanValue, mul_zero, Finset.sum_const_zero, add_zero,
      DynamicEnv.totalVal, Fin.sum_univ_three, iceCreamEnv, iceCreamVal, mkIceCreamProfile]
    fin_cases k
    · cases b <;> simp
    · cases b <;> simp
    · exact absurd rfl hk
  have hu0_over :
      iceCreamEnv.expectedUtility iceCreamEnv.dynamicPivotMechanism 0
        (Function.update truthfulProfile 0 overbid0) 0 2 [] false θ_true = 1 := by
    rw [iceCreamEnv.expectedUtility_eq_expectedWelfare_sub 0
      (Function.update truthfulProfile 0 overbid0)
      (fun j hj => Function.update_of_ne hj overbid0 truthfulProfile), hW0_no0]
    have hrep0 :
        (fun j => Function.update truthfulProfile 0 overbid0 j [] false (θ_true j)) =
          Function.update θ_true 0 2 := by
      ext j; fin_cases j <;> rfl
    have hact1 : iceCreamEnv.optimalAction 0 1 false (Function.update θ_true 0 2) = 1 := hact_over
    simp only [DynamicEnv.expectedWelfare, DynamicEnv.dynamicPivotMechanism_action, hrep0, hact1,
      iceCreamEnv_discount, iceCreamEnv_centerTrans, sum_iceCreamCenterTrans, one_mul, decide_true,
      Bool.or_true]
    rw [sum_iceCream_profileTrans]
    have hrep1 : ∀ (hist : List (HistoryStep (Fin 3) Bool IceCreamType (Fin 3))) (b : Bool),
        (fun j => Function.update truthfulProfile 0 overbid0 j hist true
          (mkIceCreamProfile (θ_true 0) (θ_true 1) b j)) =
          mkIceCreamProfile 2 true b := by
      intro hist b; ext j; fin_cases j <;> rfl
    simp only [hrep1, hact_t1_served]
    simp only [mul_zero, Finset.sum_const_zero, add_zero, DynamicEnv.totalVal,
      Fin.sum_univ_three, iceCreamEnv_val, iceCreamVal, θ_true, mkIceCreamProfile, agent0TierVal]
    norm_num
  have hact_under0 :
      iceCreamEnv.optimalAction 0 1 false (mkIceCreamProfile 0 true false) = 2 := by
    unfold DynamicEnv.optimalAction
    apply iceCreamEnv.bellmanAction_eq_of_gt
    intro k hk
    fin_cases k
    · simp only [hQ_tot0, agent0TierVal]; norm_num
    · simp only [hQ_tot0, agent0TierVal]; norm_num
    · exact absurd rfl hk
  have hact_t1_low0 : ∀ b : Bool,
      iceCreamEnv.optimalAction 1 0 false (mkIceCreamProfile 0 true b) = 2 := by
    intro b
    unfold DynamicEnv.optimalAction
    apply iceCreamEnv.bellmanAction_eq_of_gt
    intro k hk
    unfold DynamicEnv.qValue
    simp only [DynamicEnv.bellmanValue, mul_zero, Finset.sum_const_zero, add_zero,
      DynamicEnv.totalVal, Fin.sum_univ_three, iceCreamEnv_val, iceCreamVal, mkIceCreamProfile,
      agent0TierVal]
    fin_cases k
    · cases b <;> simp
    · cases b <;> simp
    · exact absurd rfl hk
  have hu0_under :
      iceCreamEnv.expectedUtility iceCreamEnv.dynamicPivotMechanism 0
        (Function.update truthfulProfile 0 underbid0) 0 2 [] false θ_true = 0 := by
    rw [iceCreamEnv.expectedUtility_eq_expectedWelfare_sub 0
      (Function.update truthfulProfile 0 underbid0)
      (fun j hj => Function.update_of_ne hj underbid0 truthfulProfile), hW0_no0]
    have hrep0 :
        (fun j => Function.update truthfulProfile 0 underbid0 j [] false (θ_true j)) =
          mkIceCreamProfile 0 true false := by
      ext j; fin_cases j <;> rfl
    simp only [DynamicEnv.expectedWelfare, DynamicEnv.dynamicPivotMechanism_action, hrep0,
      hact_under0, iceCreamEnv_discount, iceCreamEnv_centerTrans, sum_iceCreamCenterTrans, one_mul,
      Bool.false_or, show decide ((2 : Fin 3) = 1) = false from rfl]
    rw [sum_iceCream_profileTrans]
    have hrep1 : ∀ (hist : List (HistoryStep (Fin 3) Bool IceCreamType (Fin 3))) (b : Bool),
        (fun j => Function.update truthfulProfile 0 underbid0 j hist false
          (mkIceCreamProfile (θ_true 0) (θ_true 1) b j)) =
          mkIceCreamProfile 0 true b := by
      intro hist b; ext j; fin_cases j <;> rfl
    simp only [hrep1, hact_t1_low0]
    simp only [mul_zero, Finset.sum_const_zero, add_zero, DynamicEnv.totalVal,
      Fin.sum_univ_three, iceCreamEnv_val, iceCreamVal, θ_true, mkIceCreamProfile, agent0TierVal]
    norm_num
  have hact_no1 : iceCreamEnv.optimalActionWithout 1 0 1 false (omitAgent 1 θ_true) = 1 := by
    unfold DynamicEnv.optimalActionWithout
    apply iceCreamEnv.bellmanAction_eq_of_gt
    intro k hk
    fin_cases k
    · simp only [hQ_no1]; norm_num
    · exact absurd rfl hk
    · simp only [hQ_no1]; norm_num
  have hdelay1 :
      iceCreamEnv.delayedUtility 1 (truthfulStrategy 1) 1 0 2 [] false θ_true = 0 := by
    simp only [DynamicEnv.delayedUtility, hact_no1]
    have hdisc1 : iceCreamEnv.discount = 1 := rfl
    have hct : iceCreamEnv.centerTrans = iceCreamCenterTrans := rfl
    have hv1 : iceCreamEnv.val 1 0 false (θ_true 1) 1 = 0 := rfl
    rw [hv1, hdisc1, hct, one_mul, zero_add, sum_iceCreamCenterTrans]
    simp only [decide_true, Bool.or_true]
    rw [sum_iceCream_profileTrans]
    have hprof_eq : Function.update truthfulProfile 1 (truthfulStrategy 1) =
        (truthfulProfile : (j : Fin 3) → ReportStrategy (Fin 3) Bool IceCreamType (Fin 3) j) := by
      ext j; fin_cases j <;> rfl
    simp only [hprof_eq, iceCreamEnv.expectedUtility_truthfulProfile, hW1, hW1_no1,
      mkIceCreamProfile]
    norm_num
  exact ⟨hW0, hW0_no0, hW0_no1, hact_true, hp1_true, hp0_true, hu0_true, hu1_true,
    hact_over, hp0_over, hu0_over, hu0_under, hdelay1⟩

/-- Non-vacuity witness exercising periodic ex-post truthfulness, per-period NPT, periodic IR,
arrival-delay truthfulness, and zero payment along `optimalActionWithout` on `iceCreamEnv`. -/
example :
    iceCreamEnv.IsPeriodicExPostIC iceCreamEnv.dynamicPivotMechanism ∧
    iceCreamEnv.dynamicPivotMechanism.IsNPT ∧
    (∀ (i : Fin 3) (d : ℕ) (ρᵢ : ReportStrategy (Fin 3) Bool IceCreamType (Fin 3) i)
      (θ : (j : Fin 3) → IceCreamType j),
      0 ≤ iceCreamEnv.expectedUtility iceCreamEnv.dynamicPivotMechanism i truthfulProfile
        0 2 [] false θ ∧
      iceCreamEnv.delayedUtility i ρᵢ d 0 2 [] false θ ≤
        iceCreamEnv.expectedUtility iceCreamEnv.dynamicPivotMechanism i truthfulProfile
          0 2 [] false θ ∧
      iceCreamEnv.pivotPayment i 0 1 false (omitAgent i θ)
        (iceCreamEnv.optimalActionWithout i 0 1 false (omitAgent i θ)) = 0) :=
  ⟨iceCreamEnv.isTruthful,
    iceCreamEnv.dynamicPivotMechanism_isNPT,
    fun i d ρᵢ θ =>
      ⟨iceCreamEnv.isIR i (iceCream_val_nonneg i) 0 2 [] false θ,
        iceCreamEnv.delayedUtility_le_truthful i ρᵢ d 0 2 [] false θ,
        iceCreamEnv.pivotPayment_optimalActionWithout i 0 1 false (omitAgent i θ)⟩⟩

private noncomputable def publicProjectEnv :
    DynamicEnv (Fin 2) Unit (fun _ => Bool) Bool where
  discount := 1
  discount_nonneg := by norm_num
  centerTrans _ _ := PMF.pure ()
  typeTrans _ _ θᵢ _ := PMF.pure θᵢ
  val i _ _ θᵢ k :=
    if k then
      match i with
      | 0 => if θᵢ then 2 else -5
      | 1 => 4
    else 0

/-- Public-decision and signed-valuation boundary witness for `delayedUtility`:
* When `θ 0 = true` (`val = 2`), withholding arrival (`d = 1`) yields `delayedUtility = 2 ≠ 0`
  (realizing the public-decision value `2` while paying `0` under `optimalActionWithout 0 = true`),
  matching truthful utility `2`.
* When `θ 0 = false` (`val = -5 < 0`, violating `hnonneg`), `isIR` does not hold (`-4 < 0`), yet
  truthful participation stops the project (`action = false`, payment `4`, utility `-4`) and
  strictly beats withholding arrival (`delayedUtility = -5 < -4`). -/
theorem publicProject_delayedUtility_signed_boundary :
    let θ_pos : Fin 2 → Bool := ![true, true]
    let θ_neg : Fin 2 → Bool := ![false, true]
    publicProjectEnv.delayedUtility 0 (truthfulStrategy 0) 1 0 1 [] () θ_pos = 2 ∧
    publicProjectEnv.expectedUtility publicProjectEnv.dynamicPivotMechanism 0 truthfulProfile
      0 1 [] () θ_pos = 2 ∧
    publicProjectEnv.delayedUtility 0 (truthfulStrategy 0) 1 0 1 [] () θ_neg = -5 ∧
    publicProjectEnv.expectedUtility publicProjectEnv.dynamicPivotMechanism 0 truthfulProfile
      0 1 [] () θ_neg = -4 := by
  intro θ_pos θ_neg
  have hsup_bool : ∀ f : Bool → ℝ,
      Finset.univ.sup' Finset.univ_nonempty f = max (f false) (f true) := by
    intro f
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun b _ => by
        cases b <;> [exact le_max_left _ _; exact le_max_right _ _]
    · exact max_le (Finset.le_sup' f (Finset.mem_univ false))
        (Finset.le_sup' f (Finset.mem_univ true))
  have hothers0 : ∀ (θ : Fin 2 → Bool) (k : Bool),
      publicProjectEnv.othersVal 0 0 () (omitAgent 0 θ) k = if k then 4 else 0 := by
    intro θ k
    have h := (publicProjectEnv.val_add_othersVal 0 0 () θ k).symm
    have htot : publicProjectEnv.totalVal 0 () θ k =
        publicProjectEnv.val 0 0 () (θ 0) k + (if k then 4 else 0) := by
      cases k <;> simp [DynamicEnv.totalVal, Fin.sum_univ_two, publicProjectEnv]
    linarith
  have hact_no0 : ∀ θ : Fin 2 → Bool,
      publicProjectEnv.optimalActionWithout 0 0 0 () (omitAgent 0 θ) = true := by
    intro θ
    unfold DynamicEnv.optimalActionWithout
    apply publicProjectEnv.bellmanAction_eq_of_gt
    intro k hk
    have hk_false : k = false := by cases k <;> [rfl; exact absurd rfl hk]
    subst hk_false
    unfold DynamicEnv.qValue
    simp only [DynamicEnv.bellmanValue, mul_zero, Finset.sum_const_zero, add_zero, hothers0]
    norm_num
  have hW_no0 : ∀ θ : Fin 2 → Bool,
      publicProjectEnv.optimalValueWithout 0 0 1 () (omitAgent 0 θ) = 4 := by
    intro θ
    unfold DynamicEnv.optimalValueWithout DynamicEnv.bellmanValue
    rw [hsup_bool]
    simp only [DynamicEnv.bellmanValue, mul_zero, Finset.sum_const_zero, add_zero, hothers0]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [DynamicEnv.delayedUtility, hact_no0, DynamicEnv.expectedUtility, mul_zero,
      Finset.sum_const_zero, add_zero]
    simp [publicProjectEnv, θ_pos]
  · rw [publicProjectEnv.expectedUtility_truthfulProfile, hW_no0]
    unfold DynamicEnv.optimalValue DynamicEnv.bellmanValue
    rw [hsup_bool]
    simp only [DynamicEnv.bellmanValue, mul_zero, Finset.sum_const_zero, add_zero,
      DynamicEnv.totalVal, Fin.sum_univ_two, publicProjectEnv, θ_pos, Matrix.cons_val_zero]
    norm_num
  · simp only [DynamicEnv.delayedUtility, hact_no0, DynamicEnv.expectedUtility, mul_zero,
      Finset.sum_const_zero, add_zero]
    simp [publicProjectEnv, θ_neg]
  · rw [publicProjectEnv.expectedUtility_truthfulProfile, hW_no0]
    unfold DynamicEnv.optimalValue DynamicEnv.bellmanValue
    rw [hsup_bool]
    simp only [DynamicEnv.bellmanValue, mul_zero, Finset.sum_const_zero, add_zero,
      DynamicEnv.totalVal, Fin.sum_univ_two, publicProjectEnv, θ_neg, Matrix.cons_val_zero]
    norm_num

end DynamicVCGWitness

/-! ### 4. Posted-Price Schedule & Geometric Threshold Auction Witnesses -/

section PostedPriceWitness

/-- A two-period decreasing agent-independent price schedule `q(0) = 10`, `q(1) = 4`. -/
private def decPriceSchedule : PriceSchedule (Fin 2) 2 where
  price _ t _ := if t = 0 then 10 else 4
  price_nonneg _ t _ := by split_ifs <;> norm_num
  price_update _ _ _ _ := rfl

/-- On `[0, 1]`, the critical value of `decPriceSchedule` is `min(10, 4) = 4`, whereas on `[0, 0]`
it is `10`. -/
theorem decPriceSchedule_criticalValues :
    let h01 : (0 : Fin 2) ≤ 1 := by decide
    let θ : Fin 2 → AgentType (Fin 2) := fun _ => mkType 0 1 h01 6 (by norm_num)
    decPriceSchedule.policy.criticalValue θ 0 0 1 h01 = ENNReal.ofReal 4 ∧
    decPriceSchedule.policy.criticalValue θ 0 0 0 le_rfl = ENNReal.ofReal 10 ∧
    decPriceSchedule.policy.criticalMechanism.IsDSIC := by
  intro h01 θ
  refine ⟨?_, ?_, decPriceSchedule.criticalMechanism_isDSIC⟩
  · rw [decPriceSchedule.criticalValue_eq_iInf]
    apply le_antisymm
    · exact iInf₂_le_of_le (1 : Fin 2) ⟨h01, le_rfl⟩ (by simp [decPriceSchedule])
    · refine le_iInf fun t => le_iInf fun _ => ?_
      fin_cases t
      · exact ENNReal.ofReal_le_ofReal (by simp [decPriceSchedule]; norm_num)
      · simp [decPriceSchedule]
  · rw [decPriceSchedule.criticalValue_eq_iInf]
    apply le_antisymm
    · exact iInf₂_le_of_le (0 : Fin 2) ⟨le_rfl, le_rfl⟩ (by simp [decPriceSchedule])
    · refine le_iInf fun t => le_iInf fun ht => ?_
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      simp [decPriceSchedule]

/-- Checked witness for the geometric threshold single-item online auction over `[1, 8)` (`m = 3`,
`L = 1`): every realization is strongly truthful under arbitrary departure misreports and causal,
and on a 2-agent profile with maximum value `5 ∈ [1, 8)` both expected welfare and expected revenue
satisfy the `6`-competitive (`2 * 3`) bound. -/
example :
    let θ : Fin 2 → AgentType (Fin 2) :=
      ![mkType 0 0 le_rfl 3 (by norm_num), mkType 1 1 le_rfl 5 (by norm_num)]
    (∀ k : Fin 3,
      (thresholdSingleItemMechanism (ι := Fin 2) (T := 2)
        (1 * (2 : ℝ) ^ k.val)).IsDSICNoEarlyArrival ∧
      (thresholdSingleItemPolicy (ι := Fin 2) (T := 2) (1 * (2 : ℝ) ^ k.val)).IsCausal) ∧
    (5 : ℝ) ≤ (2 * (3 : ℝ)) *
      ((∑ k : Fin 3,
        welfare θ ((thresholdSingleItemPolicy (1 * (2 : ℝ) ^ k.val)).alloc θ)) / (3 : ℝ)) ∧
    (5 : ℝ) ≤ (2 * (3 : ℝ)) *
      ((∑ k : Fin 3,
        revenue (thresholdSingleItemMechanism (1 * (2 : ℝ) ^ k.val)) θ) / (3 : ℝ)) := by
  intro θ
  refine ⟨fun k => ⟨thresholdSingleItemMechanism_isDSICNoEarlyArrival (by positivity),
    thresholdSingleItemPolicy_isCausal _⟩, ?_, ?_⟩
  · exact geometricThreshold_expected_welfare (ι := Fin 2) (T := 2) (L := 1) (by norm_num)
      (m := 3) (by decide) (θ := θ) (i_max := 1) (by simp [θ]) (by simp [θ]; norm_num)
  · exact geometricThreshold_expected_revenue (ι := Fin 2) (T := 2) (L := 1) (by norm_num)
      (m := 3) (by decide) (θ := θ) (i_max := 1) (by simp [θ]) (by simp [θ]; norm_num)

end PostedPriceWitness

end CslibFrontierTests.OnlineMechanism
