/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Online.SecretaryAuction.Mechanism
public import CslibFrontier.Probability.OptimalStopping.Secretary
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive limited-supply online secretary auction (`Auction 3`): random-order competitive analysis

Analyzes Parkes's `Auction 3` ([Parkes2007], §16.3.3, Theorem 16.23, pp. 425–427) in the
random-ordering adversarial model (`randomOrderProfile`, `expectedWelfare`, `expectedRevenue`)
and its randomized `Binomial(N, 1/2)` sample-split variant (`binomialExpectedWelfare`,
`binomialExpectedRevenue`, inspired by [HajiaghayiKleinbergParkes2004]; primary PDF not inspected
locally, so no internal theorem or page locator is claimed).

## Main definitions

* `randomOrderProfile`, `expectedWelfare`, `expectedRevenue`: random-ordering adversarial model.
* `binomialExpectedWelfare`, `binomialExpectedRevenue`: `Binomial(N, 1/2)` sample-split variant.

## Main results

* `expectedWelfare_ge`, `expectedRevenue_ge`: exact finite-`N` efficiency and VCG revenue bounds.
* `expectedWelfare_floor_ge`, `expectedRevenue_floor_ge`, `tendsto_revenueRatio_floor`:
  **Theorem 16.23** of [Parkes2007] (p. 427) — `e + o(1)` efficiency and `e² + o(1)` VCG revenue.
* `binomialExpectedWelfare_ge`, `binomialExpectedRevenue_ge`: `4`-competitive efficiency and
  `8`-competitive VCG revenue for every `N ≥ 2` under `Binomial(N, 1/2)` cutoffs.

## References

* [D. C. Parkes, *Online Mechanisms*][Parkes2007]
* [M. T. Hajiaghayi, R. Kleinberg, and D. C. Parkes, *Adaptive Limited-Supply Online
  Auctions*][HajiaghayiKleinbergParkes2004]
-/

open scoped BigOperators
open Cslib.Probability.OptimalStopping
open Cslib.Probability.OptimalStopping.Secretary

public section

namespace Cslib.GameTheory.OnlineMechanism

/-! ### Random-Ordering Model Definitions -/

/-- Random-ordering agent profile ([Parkes2007], §16.3.3, p. 425): matches `N` arrival–departure
windows `(a i, d i)` with `N` values `v` via permutation `σ : Equiv.Perm (Fin N)`. -/
@[expose] def randomOrderProfile {N T : ℕ} (a d : Fin N → Fin T) (had : ∀ i, a i ≤ d i)
    (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) (σ : Equiv.Perm (Fin N)) :
    Fin N → AgentType (Fin T) :=
  fun i => ⟨a i, d i, v (σ i), had i, hv (σ i)⟩

/-- Expected welfare of `Auction 3` with cutoff `k` under uniformly random value-to-window matching
`σ : Equiv.Perm (Fin N)`. -/
@[expose] noncomputable def expectedWelfare {N T : ℕ} (k : ℕ) (a d : Fin N → Fin T)
    (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) : ℝ :=
  (∑ σ : Equiv.Perm (Fin N),
      welfare (randomOrderProfile a d had v hv σ)
        ((secretaryPolicy k).alloc (randomOrderProfile a d had v hv σ))) /
    (Fintype.card (Equiv.Perm (Fin N)) : ℝ)

/-- Expected revenue of `Auction 3` with cutoff `k` under uniformly random value-to-window matching
`σ : Equiv.Perm (Fin N)`. -/
@[expose] noncomputable def expectedRevenue {N T : ℕ} (k : ℕ) (a d : Fin N → Fin T)
    (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) : ℝ :=
  (∑ σ : Equiv.Perm (Fin N),
      revenue (secretaryMechanism k) (randomOrderProfile a d had v hv σ)) /
    (Fintype.card (Equiv.Perm (Fin N)) : ℝ)

/-- Expected welfare of the `Binomial(N, 1/2)` sample-split variant of `Auction 3`
(inspired by [HajiaghayiKleinbergParkes2004]; locator not verified against primary PDF): draws
learning cutoff `K ~ Binomial(N, 1/2)` independently of bids and runs `secretaryMechanism K`. -/
@[expose] noncomputable def binomialExpectedWelfare {N T : ℕ} (a d : Fin N → Fin T)
    (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * expectedWelfare k a d had v hv

/-- Expected revenue of the `Binomial(N, 1/2)` sample-split variant of `Auction 3`
(inspired by [HajiaghayiKleinbergParkes2004]; locator not verified against primary PDF). -/
@[expose] noncomputable def binomialExpectedRevenue {N T : ℕ} (a d : Fin N → Fin T)
    (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * expectedRevenue k a d had v hv

/-! ### Prefix, Permutation-Counting, and Secretary-Problem Helpers -/

private abbrev prefixFinset (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N => j.val < k

private theorem mem_prefixFinset {N k : ℕ} {j : Fin N} : j ∈ prefixFinset N k ↔ j.val < k := by
  simp [prefixFinset]

private theorem card_prefixFinset {N k : ℕ} (hkN : k ≤ N) : (prefixFinset N k).card = k :=
  Fin.card_filter_val_lt.trans (min_eq_right hkN)

private theorem card_present_add_departed {N T k : ℕ} (hkN : k ≤ N)
    (d : Fin N → Fin T) (τ : Fin T) :
    ((prefixFinset N k).filter fun j => τ ≤ d j).card +
      ((prefixFinset N k).filter fun j => ¬ τ ≤ d j).card = k := by
  classical
  rw [Finset.card_filter_add_card_filter_not, card_prefixFinset hkN]

private theorem fin_le_sub_one {N : ℕ} (h : 0 < N) (x : Fin N) : x ≤ ⟨N - 1, by omega⟩ :=
  Fin.le_def.mpr (Nat.le_sub_one_of_lt x.isLt)

private theorem swap_mem_prefixFinset {N k : ℕ} {q q' j : Fin N}
    (hq : q ∈ prefixFinset N k) (hq' : q' ∈ prefixFinset N k) (hj : j ∈ prefixFinset N k) :
    Equiv.swap q' q j ∈ prefixFinset N k := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

private noncomputable def prefixMax {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (σ : Equiv.Perm (Fin N)) : Fin N :=
  (Finset.exists_max_image (prefixFinset N k) (σ ·)
    (Finset.card_pos.mp ((card_prefixFinset hkN).symm ▸ hk1))).choose

private theorem prefixMax_spec {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (σ : Equiv.Perm (Fin N)) :
    prefixMax hk1 hkN σ ∈ prefixFinset N k ∧
      ∀ j ∈ prefixFinset N k, σ j ≤ σ (prefixMax hk1 hkN σ) :=
  (Finset.exists_max_image (prefixFinset N k) (σ ·)
    (Finset.card_pos.mp ((card_prefixFinset hkN).symm ▸ hk1))).choose_spec

private theorem prefixMax_mul_swap {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {q q' : Fin N}
    (hq : q ∈ prefixFinset N k) (hq' : q' ∈ prefixFinset N k) (σ : Equiv.Perm (Fin N)) :
    prefixMax hk1 hkN (σ * Equiv.swap q' q) = Equiv.swap q' q (prefixMax hk1 hkN σ) :=
  (σ * Equiv.swap q' q).injective <| le_antisymm
    (by simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_self] using
      (prefixMax_spec hk1 hkN σ).2 _ (swap_mem_prefixFinset hq hq' (prefixMax_spec hk1 hkN _).1))
    ((prefixMax_spec hk1 hkN _).2 _ (swap_mem_prefixFinset hq hq' (prefixMax_spec hk1 hkN σ).1))

private theorem card_perm_symm_mem {N : ℕ} (x : Fin N) (P : Finset (Fin N)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm x ∈ P).card =
      P.card * Nat.factorial (N - 1) := by
  classical
  have h := Equiv.Perm.card_filter_forall_mem_eq ({x} : Finset (Fin N)) P
  simp only [Finset.mem_singleton, forall_eq, Nat.descFactorial_one, Fintype.card_fin,
    Finset.card_singleton] at h
  rw [← h]
  exact Finset.card_equiv (Equiv.inv (Equiv.Perm (Fin N))) fun σ => by simp

private theorem card_perm_symm_pair_sum {N : ℕ} {x₁ x₂ : Fin N} (hx : x₁ ≠ x₂)
    (A B : Finset (Fin N)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm x₁ ∈ A ∧ σ.symm x₂ ∈ B).card =
      (∑ a ∈ A, (B.erase a).card) * Nat.factorial (N - 2) := by
  classical
  let pair (σ : Equiv.Perm (Fin N)) : Σ _ : Fin N, Fin N := ⟨σ.symm x₁, σ.symm x₂⟩
  have hfib : ∀ p ∈ A.sigma (fun a => B.erase a),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => pair σ = p).card =
        Nat.factorial (N - 2) := fun ⟨a, b⟩ hp => by
    have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1.symm
    let f : Fin N → Fin N := fun u => if u = a then x₁ else x₂
    have h := Equiv.Perm.card_filter_forall_eq_of_injOn {a, b} f (by simp [f, hab.symm, hx])
    rw [Fintype.card_fin, Finset.card_pair hab] at h
    rw [← h]
    congr 1
    ext σ
    simp only [pair, Finset.mem_filter, Finset.mem_univ, true_and, Sigma.mk.injEq, heq_eq_eq,
      Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, f, ↓reduceIte,
      hab.symm, Equiv.symm_apply_eq]
    exact and_congr eq_comm eq_comm
  rw [show (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm x₁ ∈ A ∧ σ.symm x₂ ∈ B) =
      Finset.univ.filter (fun σ => pair σ ∈ A.sigma fun a => B.erase a) by
        ext σ
        simp [pair, hx.symm],
    ← Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_congr rfl hfib,
    Finset.sum_const, Finset.card_sigma, smul_eq_mul]

private theorem card_perm_symm_pair_of_subset {N : ℕ} {x₁ x₂ : Fin N} (hx : x₁ ≠ x₂)
    {A B : Finset (Fin N)} (hAB : A ⊆ B) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm x₁ ∈ A ∧ σ.symm x₂ ∈ B).card =
      A.card * (B.card - 1) * Nat.factorial (N - 2) := by
  classical
  rw [card_perm_symm_pair_sum hx A B,
    Finset.sum_congr rfl fun a ha => Finset.card_erase_of_mem (hAB ha),
    Finset.sum_const, smul_eq_mul]

private theorem card_perm_symm_pair_of_disjoint {N : ℕ} {x₁ x₂ : Fin N} (hx : x₁ ≠ x₂)
    {A B : Finset (Fin N)} (hAB : Disjoint A B) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm x₁ ∈ A ∧ σ.symm x₂ ∈ B).card =
      A.card * B.card * Nat.factorial (N - 2) := by
  classical
  rw [card_perm_symm_pair_sum hx A B,
    Finset.sum_congr rfl fun a ha => by
      rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hAB ha)],
    Finset.sum_const, smul_eq_mul]

private theorem wins_cutoffRule_succ_iff {N k : ℕ} (σ : Equiv.Perm (Fin N)) :
    Wins (cutoffRule (k + 1)) σ ↔
      ∃ i : Fin N, k ≤ i.val ∧ (∀ j : Fin N, σ j ≤ σ i) ∧
        ∀ j : Fin N, k ≤ j.val → j < i → ∃ l : Fin N, l.val < k ∧ σ j < σ l := by
  have hrule : ∀ (m : ℕ) (hm : m < N),
      cutoffRule (k + 1) (((relRanks σ).take (m + 1)).reverse ++ []) =
        decide (k ≤ m ∧ relRank σ ⟨m, hm⟩ = 0) := fun m hm => by
    have hhead : ((relRanks σ).take (m + 1)).reverse.head? = some (relRank σ ⟨m, hm⟩) := by
      rw [List.head?_reverse, List.getLast?_take]
      simp [relRanks, hm]
    have hlen : ((relRanks σ).take (m + 1)).reverse.length = m + 1 := by
      simp [relRanks, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
    simp only [List.append_nil, cutoffRule, hhead, hlen, Option.some.injEq,
      Nat.add_le_add_iff_right]
  simp only [Wins]
  constructor
  · rintro ⟨i, hstop, hmax⟩
    obtain ⟨hprev, hnow⟩ :=
      (stopIndex_eq_some_iff _ i.val [] (relRanks σ) (by simp [relRanks])).mp hstop
    rw [hrule i.val i.isLt, decide_eq_true_iff] at hnow
    have hno : ∀ j : Fin N, j < i → k ≤ j.val → relRank σ j ≠ 0 := fun j hji hkj h0 => by
      have hp := hprev j.val hji
      rw [hrule j.val j.isLt, decide_eq_false_iff_not] at hp
      exact hp ⟨hkj, h0⟩
    refine ⟨i, hnow.1, hmax, fun j hkj hji => ?_⟩
    have hex : ∃ l : Fin N, l < j ∧ σ j < σ l := by
      by_contra hnone
      push Not at hnone
      exact hno j hji hkj ((relRank_eq_zero_iff σ j).mpr fun l hl =>
        lt_of_le_of_ne (hnone l hl) fun he => hl.ne (σ.injective he))
    obtain ⟨l₀, hl₀j, hσl₀⟩ := hex
    obtain ⟨l, hl_mem, hl_max⟩ :=
      Finset.exists_max_image (Finset.univ.filter fun x : Fin N => x < j)
        (fun x => σ x) ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀j⟩⟩
    have hlj : l < j := (Finset.mem_filter.mp hl_mem).2
    refine ⟨l, lt_of_not_ge fun hkl => hno l (hlj.trans hji) hkl
      ((relRank_eq_zero_iff σ l).mpr fun x hx =>
        lt_of_le_of_ne (hl_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.trans hlj⟩))
          fun he => hx.ne (σ.injective he)),
      hσl₀.trans_le (hl_max l₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀j⟩))⟩
  · rintro ⟨i, hki, hmax, hdom⟩
    refine ⟨i, (stopIndex_eq_some_iff _ i.val [] (relRanks σ) (by simp [relRanks])).mpr ⟨?_, ?_⟩,
      hmax⟩
    · intro j hji
      have hjN : j < N := hji.trans i.isLt
      rw [hrule j hjN, decide_eq_false_iff_not]
      rintro ⟨hkj, hrj0⟩
      obtain ⟨l, hlk, hσjl⟩ := hdom ⟨j, hjN⟩ hkj hji
      exact not_lt_of_ge ((relRank_eq_zero_iff σ ⟨j, hjN⟩).mp hrj0 l
        (Fin.mk_lt_mk.mpr (hlk.trans_le hkj))).le hσjl
    · rw [hrule i.val i.isLt, decide_eq_true_iff]
      exact ⟨hki, (isMax_iff_relRank σ i).mp hmax |>.1⟩

private theorem wins_cutoffRule_mul_swap {N k : ℕ} {q q' : Fin N}
    (hq : q ∈ prefixFinset N k) (hq' : q' ∈ prefixFinset N k) (σ : Equiv.Perm (Fin N)) :
    Wins (cutoffRule (k + 1)) (σ * Equiv.swap q' q) ↔ Wins (cutoffRule (k + 1)) σ := by
  have hfix : ∀ j : Fin N, k ≤ j.val → Equiv.swap q' q j = j := fun j hj =>
    Equiv.swap_apply_of_ne_of_ne (fun h => not_lt_of_ge hj (h ▸ mem_prefixFinset.mp hq'))
      fun h => not_lt_of_ge hj (h ▸ mem_prefixFinset.mp hq)
  have key : ∀ σ, Wins (cutoffRule (k + 1)) σ → Wins (cutoffRule (k + 1)) (σ * Equiv.swap q' q) :=
    fun σ h => by
      obtain ⟨i, hki, hmax, hdom⟩ := (wins_cutoffRule_succ_iff σ).mp h
      refine (wins_cutoffRule_succ_iff _).mpr ⟨i, hki,
        fun j => by simpa only [Equiv.Perm.mul_apply, hfix i hki] using hmax _,
        fun j hkj hji => let ⟨l, hlk, hlt⟩ := hdom j hkj hji
          ⟨Equiv.swap q' q l, mem_prefixFinset.mp (swap_mem_prefixFinset hq hq'
            (mem_prefixFinset.mpr hlk)), by
            simpa only [Equiv.Perm.mul_apply, hfix j hkj, Equiv.swap_apply_self] using hlt⟩⟩
  exact ⟨fun h => by simpa [mul_assoc] using key _ h, key σ⟩

private theorem card_filter_wins_prefixMax {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Q : Finset (Fin N)} (hQS : Q ⊆ prefixFinset N k) :
    let EvW := open Classical in
      Finset.univ.filter fun σ : Equiv.Perm (Fin N) => Wins (cutoffRule (k + 1)) σ
    k * (EvW.filter fun σ => prefixMax hk1 hkN σ ∈ Q).card = Q.card * EvW.card := by
  classical
  intro EvW
  have hswap : ∀ q ∈ prefixFinset N k, ∀ q' ∈ prefixFinset N k,
      (EvW.filter fun σ => prefixMax hk1 hkN σ = q').card =
        (EvW.filter fun σ => prefixMax hk1 hkN σ = q).card := fun q hq q' hq' =>
    Finset.card_equiv (Equiv.mulRight (Equiv.swap q' q)) fun σ => by
      simp only [EvW, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulRight,
        prefixMax_mul_swap hk1 hkN hq hq', wins_cutoffRule_mul_swap hq hq',
        Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  rw [← Finset.sum_card_fiberwise_eq_card_filter, Finset.mul_sum,
    Finset.sum_congr rfl fun q hq => by
      calc k * (EvW.filter fun σ => prefixMax hk1 hkN σ = q).card
          = (prefixFinset N k).card * (EvW.filter fun σ => prefixMax hk1 hkN σ = q).card := by
            rw [card_prefixFinset hkN]
        _ = ∑ q' ∈ prefixFinset N k, (EvW.filter fun σ => prefixMax hk1 hkN σ = q').card := by
            rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl (hswap q (hQS hq))]
        _ = EvW.card := by
            rw [Finset.sum_card_fiberwise_eq_card_filter,
              Finset.filter_true_of_mem fun σ _ => (prefixMax_spec hk1 hkN σ).1],
    Finset.sum_const, smul_eq_mul]

open Classical in
private theorem card_wins_cutoffRule_succ (N k : ℕ) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) => Wins (cutoffRule (k + 1)) σ).card : ℝ) =
      N.factorial * cutoffValue N k := by
  have h := successProb_cutoffRule_succ k N
  rw [successProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Fintype.card_perm, Fintype.card_fin] at h
  rw [← h, mul_div_cancel₀ _ (by positivity)]
  rfl

private theorem card_div_mul_le_avg {N : ℕ} (E : Finset (Equiv.Perm (Fin N)))
    {f : Equiv.Perm (Fin N) → ℝ} {c : ℝ} (hf : ∀ σ, 0 ≤ f σ) (hE : ∀ σ ∈ E, c ≤ f σ) :
    (E.card : ℝ) / (N.factorial : ℝ) * c ≤
      (∑ σ, f σ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
  rw [Fintype.card_perm, Fintype.card_fin, div_mul_eq_mul_div]
  gcongr
  classical
  simpa using Finset.card_filter_mul_le_sum Finset.univ (· ∈ E) f (fun σ _ => hf σ) fun σ _ => hE σ

private theorem value_le_welfare_of_alloc {N T k : ℕ} {θ : Fin N → AgentType (Fin T)}
    {w : Fin N} {t : Fin T} (halloc : (secretaryPolicy k).alloc θ w = some t) :
    (θ w).value ≤ welfare θ ((secretaryPolicy k).alloc θ) := by
  have hrv : (θ w).realizedValue ((secretaryPolicy k).alloc θ w) = (θ w).value := by
    rw [halloc, AgentType.realizedValue_some_of_inWindow
      ((secretaryPolicy k).alloc_in_window θ _ _ halloc)]
  exact hrv ▸ Finset.single_le_sum (fun x _ => (θ x).realizedValue_nonneg _) (Finset.mem_univ w)

private theorem payment_le_revenue {N T k : ℕ} (θ : Fin N → AgentType (Fin T)) (w : Fin N) :
    (secretaryMechanism k).payment θ w ≤ revenue (secretaryMechanism k) θ :=
  Finset.single_le_sum (fun x _ => secretaryMechanism_isNPT k x θ) (Finset.mem_univ w)

private theorem randomOrder_transition_spec {N T k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) (σ : Equiv.Perm (Fin N))
    {wStar : Fin N} (hwStar : wStar ∈ prefixFinset N k)
    (hmax : ∀ j ∈ prefixFinset N k, σ j ≤ σ wStar) :
    let θ := randomOrderProfile a d had v hv σ
    let τ := a ⟨k - 1, by omega⟩
    k ≤ (Finset.univ.filter fun j => (θ j).arrival ≤ τ).card ∧
    (∀ t < τ, (Finset.univ.filter fun j => (θ j).arrival ≤ t).card < k) ∧
    (θ wStar).arrival ≤ τ ∧
    (∀ j, (θ j).arrival ≤ τ → j ≠ wStar →
      (θ j).value < (θ wStar).value ∨ ((θ j).value = (θ wStar).value ∧ wStar < j)) ∧
    ∀ j : Fin N, (θ j).arrival ≤ τ ↔ j ∈ prefixFinset N k := by
  intro θ τ
  have hle : ∀ j : Fin N, (θ j).arrival ≤ τ ↔ j ∈ prefixFinset N k := fun j => by
    simp only [θ, randomOrderProfile, τ, mem_prefixFinset, ha.le_iff_le, Fin.le_def]
    omega
  have hS_eq : (Finset.univ.filter fun j => (θ j).arrival ≤ τ) = prefixFinset N k := by
    ext j
    simp [hle]
  refine ⟨by rw [hS_eq, card_prefixFinset hkN], fun t ht => ?_, (hle wStar).mpr hwStar,
    fun j hj hne => Or.inl (hv_mono (lt_of_le_of_ne (hmax j ((hle j).mp hj))
      fun he => hne (σ.injective he))), hle⟩
  have hsub : (Finset.univ.filter fun j => (θ j).arrival ≤ t) ⊆ prefixFinset N (k - 1) :=
    fun j hj => mem_prefixFinset.mpr (ha.lt_iff_lt.mp ((Finset.mem_filter.mp hj).2.trans_lt ht))
  exact lt_of_le_of_lt ((Finset.card_le_card hsub).trans (card_prefixFinset (by omega)).le)
    (by omega)

private theorem randomOrder_transition_bounds {N T k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) (σ : Equiv.Perm (Fin N))
    {wStar : Fin N} (hwStar : wStar ∈ prefixFinset N k)
    (hmax : ∀ j ∈ prefixFinset N k, σ j ≤ σ wStar)
    (hpres : a ⟨k - 1, by omega⟩ ≤ d wStar) :
    let θ := randomOrderProfile a d had v hv σ
    v (σ wStar) ≤ welfare θ ((secretaryPolicy k).alloc θ) ∧
    ∀ j ∈ prefixFinset N k, j ≠ wStar → v (σ j) ≤ revenue (secretaryMechanism k) θ := by
  classical
  intro θ
  set τ : Fin T := a ⟨k - 1, by omega⟩
  obtain ⟨hτ_ge, hτ_min, hw_arr, hw_top, hle⟩ :=
    randomOrder_transition_spec hk1 hkN ha had hv_mono hv σ hwStar hmax
  have hex : ∃ q : ℝ, 0 ≤ q ∧ (∀ j, (θ j).arrival ≤ τ → j ≠ wStar → (θ j).value ≤ q) ∧
      ((∃ j, (θ j).arrival ≤ τ ∧ j ≠ wStar ∧ (θ j).value = q) ∨ q = 0) := by
    rcases ((prefixFinset N k).erase wStar).eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, le_rfl, fun j hj hne => ?_, Or.inr rfl⟩
      exact absurd (Finset.mem_erase.mpr ⟨hne, (hle j).mp hj⟩) (by simp [hemp])
    · obtain ⟨m, hm, hm_max⟩ := Finset.exists_max_image _ (fun x => v (σ x)) hne
      obtain ⟨hm_ne, hm_mem⟩ := Finset.mem_erase.mp hm
      exact ⟨v (σ m), hv _,
        fun j hj hne => hm_max j (Finset.mem_erase.mpr ⟨hne, (hle j).mp hj⟩),
        Or.inl ⟨m, (hle m).mpr hm_mem, hm_ne, rfl⟩⟩
  obtain ⟨q, hq0, hqub, hqlb⟩ := hex
  obtain ⟨halloc, hpay, _⟩ :=
    secretaryMechanism_transition_outcome hk1 hτ_ge hτ_min hw_arr hw_top hpres hq0 hqub hqlb
  exact ⟨value_le_welfare_of_alloc halloc,
    fun j hj hne => (hqub j ((hle j).mpr hj) hne).trans (hpay ▸ payment_le_revenue θ wStar)⟩

private theorem randomOrder_accepting_bounds {N T k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) (σ : Equiv.Perm (Fin N))
    {wStar : Fin N} (hwStar : wStar ∈ prefixFinset N k)
    (hmax : ∀ j ∈ prefixFinset N k, σ j ≤ σ wStar)
    (habs : ¬ a ⟨k - 1, by omega⟩ ≤ d wStar)
    {x : Fin N} (hxk : k ≤ x.val) (hxval : σ wStar ≤ σ x) :
    let θ := randomOrderProfile a d had v hv σ
    v (σ wStar) ≤ revenue (secretaryMechanism k) θ ∧
    ((∀ j : Fin N, k ≤ j.val → j < x → σ j < σ wStar) →
      v (σ x) ≤ welfare θ ((secretaryPolicy k).alloc θ)) := by
  classical
  intro θ
  set τ : Fin T := a ⟨k - 1, by omega⟩
  obtain ⟨hτ_ge, hτ_min, hw_arr, hw_top, _⟩ :=
    randomOrder_transition_spec hk1 hkN ha had hv_mono hv σ hwStar hmax
  set Q : Finset (Fin N) := Finset.univ.filter fun j => k ≤ j.val ∧ σ wStar ≤ σ j
  have hxQ : x ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk, hxval⟩
  set w : Fin N := Q.min' ⟨x, hxQ⟩
  have hwQ : k ≤ w.val ∧ σ wStar ≤ σ w := (Finset.mem_filter.mp (Finset.min'_mem Q ⟨x, hxQ⟩)).2
  have hgt_arr : ∀ j : Fin N, τ < (θ j).arrival ↔ k ≤ j.val := fun j => by
    simp only [θ, randomOrderProfile, τ, ha.lt_iff_lt, Fin.lt_def]
    omega
  obtain ⟨halloc, hpay, _⟩ := secretaryMechanism_accepting_outcome hk1 hτ_ge hτ_min hw_arr hw_top
    habs ((hgt_arr w).mpr hwQ.1) (hv_mono.monotone hwQ.2) fun j hja hjv hne =>
      Or.inl (ha (lt_of_le_of_ne (Finset.min'_le Q j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hgt_arr j).mp hja, hv_mono.le_iff_le.mp hjv⟩)) hne.symm))
  refine ⟨(le_of_eq hpay.symm).trans (payment_le_revenue θ w), fun hdom => ?_⟩
  have hwx : w = x := le_antisymm (Finset.min'_le Q x hxQ) (not_lt.mp fun hlt =>
    not_lt_of_ge hwQ.2 (hdom w hwQ.1 hlt))
  exact value_le_welfare_of_alloc (hwx ▸ halloc)

/-! ### Finite-`N` Random-Ordering Bounds -/

/-- Exact finite-`N` random-ordering efficiency bound for `Auction 3` with cutoff `1 ≤ k < N`
([Parkes2007], §16.3.3, Theorem 16.23): for any `N` distinct nonnegative values (`StrictMono v`)
and `N` strictly ordered arrival windows, expected welfare is at least
`min (k / N) (cutoffValue N k) * v_max`. -/
theorem expectedWelfare_ge {N T k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    min ((k : ℝ) / N) (cutoffValue N k) * v ⟨N - 1, by omega⟩ ≤
      expectedWelfare k a d had v hv := by
  classical
  set top : Fin N := ⟨N - 1, by omega⟩
  set τ : Fin T := a ⟨k - 1, by omega⟩
  set P : Finset (Fin N) := (prefixFinset N k).filter fun j => τ ≤ d j
  set Q : Finset (Fin N) := (prefixFinset N k).filter fun j => ¬ τ ≤ d j
  let EvW := Finset.univ.filter fun σ : Equiv.Perm (Fin N) => Wins (cutoffRule (k + 1)) σ
  let EvA := Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm top ∈ P
  let EvB := EvW.filter fun σ => prefixMax hk1 hkN.le σ ∈ Q
  have hwins : ∀ σ ∈ EvW, k ≤ (σ.symm top).val ∧ ∀ j : Fin N, k ≤ j.val → j < σ.symm top →
      σ j < σ (prefixMax hk1 hkN.le σ) := fun σ hσ => by
    obtain ⟨i, hki, hmax, hdom⟩ := (wins_cutoffRule_succ_iff σ).mp (Finset.mem_filter.mp hσ).2
    obtain rfl : i = σ.symm top := σ.eq_symm_apply.mpr (le_antisymm (fin_le_sub_one (by omega) _)
      (by simpa only [Equiv.apply_symm_apply] using hmax (σ.symm top)))
    exact ⟨hki, fun j hkj hji => let ⟨l, hlk, hlt⟩ := hdom j hkj hji
      hlt.trans_le ((prefixMax_spec hk1 hkN.le σ).2 l (mem_prefixFinset.mpr hlk))⟩
  have hdisj : Disjoint EvA EvB := Finset.disjoint_left.mpr fun σ hA hB => by
    have := (hwins σ (Finset.mem_filter.mp hB).1).1
    have := mem_prefixFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).2).1
    omega
  have hwin_ge : ∀ σ ∈ EvA ∪ EvB, v top ≤ welfare (randomOrderProfile a d had v hv σ)
      ((secretaryPolicy k).alloc (randomOrderProfile a d had v hv σ)) := fun σ hσ => by
    rcases Finset.mem_union.mp hσ with hA | hB
    · have hiP := Finset.mem_filter.mp (Finset.mem_filter.mp hA).2
      simpa only [Equiv.apply_symm_apply] using (randomOrder_transition_bounds hk1 hkN.le ha had
        hv_mono hv σ hiP.1
        (fun j _ => by simpa only [Equiv.apply_symm_apply] using fin_le_sub_one (by omega) (σ j))
        hiP.2).1
    · obtain ⟨hWins, hpmQ⟩ := Finset.mem_filter.mp hB
      obtain ⟨hki, hdom⟩ := hwins σ hWins
      simpa only [Equiv.apply_symm_apply] using (randomOrder_accepting_bounds hk1 hkN.le ha had
        hv_mono hv σ (prefixMax_spec hk1 hkN.le σ).1 (prefixMax_spec hk1 hkN.le σ).2
        (Finset.mem_filter.mp hpmQ).2 hki
        (by simpa only [Equiv.apply_symm_apply] using fin_le_sub_one (by omega) _)).2 hdom
  have hA : (EvA.card : ℝ) / N.factorial = P.card / N := by
    rw [show (EvA.card : ℝ) = P.card * (N - 1).factorial by exact_mod_cast card_perm_symm_mem top P,
      show (N.factorial : ℝ) = N * (N - 1).factorial by
        exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm]
    field_simp
  have hB : (EvB.card : ℝ) / N.factorial = Q.card / k * cutoffValue N k := by
    have : (k : ℝ) * EvB.card = Q.card * (N.factorial * cutoffValue N k) := by
      rw [← card_wins_cutoffRule_succ]
      exact_mod_cast card_filter_wins_prefixMax hk1 hkN.le (Finset.filter_subset _ _)
    field_simp
    linarith
  have hcoeff : min ((k : ℝ) / N) (cutoffValue N k) ≤ ((EvA ∪ EvB).card : ℝ) / N.factorial := by
    have hPQ : (P.card : ℝ) + Q.card = k := by exact_mod_cast card_present_add_departed hkN.le d τ
    have hk : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_div, hA, hB,
      show (P.card : ℝ) / N = P.card / k * (k / N) by field_simp]
    calc min ((k : ℝ) / N) (cutoffValue N k)
        = (P.card + Q.card) / k * min ((k : ℝ) / N) (cutoffValue N k) := by
          rw [hPQ, div_self hk.ne', one_mul]
      _ = P.card / k * min _ _ + Q.card / k * min _ _ := by rw [add_div, add_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  exact (mul_le_mul_of_nonneg_right hcoeff (hv top)).trans
    (card_div_mul_le_avg _ (fun σ => welfare_nonneg _ _) hwin_ge)

private noncomputable def piecewiseRevenueCoeff (N k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k < N then
    (min ((k * (k - 1) : ℕ) : ℝ) (((k - 1) * (N - k + 1) : ℕ) : ℝ)) /
      ((N : ℝ) * ((N - 1 : ℕ) : ℝ))
  else 1 / (N : ℝ)

private theorem piecewiseRevenueCoeff_nonneg (N k : ℕ) : 0 ≤ piecewiseRevenueCoeff N k := by
  unfold piecewiseRevenueCoeff
  split_ifs
  · exact le_rfl
  · exact div_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
  · positivity

private theorem expectedRevenue_ge_piecewise {N T k : ℕ} (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    piecewiseRevenueCoeff N k * v ⟨N - 2, by omega⟩ ≤ expectedRevenue k a d had v hv := by
  classical
  set i1 : Fin N := ⟨N - 1, by omega⟩
  set i2 : Fin N := ⟨N - 2, by omega⟩
  have hi12 : i1 ≠ i2 := Fin.ne_of_val_ne (show N - 1 ≠ N - 2 by omega)
  set τ : Fin T := a ⟨k - 1, by omega⟩
  set S : Finset (Fin N) := prefixFinset N k
  set P : Finset (Fin N) := S.filter fun j => τ ≤ d j
  set Q : Finset (Fin N) := S.filter fun j => ¬ τ ≤ d j
  let EvA := Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm i1 ∈ P ∧ σ.symm i2 ∈ S
  let EvB := Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm i1 ∈ Sᶜ ∧ σ.symm i2 ∈ Q
  have hdisjAB : Disjoint EvA EvB := Finset.disjoint_left.mpr fun σ hA hB =>
    Finset.mem_compl.mp (Finset.mem_filter.mp hB).2.1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hA).2.1).1
  have hrev_ge : ∀ σ ∈ EvA ∪ EvB,
      v i2 ≤ revenue (secretaryMechanism k) (randomOrderProfile a d had v hv σ) := fun σ hσ => by
    rcases Finset.mem_union.mp hσ with hA | hB
    · obtain ⟨h1P, h2S⟩ := (Finset.mem_filter.mp hA).2
      simpa only [Equiv.apply_symm_apply] using (randomOrder_transition_bounds hk1 hkN ha had
        hv_mono hv σ (Finset.mem_filter.mp h1P).1
        (fun j _ => by simpa only [Equiv.apply_symm_apply] using fin_le_sub_one (by omega) (σ j))
        (Finset.mem_filter.mp h1P).2).2 (σ.symm i2) h2S fun h => hi12 (σ.symm.injective h).symm
    · obtain ⟨h1Sc, h2Q⟩ := (Finset.mem_filter.mp hB).2
      have hmax2 : ∀ j ∈ S, σ j ≤ σ (σ.symm i2) := fun j hj => (Equiv.apply_symm_apply σ i2).symm ▸
        Fin.le_def.mpr (Nat.le_sub_one_of_lt <| lt_of_le_of_ne (Nat.le_sub_one_of_lt (σ j).isLt)
          fun h => Finset.mem_compl.mp h1Sc (σ.eq_symm_apply.mpr (Fin.ext h : σ j = i1) ▸ hj))
      simpa only [Equiv.apply_symm_apply] using (randomOrder_accepting_bounds hk1 hkN ha had
        hv_mono hv σ (Finset.mem_filter.mp h2Q).1 hmax2 (Finset.mem_filter.mp h2Q).2
        (by simpa [S, mem_prefixFinset] using h1Sc)
        (by simpa only [Equiv.apply_symm_apply] using fin_le_sub_one (by omega) i2)).1
  have hcard : (EvA ∪ EvB).card = (P.card * (k - 1) + (N - k) * Q.card) * (N - 2).factorial := by
    rw [Finset.card_union_of_disjoint hdisjAB,
      card_perm_symm_pair_of_subset hi12 (Finset.filter_subset _ _),
      card_perm_symm_pair_of_disjoint hi12
        (disjoint_compl_left.mono_right (Finset.filter_subset _ _)),
      Finset.card_compl, Fintype.card_fin, card_prefixFinset hkN, ← Nat.add_mul]
  have hcoeff_le : piecewiseRevenueCoeff N k ≤ ((EvA ∪ EvB).card : ℝ) / (Nat.factorial N : ℝ) := by
    have hfac2 : N.factorial = N * (N - 1) * (N - 2).factorial := by
      rw [mul_assoc, show N - 2 = (N - 1) - 1 by omega,
        Nat.mul_factorial_pred (by omega), Nat.mul_factorial_pred (by omega)]
    have hP_pos : 1 ≤ P.card := Finset.one_le_card.mpr ⟨⟨k - 1, by omega⟩,
      Finset.mem_filter.mpr ⟨mem_prefixFinset.mpr (Nat.sub_lt hk1 zero_lt_one), had _⟩⟩
    rw [hcard, hfac2, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_right _ _ (by positivity)]
    simp only [piecewiseRevenueCoeff, show k ≠ 0 by omega, ↓reduceIte]
    split_ifs with hlt
    · rw [← Nat.cast_min]
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
      have hPQ := card_present_add_departed hkN d τ
      zify [hk1, hkN] at hPQ hP_pos ⊢
      rcases le_or_gt ((k : ℤ) - 1) ((N : ℤ) - k) with h | h
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    · rw [show k = N by omega, Nat.sub_self, zero_mul, add_zero, Nat.cast_mul,
        mul_div_mul_right _ _ (by exact_mod_cast (show N - 1 ≠ 0 by omega) :
          ((N - 1 : ℕ) : ℝ) ≠ 0)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hP_pos) (by positivity)
  exact (mul_le_mul_of_nonneg_right hcoeff_le (hv i2)).trans
    (card_div_mul_le_avg _ (fun σ => revenue_nonneg (secretaryMechanism_isNPT k) _) hrev_ge)

/-- Exact finite-`N` random-ordering VCG revenue bound for `Auction 3` when `2 * k ≤ N + 1`
(in particular for `k = ⌊N / e⌋`): expected revenue is at least
`(k * (k - 1) / (N * (N - 1))) * v (N - 2)`. -/
theorem expectedRevenue_ge {N T k : ℕ} (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ N + 1)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (((k * (k - 1) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) * v ⟨N - 2, by omega⟩ ≤
      expectedRevenue k a d had v hv := by
  have hkN : k < N := by omega
  have h := expectedRevenue_ge_piecewise hN2 hk1 hkN.le ha had hv_mono hv
  simp only [piecewiseRevenueCoeff, show k ≠ 0 by omega, ↓reduceIte, hkN] at h
  have hmin : ((k * (k - 1) : ℕ) : ℝ) ≤ (((k - 1) * (N - k + 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_comm k (k - 1) ▸ Nat.mul_le_mul_left (k - 1) (by omega) :
      k * (k - 1) ≤ (k - 1) * (N - k + 1))
  rwa [min_eq_left hmin] at h

/-! ### Theorem 16.23 (`⌊N / e⌋` Cutoff & Asymptotics) -/

private theorem exp_neg_one_sub_le_cutoff_div {N : ℕ} (hN : 1 ≤ N) :
    Real.exp (-1) - 1 / (N : ℝ) ≤ (auction3Cutoff N : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlt : (N : ℝ) / Real.exp 1 - 1 < (auction3Cutoff N : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) / Real.exp 1)
    unfold auction3Cutoff
    linarith
  rw [Real.exp_neg, ← one_div, le_div_iff₀ hNpos]
  have : (1 / Real.exp 1 - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) / Real.exp 1 - 1 := by field_simp
  linarith

private theorem one_le_auction3Cutoff {N : ℕ} (hN3 : 3 ≤ N) : 1 ≤ auction3Cutoff N := by
  unfold auction3Cutoff
  rw [Nat.one_le_floor_iff, le_div_iff₀ (Real.exp_pos 1)]
  calc 1 * Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    _ ≤ (N : ℝ) := by exact_mod_cast hN3

private theorem two_mul_auction3Cutoff_le (N : ℕ) : 2 * auction3Cutoff N ≤ N := by
  have he_gt := Real.exp_one_gt_d9
  have he_pos := Real.exp_pos 1
  have hle : ((auction3Cutoff N : ℕ) : ℝ) ≤ (N : ℝ) / Real.exp 1 := Nat.floor_le (by positivity)
  have h2le : (2 : ℝ) * (auction3Cutoff N : ℝ) ≤ (N : ℝ) := by
    have : (2 : ℝ) * ((N : ℝ) / Real.exp 1) ≤ (N : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ he_pos]
      nlinarith
    linarith
  exact_mod_cast h2le

/-- **Theorem 16.23 (Efficiency)** of [Parkes2007] (p. 427): with learning cutoff
`k = auction3Cutoff N = ⌊N / e⌋`, for every `N ≥ 3` and every adversary choice of `N` distinct
nonnegative values (`StrictMono v`) and `N` strictly ordered arrival windows, `Auction 3` achieves
expected social welfare at least `(1 / e - 1 / N) * v_max` (hence `e + o(1)`-competitive as
`N → ∞`). -/
theorem expectedWelfare_floor_ge {N T : ℕ} (hN3 : 3 ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (Real.exp (-1) - 1 / (N : ℝ)) * v ⟨N - 1, by omega⟩ ≤
      expectedWelfare (auction3Cutoff N) a d had v hv := by
  have h2k := two_mul_auction3Cutoff_le N
  exact (mul_le_mul_of_nonneg_right (le_min (exp_neg_one_sub_le_cutoff_div (by omega))
    (exp_neg_one_sub_le_cutoffValue_floor (by omega))) (hv _)).trans
      (expectedWelfare_ge (one_le_auction3Cutoff hN3) (by omega) ha had hv_mono hv)

/-- **Theorem 16.23 (VCG Revenue)** of [Parkes2007] (p. 427): with learning cutoff
`k = auction3Cutoff N = ⌊N / e⌋`, for every `N ≥ 3` and every adversary choice of `N` distinct
nonnegative values (`StrictMono v`) and `N` strictly ordered arrival windows, `Auction 3` achieves
expected revenue at least `(⌊N / e⌋ * (⌊N / e⌋ - 1) / (N * (N - 1))) * v (N - 2)` (hence
`e² + o(1)`-competitive against offline VCG revenue as `N → ∞`). -/
theorem expectedRevenue_floor_ge {N T : ℕ} (hN3 : 3 ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (((auction3Cutoff N * (auction3Cutoff N - 1) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) *
        v ⟨N - 2, by omega⟩ ≤
      expectedRevenue (auction3Cutoff N) a d had v hv :=
  expectedRevenue_ge (by omega) (one_le_auction3Cutoff hN3)
    (Nat.le_succ_of_le (two_mul_auction3Cutoff_le N)) ha had hv_mono hv

/-- Asymptotic VCG revenue guarantee of `Auction 3` ([Parkes2007], Theorem 16.23, p. 427):
the finite-`N` VCG revenue guarantee `⌊N / e⌋ * (⌊N / e⌋ - 1) / (N * (N - 1))` tends to
`1 / e² = exp (-2)` as `N → ∞`. -/
theorem tendsto_revenueRatio_floor :
    Filter.Tendsto
      (fun N : ℕ =>
        ((auction3Cutoff N * (auction3Cutoff N - 1) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (Real.exp (-2))) := by
  have hfloor_div :
      Filter.Tendsto (fun N : ℕ => (auction3Cutoff N : ℝ) / (N : ℝ)) Filter.atTop
        (nhds (Real.exp (-1))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => Real.exp (-1) - 1 / (N : ℝ)) (h := fun _ : ℕ => Real.exp (-1))
      (by simpa using
        (tendsto_const_nhds (x := Real.exp (-1))).sub tendsto_one_div_atTop_nhds_zero_nat)
      tendsto_const_nhds
      (Filter.eventually_ge_atTop 1 |>.mono fun _ hN => exp_neg_one_sub_le_cutoff_div hN)
      (Filter.eventually_ge_atTop 1 |>.mono fun N hN => by
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hle : (auction3Cutoff N : ℝ) ≤ (N : ℝ) / Real.exp 1 := Nat.floor_le (by positivity)
        rw [Real.exp_neg, ← one_div, div_le_iff₀ hNpos]
        linarith [show (1 / Real.exp 1) * (N : ℝ) = (N : ℝ) / Real.exp 1 by ring])
  have hfloor_sub :
      Filter.Tendsto (fun N : ℕ => ((auction3Cutoff N - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))
        Filter.atTop (nhds (Real.exp (-1))) := by
    have hq : Filter.Tendsto
        (fun N : ℕ => ((auction3Cutoff N : ℝ) / (N : ℝ) - 1 / (N : ℝ)) / (1 - 1 / (N : ℝ)))
        Filter.atTop (nhds (Real.exp (-1))) := by
      have h := (hfloor_div.sub tendsto_one_div_atTop_nhds_zero_nat).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat) (by norm_num)
      simpa only [Pi.div_def, sub_zero, div_one] using h
    refine hq.congr' (Filter.eventually_ge_atTop 3 |>.mono fun N hN => ?_)
    dsimp only
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show N ≠ 1 by omega))
    rw [Nat.cast_sub (one_le_auction3Cutoff hN), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    field_simp
  have hmul : Filter.Tendsto
      (fun N : ℕ => ((auction3Cutoff N : ℝ) / (N : ℝ)) *
        (((auction3Cutoff N - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (Real.exp (-2))) := by
    simpa [← Real.exp_add, show (-1 : ℝ) + -1 = -2 by norm_num] using hfloor_div.mul hfloor_sub
  refine hmul.congr' (Filter.eventually_ge_atTop 2 |>.mono fun N _ => ?_)
  push_cast
  ring

/-! ### `Binomial(N, 1/2)` Sample-Split Bounds -/

private theorem sum_choose_mul_sub {N : ℕ} (hN2 : 2 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), Nat.choose N k * (k * (N - k)) = N * (N - 1) * 2 ^ (N - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, mul_zero, add_zero,
    Finset.sum_range_succ', zero_mul, mul_zero, add_zero]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      Nat.choose (m + 2) (j + 1) * ((j + 1) * (m + 2 - (j + 1))) =
        (m + 2) * (m + 1) * Nat.choose m j := fun j _ => by
    have h1 : (j + 1) * Nat.choose (m + 2) (j + 1) = (m + 2) * Nat.choose (m + 1) j := by
      rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq (m + 1) j]
    have h2 : (m + 1 - j) * Nat.choose (m + 1) j = (m + 1) * Nat.choose m j := by
      rw [Nat.mul_comm, ← Nat.choose_mul_succ_eq m j, Nat.mul_comm]
    rw [show m + 2 - (j + 1) = m + 1 - j by omega]
    calc Nat.choose (m + 2) (j + 1) * ((j + 1) * (m + 1 - j))
        = ((j + 1) * Nat.choose (m + 2) (j + 1)) * (m + 1 - j) := by ring
      _ = (m + 2) * ((m + 1 - j) * Nat.choose (m + 1) j) := by
          rw [h1]
          ring
      _ = (m + 2) * (m + 1) * Nat.choose m j := by
          rw [h2]
          ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.sum_range_choose,
    show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]

private theorem expectedWelfare_ge_quad {N T k : ℕ} (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) * v ⟨N - 1, by omega⟩ ≤
      expectedWelfare k a d had v hv := by
  refine (mul_le_mul_of_nonneg_right ?_ (hv _)).trans (expectedWelfare_ge hk1 hkN ha had hv_mono hv)
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  rw [Nat.cast_mul, mul_div_mul_comm]
  refine le_min ?_ ?_
  · exact mul_le_of_le_one_right (by positivity)
      ((div_le_one hN1_pos).mpr (by exact_mod_cast (show N - k ≤ N - 1 by omega)))
  · rw [← successProb_cutoffRule_succ k N,
      successProb_cutoffRule (by omega : 2 ≤ k + 1) (by omega : k + 1 ≤ N)]
    push_cast
    rw [add_sub_cancel_right]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hlb : ∀ i ∈ Finset.Icc (k + 1) N, (1 : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((i : ℝ) - 1) :=
      fun i hi => by
        have h1 : (2 : ℝ) ≤ i := by
          have := (Finset.mem_Icc.mp hi).1
          exact_mod_cast (show 2 ≤ i by omega)
        have h2 : (i : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hi).2
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
    calc ((N - k : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)
        = (Finset.Icc (k + 1) N).card • ((1 : ℝ) / ((N - 1 : ℕ) : ℝ)) := by
          rw [Nat.card_Icc, show N + 1 - (k + 1) = N - k by omega, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ i ∈ Finset.Icc (k + 1) N, (1 : ℝ) / ((i : ℝ) - 1) := Finset.card_nsmul_le_sum _ _ _ hlb

private theorem sum_binomial_quad_eq_quarter {N : ℕ} (hN2 : 2 ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
        ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) *
          (((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) = (1 / 4 : ℝ) := by
  have hre :
      ∑ k ∈ Finset.range (N + 1),
          ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) *
            (((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) =
        ((∑ k ∈ Finset.range (N + 1), Nat.choose N k * (k * (N - k)) : ℕ) : ℝ) /
          ((2 : ℝ) ^ N * ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun _ _ => ?_
    push_cast
    ring
  rw [hre, sum_choose_mul_sub hN2, show (2 : ℝ) ^ N = 4 * (2 : ℝ) ^ (N - 2) by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    simp [pow_add]
    ring]
  push_cast
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hN1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
  field_simp

private theorem binomialSum_ge_of_coeff {N : ℕ} {c f : ℕ → ℝ} {val bound : ℝ} (hval : 0 ≤ val)
    (hbound : bound ≤ ∑ k ∈ Finset.range (N + 1), ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * c k)
    (hterm : ∀ k ∈ Finset.range (N + 1), c k * val ≤ f k) :
    bound * val ≤ ∑ k ∈ Finset.range (N + 1), ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * f k := by
  have hmul := mul_le_mul_of_nonneg_right hbound hval
  rw [Finset.sum_mul] at hmul
  exact hmul.trans (Finset.sum_le_sum fun k hk => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hterm k hk) (by positivity))

/-- **Binomial(`N, 1/2`) `Auction 3` is `4`-competitive for efficiency** for every `N ≥ 2`
(self-contained finite-`N` derivation inspired by [HajiaghayiKleinbergParkes2004]; locator not
verified against primary PDF): drawing cutoff `K ~ Binomial(N, 1/2)` independently of bids
preserves strong truthfulness for every realization (`secretaryMechanism_isDSICNoEarlyArrival`) and
guarantees expected welfare at least `(1 / 4) * v_max`. -/
theorem binomialExpectedWelfare_ge {N T : ℕ} (hN2 : 2 ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (1 / 4 : ℝ) * v ⟨N - 1, by omega⟩ ≤ binomialExpectedWelfare a d had v hv := by
  refine binomialSum_ge_of_coeff (hv _) (sum_binomial_quad_eq_quarter hN2).ge fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases (show k = 0 ∨ k = N ∨ (1 ≤ k ∧ k < N) by omega) with rfl | rfl | ⟨hk1, hklt⟩
  · simp only [zero_mul, Nat.cast_zero, zero_div, expectedWelfare]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => welfare_nonneg _ _) (Nat.cast_nonneg _)
  · simp only [Nat.sub_self, mul_zero, Nat.cast_zero, zero_div, zero_mul, expectedWelfare]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => welfare_nonneg _ _) (Nat.cast_nonneg _)
  · exact expectedWelfare_ge_quad hN2 hk1 hklt ha had hv_mono hv

/-- **Binomial(`N, 1/2`) `Auction 3` is `8`-competitive for VCG revenue** for every `N ≥ 2`
(self-contained finite-`N` derivation inspired by [HajiaghayiKleinbergParkes2004]; locator not
verified against primary PDF): guarantees expected revenue at least `(1 / 8) * v (N - 2)`. -/
theorem binomialExpectedRevenue_ge {N T : ℕ} (hN2 : 2 ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (1 / 8 : ℝ) * v ⟨N - 2, by omega⟩ ≤ binomialExpectedRevenue a d had v hv := by
  refine binomialSum_ge_of_coeff (c := piecewiseRevenueCoeff N) (hv _) ?_ fun k hk => ?_
  swap
  · have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [piecewiseRevenueCoeff, ↓reduceIte, zero_mul]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => revenue_nonneg (secretaryMechanism_isNPT 0) _)
        (Nat.cast_nonneg _)
    · exact expectedRevenue_ge_piecewise hN2 hkpos hkN ha had hv_mono hv
  rcases (show N = 2 ∨ N = 3 ∨ 4 ≤ N by omega) with rfl | rfl | hN4
  · simp [Finset.sum_range_succ, piecewiseRevenueCoeff]
    norm_num
  · simp [Finset.sum_range_succ, piecewiseRevenueCoeff]
    norm_num
  · have hpair : ∀ k ∈ Finset.range (N + 1),
        ((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) ≤
          piecewiseRevenueCoeff N k + piecewiseRevenueCoeff N (N - k) := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      wlog hkm : k ≤ N - k generalizing k
      · have hsym := this (N - k) (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
        rw [show N - (N - k) = k by omega, Nat.mul_comm, add_comm] at hsym
        exact hsym
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [zero_mul, Nat.cast_zero, zero_div]
        exact add_nonneg (piecewiseRevenueCoeff_nonneg N 0) (piecewiseRevenueCoeff_nonneg N N)
      · set m := N - k
        have hm1 : 1 ≤ m := by omega
        have hnat : k * m ≤ min (k * (k - 1)) ((k - 1) * (m + 1)) +
            min (m * (m - 1)) ((m - 1) * (k + 1)) := by
          by_cases hgap : k + 2 ≤ m
          · refine (le_min ?_ ?_).trans (Nat.le_add_left _ _)
            · exact Nat.mul_comm m (m - 1) ▸ Nat.mul_le_mul_right m (by omega)
            · zify [hm1] at hgap ⊢
              nlinarith
          · have hk2 : 2 ≤ k := by omega
            rw [min_eq_left (Nat.mul_comm k (k - 1) ▸ Nat.mul_le_mul_left (k - 1) (by omega)),
              min_eq_left (Nat.mul_comm m (m - 1) ▸ Nat.mul_le_mul_left (m - 1) (by omega))]
            zify [hkpos, hm1] at hk2 hkm hgap ⊢
            nlinarith
        simp only [piecewiseRevenueCoeff, show k ≠ 0 by omega, show k < N by omega,
          show m ≠ 0 by omega, show m < N by omega, ↓reduceIte, show N - k = m from rfl,
          show N - m = k by omega, ← Nat.cast_min, ← add_div, ← Nat.cast_add]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hnat) (by positivity)
    suffices h2 : (1 / 4 : ℝ) ≤ 2 * ∑ k ∈ Finset.range (N + 1),
        ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * piecewiseRevenueCoeff N k by linarith
    rw [two_mul]
    conv_rhs =>
      rhs
      rw [← Finset.sum_range_reflect (fun k =>
        ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * piecewiseRevenueCoeff N k) (N + 1)]
    rw [← Finset.sum_add_distrib, ← sum_binomial_quad_eq_quarter hN2]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show N + 1 - 1 - k = N - k by omega, Nat.choose_symm hkN, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hpair k hk) (by positivity)

end Cslib.GameTheory.OnlineMechanism
