/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.BalancedFlow.BipartiteNetwork
public import CslibFrontier.GameTheory.Market.BalancedFlow.Balanced
public import CslibFrontier.GameTheory.Market.BalancedFlow.DivideAndConquer
public import CslibFrontier.GameTheory.Market.BalancedFlow.TightSetSearch
public import CslibFrontier.GameTheory.Market.BalancedFlow.Rationality
import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equality networks, tight sets, balanced flows, and rational equilibria in linear Fisher markets

Umbrella module re-exporting the combinatorial network-flow infrastructure of the Devanur–
Papadimitriou–Saberi–Vazirani (DPSV) algorithm ([Vazirani2007], Chapter 5) and proving the main
balanced-flow characterization and divide-and-conquer correctness theorems:

* `BalancedFlow.BipartiteNetwork`: `FlowVertex`, `bipCap`, cut/neighborhood helpers, min-cut
  exchange lemmas, `IsBipFlow`/`RealFlow` bridge, `exists_nat_bipFlow`, and `MaxFlowQuery` oracle.
* `BalancedFlow.Balanced`: equality network `N(p)` (**Lemma 5.2**), tight sets and the Invariant
  (**Lemma 5.3**, `maximalTightSet`), and balanced-flow definitions.
* `BalancedFlow.DivideAndConquer`: `balancedFlowProgram` and
  `balancedFlowProgram_satisfiesPropertyOne`.
* `BalancedFlow.TightSetSearch`: `scaledSubnetwork`, `minTightRatio`, `findTightSetProgram`
  (**Lemmas 5.9–5.11**).
* `BalancedFlow.Rationality`: **Lemma 5.12** and **Theorem 5.1 part 4**.
* Main balanced-flow theorems in this module: `exists_isBalancedFlow`,
  `IsBalancedFlow.isMaxEqualityFlow`, **Lemma 5.4** (`surplus_eq_of_isBalancedFlow`),
  **Theorem 5.5** (`isBalancedFlow_iff_satisfiesPropertyOne`), and **Theorem 5.8**
  (`balancedFlowProgram_spec`).

## References

* [Vazirani2007]
-/

public section

namespace Cslib.GameTheory.Market.LinearFisherMarket

open Cslib.Algorithms.Lean.MaxFlow

universe u

section BalancedFlowTheorems

variable {I G : Type*} [Fintype I] [Fintype G]

/-- **Existence of a balanced flow**: for `p ≥ 0`, `N(p)` always admits a balanced flow. -/
theorem exists_isBalancedFlow {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) :
    ∃ f : G → I → ℝ, M.IsBalancedFlow p f := by
  let K : Set (G → I → ℝ) := {f | M.IsEqualityFlow p f}
  have hK_closed : IsClosed K := by
    have hK_eq : K =
        (⋂ g, ⋂ i, {f : G → I → ℝ | 0 ≤ f g i}) ∩
        (⋂ g, ⋂ i, {f : G → I → ℝ | ¬ M.IsEqualityEdge p i g → f g i = 0}) ∩
        (⋂ g, {f : G → I → ℝ | ∑ i : I, f g i ≤ p g * M.supply g}) ∩
        (⋂ i, {f : G → I → ℝ | ∑ g : G, f g i ≤ M.budget i}) := by
      ext f
      simp only [K, IsEqualityFlow, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      grind
    rw [hK_eq]
    refine (((isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun g => isClosed_iInter fun i => by
        by_cases hE : M.IsEqualityEdge p i g
        · simp [hE]
        · simpa [hE] using isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun i =>
      isCompact_Icc (a := (0 : ℝ)) (b := M.budget i)).of_isClosed_subset hK_closed
      fun f hf g _ i _ => ⟨hf.1 g i,
        (Finset.single_le_sum (fun g' _ => hf.1 g' i) (Finset.mem_univ g)).trans (hf.2.2.2 i)⟩
  obtain ⟨f, hfK, hfmin⟩ := hK_compact.exists_isMinOn
    ⟨0, fun _ _ => le_rfl, fun _ _ h => (lt_irrefl (0 : ℝ) h).elim,
      fun g => by simp [mul_nonneg (hp g) (M.supply_nonneg g)],
      fun i => by simp [M.budget_nonneg i]⟩
    (show Continuous M.surplusSqNorm by
      unfold surplusSqNorm surplus
      fun_prop).continuousOn
  exact ⟨f, hfK, fun f' hf' => isMinOn_iff.1 hfmin f' hf'⟩

/-- **Lemma 5.4** ([Vazirani2007], Section 5.7, p. 112): all balanced flows in `N(p)` have the
same buyer surplus vector. -/
theorem surplus_eq_of_isBalancedFlow {M : LinearFisherMarket I G} {p : G → ℝ}
    {f₁ f₂ : G → I → ℝ} (h₁ : M.IsBalancedFlow p f₁) (h₂ : M.IsBalancedFlow p f₂) :
    M.surplus f₁ = M.surplus f₂ := by
  let fmid : G → I → ℝ := fun g i => (f₁ g i + f₂ g i) / 2
  have hfmid : M.IsEqualityFlow p fmid :=
    ⟨fun g i => div_nonneg (add_nonneg (h₁.1.1 g i) (h₂.1.1 g i)) zero_le_two,
      fun g i hpos => (h₁.1.1 g i).eq_or_lt.elim (fun h0 => h₂.1.2.1 g i (by
        dsimp only [fmid] at hpos
        linarith)) (h₁.1.2.1 g i),
      fun g => by
        simp only [fmid, ← Finset.sum_div, Finset.sum_add_distrib]
        linarith [h₁.1.2.2.1 g, h₂.1.2.2.1 g],
      fun i => by
        simp only [fmid, ← Finset.sum_div, Finset.sum_add_distrib]
        linarith [h₁.1.2.2.2 i, h₂.1.2.2.2 i]⟩
  have hpara : ∑ i : I, (M.surplus f₁ i - M.surplus f₂ i) ^ 2 =
      2 * M.surplusSqNorm f₁ + 2 * M.surplusSqNorm f₂ - 4 * M.surplusSqNorm fmid := by
    simp only [surplusSqNorm, surplus, fmid, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum0 : ∑ i : I, (M.surplus f₁ i - M.surplus f₂ i) ^ 2 = 0 :=
    le_antisymm (by linarith [h₁.2 fmid hfmid, h₂.2 fmid hfmid])
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  ext i
  linarith [sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1
    hsum0 i (Finset.mem_univ i))]

private theorem exists_resChain_dir [DecidableEq I] {E : G → I → Prop} {a : G → ℝ} {b : I → ℝ}
    {f : G → I → ℝ} (hf : IsBipFlow Finset.univ Finset.univ a b E f)
    {j i : I} (hreach : Relation.ReflTransGen (fun u v => ∃ g : G, 0 < f g u ∧ E g v) j i) :
    ∃ (d : G → I → ℝ) (μ : ℝ), 0 < μ ∧
      (∀ g, ∑ x, d g x = 0) ∧
      (∀ x, ∑ g, d g x = (if i = x then 1 else 0) - (if j = x then 1 else 0)) ∧
      (∀ g x, ∀ ε, 0 ≤ ε → ε ≤ μ → 0 ≤ f g x + ε * d g x) ∧
      (∀ g x, 0 < d g x → E g x) := by
  classical
  by_cases hji : j = i
  · subst hji
    exact ⟨0, 1, one_pos, fun _ => by simp, fun _ => by simp,
      fun g x _ _ _ => by simpa using hf.1 g x, fun _ _ h => (lt_irrefl 0 h).elim⟩
  obtain ⟨path, hnodup, hhead, hlast, harcs⟩ := exists_nodup_list_of_reflTransGen hreach
  set L := path.consecutivePairs
  obtain ⟨g₀⟩ : Nonempty G := hreach.cases_head.elim (absurd · hji) fun ⟨_, ⟨g₀, _⟩, _⟩ => ⟨g₀⟩
  choose w hw using fun e : I × I =>
    if he : e ∈ L then (harcs e he).imp fun _ h _ => h else ⟨g₀, fun h => absurd h he⟩
  have hsucc {x v v' : I} (h : (x, v) ∈ L) (h' : (x, v') ∈ L) : v = v' :=
    congrArg Prod.snd (List.inj_on_of_nodup_map (f := Prod.fst)
      (hnodup.sublist (List.map_fst_consecutivePairs path ▸ List.dropLast_sublist path)) h h' rfl)
  let arc (g : G) (u v : I) : ℝ := if (u, v) ∈ L ∧ w (u, v) = g then 1 else 0
  let d (g : G) (x : I) : ℝ := ∑ v, arc g v x - ∑ v, arc g x v
  have harc_nn (g : G) (u v : I) : 0 ≤ arc g u v := by
    dsimp only [arc]
    split_ifs <;> norm_num
  have hL_ne : L.toFinset.Nonempty := (List.toFinset_nonempty_iff _).2
    (List.consecutivePairs_ne_nil_of_head?_ne_getLast? hji hhead hlast)
  let μ : ℝ := L.toFinset.inf' hL_ne fun e => f (w e) e.1
  have hout (g : G) (x : I) : μ * ∑ v, arc g x v ≤ f g x := by
    by_cases h : ∃ v, (x, v) ∈ L ∧ w (x, v) = g
    · obtain ⟨v, hv, rfl⟩ := h
      rw [Finset.sum_eq_single v (fun _ _ hv' => ite_eq_right_iff.2 fun h' =>
        absurd (hsucc h'.1 hv) hv') (by simp)]
      simpa [arc, hv] using Finset.inf'_le (fun e => f (w e) e.1) (List.mem_toFinset.2 hv)
    · rw [Finset.sum_eq_zero fun v _ => ite_eq_right_iff.2 fun h' => absurd ⟨v, h'⟩ h, mul_zero]
      exact hf.1 g x
  refine ⟨d, μ, (Finset.lt_inf'_iff _).2 fun e he => (hw e (List.mem_toFinset.1 he)).1,
    fun g => by
      simp only [d, Finset.sum_sub_distrib]
      rw [Finset.sum_comm, sub_self],
    fun x => ?_, fun g x ε hε0 hεμ => ?_, fun g x hpos => by_contra fun hE => ?_⟩
  · have harc (u v : I) : ∑ g, arc g u v = if (u, v) ∈ L then 1 else 0 := by
      by_cases h : (u, v) ∈ L <;> simp [arc, h]
    have h := congrArg (Int.cast : ℤ → ℝ) (sum_pathArcs_sign hnodup hhead hlast x)
    push_cast [apply_ite (Int.cast : ℤ → ℝ)] at h
    simp only [d, Finset.sum_sub_distrib] at h ⊢
    rw [Finset.sum_comm, Finset.sum_comm (f := fun g v => arc g x v)]
    simp only [harc]
    linarith
  · simp only [d, mul_sub]
    linarith [hout g x,
      mul_nonneg hε0 (Finset.sum_nonneg (s := Finset.univ) fun v _ => harc_nn g v x),
      mul_le_mul_of_nonneg_right hεμ
        (Finset.sum_nonneg (s := Finset.univ) fun v _ => harc_nn g x v)]
  · have hin : ∑ v, arc g v x = 0 :=
      Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.2 fun h => absurd (h.2 ▸ (hw _ h.1).2) hE
    dsimp only [d] at hpos
    linarith [Finset.sum_nonneg (s := Finset.univ) fun v _ => harc_nn g x v]

private theorem isBipFlow_add_scaled_dir {E : G → I → Prop} {a : G → ℝ} {b : I → ℝ}
    {f d : G → I → ℝ} {ε : ℝ} (hf : IsBipFlow Finset.univ Finset.univ a b E f) (hε : 0 < ε)
    (hnn : ∀ g x, 0 ≤ f g x + ε * d g x) (hE : ∀ g x, 0 < d g x → E g x)
    (hrow : ∀ g, ∑ x, f g x + ε * ∑ x, d g x ≤ a g)
    (hcol : ∀ x, ∑ g, f g x + ε * ∑ g, d g x ≤ b x) :
    IsBipFlow Finset.univ Finset.univ a b E fun g x => f g x + ε * d g x :=
  ⟨hnn, fun g x hpos => ⟨Finset.mem_univ _, Finset.mem_univ _,
    (hf.1 g x).lt_or_eq.elim (fun h => (hf.2.1 g x h).2.2) fun h0 =>
      hE g x (pos_of_mul_pos_right (by linarith) hε.le)⟩,
    fun g _ => by simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hrow g,
    fun x _ => by simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hcol x⟩

private theorem exists_shift_along_resChain {E : G → I → Prop} {a : G → ℝ} {b : I → ℝ}
    {f : G → I → ℝ} (hf : IsBipFlow Finset.univ Finset.univ a b E f)
    {j i : I} (hreach : Relation.ReflTransGen (fun u v => ∃ g : G, 0 < f g u ∧ E g v) j i)
    (hsurp : b j - ∑ g, f g j < b i - ∑ g, f g i) :
    ∃ f' : G → I → ℝ, IsBipFlow Finset.univ Finset.univ a b E f' ∧
      (∑ b' : I, (b b' - ∑ g, f' g b') ^ 2) < ∑ b' : I, (b b' - ∑ g, f g b') ^ 2 := by
  classical
  have hne_ji : j ≠ i := fun h => lt_irrefl _ (h ▸ hsurp)
  obtain ⟨d, μ, hμ, hd_good, hd_buyer, hd_nn, hd_E⟩ := exists_resChain_dir hf hreach
  let ε : ℝ := min (((b i - ∑ g, f g i) - (b j - ∑ g, f g j)) / 2) μ
  have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.2 hsurp)) hμ
  have hε_gap : ε ≤ ((b i - ∑ g, f g i) - (b j - ∑ g, f g j)) / 2 := min_le_left _ _
  let f' : G → I → ℝ := fun g x => f g x + ε * d g x
  have hf'_sum (x : I) : ∑ g : G, f' g x =
      (∑ g : G, f g x) + ε * ((if i = x then 1 else 0) - (if j = x then 1 else 0)) := by
    simp only [f', Finset.sum_add_distrib, ← Finset.mul_sum, hd_buyer x]
  refine ⟨f', isBipFlow_add_scaled_dir hf hε_pos
    (fun g x => hd_nn g x ε hε_pos.le (min_le_right _ _)) hd_E
    (fun g => by
      rw [hd_good g, mul_zero, add_zero]
      exact hf.2.2.1 g (Finset.mem_univ g))
    (fun x => by
      have hj := hf.2.2.2 j (Finset.mem_univ j)
      have hx := hf.2.2.2 x (Finset.mem_univ x)
      rw [hd_buyer x]
      split_ifs <;> subst_vars <;> first | exact absurd rfl hne_ji | linarith), ?_⟩
  have hdiff : (∑ x : I, (b x - ∑ g, f' g x) ^ 2) - ∑ x : I, (b x - ∑ g, f g x) ^ 2 =
      2 * ε * (ε - ((b i - ∑ g, f g i) - (b j - ∑ g, f g j))) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add j i hne_ji]
    · simp only [hf'_sum, ↓reduceIte, hne_ji, hne_ji.symm, zero_sub, sub_zero, mul_neg, mul_one]
      ring
    · intro x hx
      simp only [hf'_sum, Ne.symm hx.1, Ne.symm hx.2, ↓reduceIte, sub_self, mul_zero, add_zero]
  linarith [mul_neg_of_pos_of_neg (by linarith : 0 < 2 * ε)
    (by linarith : ε - (b i - ∑ g, f g i - (b j - ∑ g, f g j)) < 0)]

private theorem exists_augment_from_good [DecidableEq I] {M : LinearFisherMarket I G} {p : G → ℝ}
    {f : G → I → ℝ} (hf : M.IsEqualityFlow p f) {g₀ : G} (hg₀ : ∑ b, f g₀ b < p g₀ * M.supply g₀)
    {b₀ i : I} (hE₀ : M.IsEqualityEdge p b₀ g₀) (hreach : M.ResidualReachable p f b₀ i)
    (hsi : ∑ g, f g i < M.budget i) :
    ∃ (f₂ : G → I → ℝ) (ε : ℝ), M.IsEqualityFlow p f₂ ∧ 0 < ε ∧ ε ≤ M.surplus f i ∧
      ∀ x : I, ∑ g : G, f₂ g x = (∑ g : G, f g x) + if i = x then ε else 0 := by
  classical
  obtain ⟨d, μ, hμ, hd_good, hd_buyer, hd_nn, hd_E⟩ :=
    exists_resChain_dir ((isEqualityFlow_iff_isBipFlow M p f).1 hf) hreach
  let ε : ℝ := min (min (p g₀ * M.supply g₀ - ∑ b, f g₀ b) (M.surplus f i)) μ
  have hε_pos : 0 < ε := lt_min (lt_min (sub_pos.2 hg₀) (sub_pos.2 hsi)) hμ
  have hε_g : ε ≤ p g₀ * M.supply g₀ - ∑ b, f g₀ b := (min_le_left _ _).trans (min_le_left _ _)
  have hε_i : ε ≤ M.surplus f i := (min_le_left _ _).trans (min_le_right _ _)
  let d' : G → I → ℝ := fun g x => d g x + if g = g₀ ∧ x = b₀ then 1 else 0
  have hd'_good (g : G) : ∑ x, d' g x = if g = g₀ then 1 else 0 := by
    simp only [d', Finset.sum_add_distrib, hd_good g, zero_add]
    by_cases hg : g = g₀ <;> simp [hg]
  have hd'_buyer (x : I) : ∑ g, d' g x = if i = x then 1 else 0 := by
    have hite : (∑ g : G, if g = g₀ ∧ x = b₀ then (1 : ℝ) else 0) = if b₀ = x then 1 else 0 := by
      by_cases hx : b₀ = x <;> simp [hx, eq_comm (a := x) (b := b₀)]
    simp only [d', Finset.sum_add_distrib, hd_buyer x, hite]
    ring
  refine ⟨fun g x => f g x + ε * d' g x, ε,
    (isEqualityFlow_iff_isBipFlow M p _).2 <| isBipFlow_add_scaled_dir (d := d')
      ((isEqualityFlow_iff_isBipFlow M p f).1 hf) hε_pos
      (fun g x => by
        dsimp only [d']
        rw [mul_add, ← add_assoc]
        exact add_nonneg (hd_nn g x ε hε_pos.le (min_le_right _ _)) (by split_ifs <;> linarith))
      (fun g x hpos => if h : g = g₀ ∧ x = b₀ then h.1 ▸ h.2 ▸ hE₀
        else hd_E g x (by simpa [d', h] using hpos))
      (fun g => by
        rw [hd'_good g]
        split_ifs with h <;> subst_vars <;> linarith [hf.2.2.1 g])
      (fun x => by
        rw [hd'_buyer x]
        split_ifs with h
        · subst h
          linarith [hε_i, show M.surplus f i = M.budget i - ∑ g, f g i from rfl]
        · linarith [hf.2.2.2 x]),
    hε_pos, hε_i, fun x => by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd'_buyer x]
      split_ifs <;> ring⟩

/-- Every balanced flow in `N(p)` is a maximum flow in `N(p)` ([Vazirani2007], Section 5.7). -/
theorem IsBalancedFlow.isMaxEqualityFlow {M : LinearFisherMarket I G} {p : G → ℝ}
    (hp : ∀ g, 0 ≤ p g) {f : G → I → ℝ} (hbal : M.IsBalancedFlow p f) :
    M.IsMaxEqualityFlow p f := by
  classical
  have _ := hp
  refine ⟨hbal.1, fun f' hf' => ?_⟩
  let B_reach : Finset I := Finset.univ.filter fun i =>
    ∃ g₀, ∑ b, f g₀ b < p g₀ * M.supply g₀ ∧ ∃ b₀, M.IsEqualityEdge p b₀ g₀ ∧
      M.ResidualReachable p f b₀ i
  let G_reach : Finset G := Finset.univ.filter fun g =>
    ∑ b, f g b < p g * M.supply g ∨ ∃ i ∈ B_reach, 0 < f g i
  have hB_sat (i : I) (hi : i ∈ B_reach) : ∑ g : G, f g i = M.budget i := by
    refine le_antisymm (hbal.1.2.2.2 i) (not_lt.1 fun hsi => ?_)
    obtain ⟨g₀, hg₀, b₀, hE₀, hreach⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨f₂, ε, hf₂, hε_pos, hε_i, hf₂_sum⟩ :=
      exists_augment_from_good hbal.1 hg₀ hE₀ hreach hsi
    have hdiff : M.surplusSqNorm f₂ - M.surplusSqNorm f =
        (M.surplus f i - ε) ^ 2 - (M.surplus f i) ^ 2 := by
      simp only [surplusSqNorm, surplus, hf₂_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
      simp only [↓reduceIte]
      ring
    exact not_lt_of_ge (hbal.2 f₂ hf₂) (by nlinarith [sub_pos.2 hsi])
  have hclosed : ∀ g ∈ G_reach, ∀ i, M.IsEqualityEdge p i g → i ∈ B_reach := fun g hg i hE => by
    rcases (Finset.mem_filter.1 hg).2 with hslack | ⟨j, hj, hpos⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, g, hslack, i, hE, .refl⟩
    · obtain ⟨g₀, hg₀, b₀, hE₀, hreach⟩ := (Finset.mem_filter.1 hj).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, g₀, hg₀, b₀, hE₀, hreach.tail ⟨g, hpos, hE⟩⟩
  have hout_sat : ∑ g ∈ G_reachᶜ, ∑ i : I, f' g i ≤ ∑ g ∈ G_reachᶜ, ∑ i : I, f g i :=
    Finset.sum_le_sum fun g hg => (hf'.2.2.1 g).trans (not_lt.1 fun h =>
      Finset.mem_compl.1 hg (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl h⟩))
  have hin_le : ∑ g ∈ G_reach, ∑ i : I, f' g i ≤ ∑ g ∈ G_reach, ∑ i : I, f g i := by
    have hf_eq := ((isEqualityFlow_iff_isBipFlow M p f).1 hbal.1).sum_spent_eq_of_closed
      (Finset.subset_univ G_reach) (H := B_reach)
      (fun g _ i hi hpos => Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ⟨i, hi, hpos⟩⟩)
      (fun g hg i hpos => hclosed g hg i (hbal.1.2.1 g i hpos))
    have h1 : ∑ g ∈ G_reach, ∑ i : I, f' g i = ∑ i ∈ B_reach, ∑ g ∈ G_reach, f' g i := by
      rw [Finset.sum_comm (s := B_reach)]
      exact Finset.sum_congr rfl fun g hg =>
        (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => le_antisymm
          (not_lt.1 fun hpos => hi (hclosed g hg i (hf'.2.1 g i hpos))) (hf'.1 g i)).symm
    have h2 : ∑ i ∈ B_reach, ∑ g ∈ G_reach, f' g i ≤ ∑ i ∈ B_reach, ∑ g : G, f g i :=
      Finset.sum_le_sum fun i hi => (Finset.sum_le_univ_sum_of_nonneg fun g => hf'.1 g i).trans
        ((hf'.2.2.2 i).trans_eq (hB_sat i hi).symm)
    linarith
  unfold flowValue
  rw [← Finset.sum_add_sum_compl G_reach, ← Finset.sum_add_sum_compl G_reach]
  linarith

private theorem sum_sq_le_of_upper_tail_le {γ γ' : I → ℝ} (hγ_nn : ∀ i, 0 ≤ γ i)
    (htail : ∀ c : ℝ, 0 < c →
      ∑ i ∈ Finset.univ.filter (fun i => c ≤ γ i), γ i ≤
        ∑ i ∈ Finset.univ.filter (fun i => c ≤ γ i), γ' i) :
    ∑ i : I, (γ i) ^ 2 ≤ ∑ i : I, (γ' i) ^ 2 := by
  classical
  have haux : ∀ n (g : I → ℝ), (Finset.univ.filter (0 < g ·)).card = n → (∀ i, 0 ≤ g i) →
      (∀ c : ℝ, 0 < c → 0 ≤ ∑ i ∈ Finset.univ.filter (c ≤ g ·), (γ' i - γ i)) →
      0 ≤ ∑ i : I, g i * (γ' i - γ i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro g hn hg htail_g
      rcases (Finset.univ.filter (0 < g ·)).eq_empty_or_nonempty with hT | hTne
      · exact (Finset.sum_eq_zero fun i _ => by
          have h0 : g i = 0 := (hg i).eq_or_lt.elim Eq.symm fun h =>
            (Finset.eq_empty_iff_forall_notMem.1 hT i
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)).elim
          simp [h0]).ge
      obtain ⟨i₀, hi₀, hm⟩ := (Finset.univ.filter (0 < g ·)).exists_min_image g hTne
      have hm_pos : 0 < g i₀ := (Finset.mem_filter.1 hi₀).2
      let g₁ : I → ℝ := fun i => max 0 (g i - g i₀)
      have hsub : Finset.univ.filter (0 < g₁ ·) ⊂ Finset.univ.filter (0 < g ·) :=
        (Finset.ssubset_iff_of_subset fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g₁, lt_max_iff,
            lt_self_iff_false, false_or] at hi ⊢
          linarith).2 ⟨i₀, hi₀, by simp [g₁]⟩
      have hih := ih _ (hn ▸ Finset.card_lt_card hsub) g₁ rfl
        (fun _ => le_max_left 0 _) fun c hc => by
          have : Finset.univ.filter (c ≤ g₁ ·) = Finset.univ.filter (c + g i₀ ≤ g ·) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, g₁, le_max_iff]
            exact ⟨fun h => by rcases h with h | h <;> linarith, fun h => Or.inr (by linarith)⟩
          exact this ▸ htail_g (c + g i₀) (by linarith)
      have hsplit : ∑ i : I, g i * (γ' i - γ i) = ∑ i : I, g₁ i * (γ' i - γ i) +
          g i₀ * ∑ i ∈ Finset.univ.filter (g i₀ ≤ g ·), (γ' i - γ i) := by
        rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : g i₀ ≤ g i
        · simp only [g₁, h, ↓reduceIte, max_eq_right (sub_nonneg.2 h)]
          ring
        · have h0 : g i = 0 := (hg i).eq_or_lt.elim Eq.symm fun hpos =>
            absurd (hm i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩)) h
          simp [g₁, h0, not_le.2 hm_pos, max_eq_left (neg_nonpos.2 hm_pos.le)]
      exact hsplit ▸ add_nonneg hih (mul_nonneg hm_pos.le (htail_g _ hm_pos))
  have hinner := haux _ γ rfl hγ_nn fun c hc => by
    rw [Finset.sum_sub_distrib, sub_nonneg]
    exact htail c hc
  have hsq : (∑ i : I, (γ' i) ^ 2) - ∑ i : I, (γ i) ^ 2 =
      2 * (∑ i : I, γ i * (γ' i - γ i)) + ∑ i : I, (γ' i - γ i) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (γ' i - γ i)]

/-- **Theorem 5.5** ([Vazirani2007], Section 5.7, pp. 112–113): a maximum equality money flow `f` in
`N(p)` is balanced iff it satisfies Property 1 (`M.SatisfiesPropertyOne p f`). -/
theorem isBalancedFlow_iff_satisfiesPropertyOne {M : LinearFisherMarket I G} {p : G → ℝ}
    {f : G → I → ℝ} (hfmax : M.IsMaxEqualityFlow p f) :
    M.IsBalancedFlow p f ↔ M.SatisfiesPropertyOne p f := by
  classical
  refine ⟨fun hbal j i hsurp hreach =>
    let ⟨f', hf', hlt⟩ := exists_shift_along_resChain
      ((isEqualityFlow_iff_isBipFlow M p f).1 hbal.1) hreach hsurp
    not_lt_of_ge (hbal.2 f' ((isEqualityFlow_iff_isBipFlow M p f').2 hf')) hlt,
    fun hprop => ⟨hfmax.1, fun f' hf' =>
      sum_sq_le_of_upper_tail_le (fun i => sub_nonneg.2 (hfmax.1.2.2.2 i)) fun c hc => ?_⟩⟩
  let U : Finset I := Finset.univ.filter fun i => c ≤ M.surplus f i
  let G' : Finset G := Finset.univ.filter fun g => ∃ i ∈ U, M.IsEqualityEdge p i g
  have hsat : ∀ g ∈ G', ∑ b : I, f g b = p g * M.supply g := fun g hg =>
    le_antisymm (hfmax.1.2.2.1 g) (not_lt.1 fun hslack => by
      obtain ⟨i, hiU, hE⟩ := (Finset.mem_filter.1 hg).2
      obtain ⟨f'', δ, hf'', hδ_pos, -, hf''_sum⟩ := exists_augment_from_good hfmax.1 hslack hE .refl
        (sub_pos.1 (hc.trans_le (Finset.mem_filter.1 hiU).2))
      have hval_inc : flowValue f'' = flowValue f + δ := by
        rw [flowValue, Finset.sum_comm, Finset.sum_congr rfl fun x _ => hf''_sum x,
          Finset.sum_add_distrib, ← Finset.sum_comm]
        simp [flowValue]
      linarith [hfmax.2 f'' hf''])
  have hin {h : G → I → ℝ} (hh : M.IsEqualityFlow p h) :
      ∀ g ∈ Finset.univ, ∀ i ∈ U, 0 < h g i → g ∈ G' := fun g _ i hi hpos =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, hh.2.1 g i hpos⟩
  have hspent_le : ∑ i ∈ U, ∑ g : G, f' g i ≤ ∑ i ∈ U, ∑ g : G, f g i :=
    (((isEqualityFlow_iff_isBipFlow M p f').1 hf').sum_spent_le_of_closed
      (Finset.subset_univ _) (hin hf')).trans
      ((Finset.sum_le_sum fun g hg => (hf'.2.2.1 g).trans_eq (hsat g hg).symm).trans_eq
        (((isEqualityFlow_iff_isBipFlow M p f).1 hfmax.1).sum_spent_eq_of_closed
          (Finset.subset_univ _) (hin hfmax.1) fun g hg j hpos => by_contra fun hj => by
            obtain ⟨i, hiU, hE⟩ := (Finset.mem_filter.1 hg).2
            have hlt : M.surplus f j < c :=
              not_le.1 fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            exact hprop j i (by linarith [(Finset.mem_filter.1 hiU).2])
              (.single ⟨g, hpos, hE⟩)).symm)
  change ∑ i ∈ U, M.surplus f i ≤ ∑ i ∈ U, M.surplus f' i
  simp only [surplus, Finset.sum_sub_distrib]
  linarith

/-- **Theorem 5.8 (together with Lemmas 5.6 and 5.7)** ([Vazirani2007], Section 5.7.1,
pp. 113–115): when `N(p)` satisfies the Invariant at nonnegative prices `p`,
`M.balancedFlowProgram p` evaluated with any valid max-flow oracle outputs a balanced maximum flow
in `N(p)` while making at most `Fintype.card G` max-flow oracle calls. -/
theorem balancedFlowProgram_spec {I G : Type u} [Fintype I] [Fintype G]
    [DecidableEq I] [DecidableEq G] {M : LinearFisherMarket I G} {p : G → ℝ}
    (hp : ∀ g, 0 ≤ p g) (hinv : M.SatisfiesInvariant p)
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (horacle : IsValidMaxFlowOracle oracle) :
    let f := (M.balancedFlowProgram p).eval oracle
    M.IsMaxEqualityFlow p f ∧
      M.IsBalancedFlow p f ∧
      (M.balancedFlowProgram p).countQueries oracle ≤ Fintype.card G :=
  let ⟨hmax, hprop, hq⟩ := balancedFlowProgram_satisfiesPropertyOne hp hinv horacle
  ⟨hmax, (isBalancedFlow_iff_satisfiesPropertyOne hmax).2 hprop, hq⟩

end BalancedFlowTheorems

end Cslib.GameTheory.Market.LinearFisherMarket
