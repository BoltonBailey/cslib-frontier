/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.DepthReduction
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Nat.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Depth reduction for Valiant series-parallel DAGs

This module proves the combinatorial depth-reduction step for Valiant series-parallel DAGs, lifted
to Valiant series-parallel circuits in `CslibFrontier.Computability.Circuit.ValiantSeriesParallel`
and to the conditional `¬NSETH` lower bound in
`CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB` (after
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1(2); [Valiant1977] is paywalled and
uninspected locally, so no internal theorem locator in [Valiant1977] is claimed).

A directed edge set `E` admits a *Valiant series-parallel labeling* (`IsValiantSPLabeling`) when
there is a (not necessarily injective) vertex labeling `ℓ : V → ℕ` that strictly increases along
every edge and has no crossing pair of edges `ℓ e₁.1 < ℓ e₂.1 < ℓ e₁.2 < ℓ e₂.2`. This class is
incomparable with undirected Duffin two-terminal series-parallel graphs (treewidth at most `2`):
non-injective level labelings capture arbitrarily large synchronous layers such as `K_{m, m}`,
whereas the 4-vertex path with two crossing chords (whose underlying undirected graph is the
diamond graph `K_4 - {0, 3}`) admits no `IsValiantSPLabeling`.

`IsValiantSPLabeling.exists_sdiff_grading` proves the depth-reduction step for such graphs: for
every `k ≥ 1`, removing at most `1 / k` of the edges leaves a grading
`Cslib.IsGrading (E \ F) (2 ^ k - 1) g` into `2 ^ k - 1` levels. Because `g` takes values in
`{0, …, 2 ^ k - 2}` and strictly increases along every edge of `E \ F`, every directed path in
`E \ F` visits at most `2 ^ k - 1` vertices and traverses at most `2 ^ k - 2` edges, bounding the
residual DAG depth independently of the initial height of `ℓ`.

The proof here is self-contained and works purely over `ℕ` via modulo-`(2 ^ k - 1)` doubling:
1. Project `E` onto a weighted non-crossing interval table on `[0, M]`.
2. Split any interval `[a, b]` with `a + 1 < b` at an endpoint `m` of a longest strictly interior
   supported interval so no remaining supported interval straddles `m`.
3. By strong induction on `b - a`, build a family of assignments indexed by
   `(j, x) : Fin k × Fin (2 ^ k - 1)` mapping `a ↦ x` and `b ↦ (x + 2 ^ j) mod (2 ^ k - 1)`
   whose total edge violation cost across all `k * (2 ^ k - 1)` choices is at most
   `(2 ^ k - 1) * #E`, then apply pigeonhole.

## Main definitions

* `Cslib.IsValiantSPLabeling`: a strictly edge-increasing, non-crossing `ℕ`-labeling of a directed
  edge set.

## Main results

* `Cslib.IsValiantSPLabeling.exists_sdiff_grading`: combinatorial depth-reduction lemma for
  Valiant series-parallel DAGs; removing at most `1 / k` of the edges leaves a `(2 ^ k - 1)`-level
  grading (`Cslib.IsGrading`), bounding every remaining directed path to at most `2 ^ k - 1`
  vertices (`2 ^ k - 2` edges).

## References

* [L. G. Valiant, *Graph-Theoretic Arguments in Low-Level Complexity*][Valiant1977] (paywalled;
  uninspected locally, historical credit only)
* [M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider,
  *Nondeterministic Extensions of the Strong Exponential Time Hypothesis and Consequences for
  Non-reducibility*][CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016]
-/

public section

namespace Cslib

open Finset

/-- A vertex labeling `ℓ : V → ℕ` is a *Valiant series-parallel labeling* of a directed edge set
`E` if `ℓ` strictly increases along every edge and no two edges cross in the `ℓ`-order. -/
@[expose] def IsValiantSPLabeling {V : Type*} (E : Finset (V × V)) (ℓ : V → ℕ) : Prop :=
  (∀ e ∈ E, ℓ e.1 < ℓ e.2) ∧
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ (ℓ e₁.1 < ℓ e₂.1 ∧ ℓ e₂.1 < ℓ e₁.2 ∧ ℓ e₁.2 < ℓ e₂.2)

namespace IsValiantSPLabeling

/-- A Valiant series-parallel labeling restricts to any subset of edges. -/
theorem mono {V : Type*} {E₁ E₂ : Finset (V × V)} {ℓ : V → ℕ}
    (h : IsValiantSPLabeling E₂ ℓ) (hsub : E₁ ⊆ E₂) : IsValiantSPLabeling E₁ ℓ :=
  ⟨fun e he => h.1 e (hsub he), fun e₁ he₁ e₂ he₂ => h.2 e₁ (hsub he₁) e₂ (hsub he₂)⟩

/-! ### Non-crossing interval weights and splitting -/

private def NonCrossing (w : ℕ → ℕ → ℕ) : Prop :=
  ∀ u₁ v₁ u₂ v₂, 0 < w u₁ v₁ → 0 < w u₂ v₂ → ¬ (u₁ < u₂ ∧ u₂ < v₁ ∧ v₁ < v₂)

private def intervalPairs (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Icc a b ×ˢ Icc a b).filter fun p => p.1 < p.2

private theorem mem_intervalPairs {a b : ℕ} {p : ℕ × ℕ} :
    p ∈ intervalPairs a b ↔ a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b := by
  simp only [intervalPairs, mem_filter, mem_product, mem_Icc]
  omega

private theorem intervalPairs_succ (a : ℕ) :
    intervalPairs a (a + 1) = {(a, a + 1)} := by
  ext ⟨u, v⟩
  simp only [mem_intervalPairs, mem_singleton, Prod.mk.injEq]
  omega

private theorem sum_intervalPairs_split {f : ℕ × ℕ → ℕ} {a m b : ℕ}
    (ham : a < m) (hmb : m < b)
    (hzero : ∀ p ∈ intervalPairs a b, p ≠ (a, b) → p.1 < m → m < p.2 → f p = 0) :
    ∑ p ∈ intervalPairs a b, f p =
      f (a, b) + ∑ p ∈ intervalPairs a m, f p + ∑ p ∈ intervalPairs m b, f p := by
  let U : Finset (ℕ × ℕ) := insert (a, b) (intervalPairs a m ∪ intervalPairs m b)
  have hsub : U ⊆ intervalPairs a b := fun p hp => by
    simp only [U, mem_insert, mem_union, mem_intervalPairs] at hp ⊢
    rcases hp with rfl | _ | _ <;> omega
  rw [← sum_subset hsub fun p hp hpU => by
      simp only [U, mem_insert, mem_union, mem_intervalPairs, not_or] at hpU
      have := mem_intervalPairs.1 hp
      exact hzero p hp hpU.1 (by omega) (by omega),
    sum_insert (by simp only [mem_union, mem_intervalPairs]; omega),
    sum_union (disjoint_left.2 fun p h1 h2 => by simp only [mem_intervalPairs] at h1 h2; omega),
    add_assoc]

private theorem exists_nonCrossing_split {w : ℕ → ℕ → ℕ} (hw : NonCrossing w)
    {a b : ℕ} (hab : a + 1 < b) :
    ∃ m, a < m ∧ m < b ∧
      ∀ p ∈ intervalPairs a b, p ≠ (a, b) → p.1 < m → m < p.2 → w p.1 p.2 = 0 := by
  let S : Finset (ℕ × ℕ) := (intervalPairs a b).filter fun p => p ≠ (a, b) ∧ 0 < w p.1 p.2
  by_cases hS : S.Nonempty
  · obtain ⟨⟨u, v⟩, huvS, hmax⟩ := exists_max_image S (fun p => p.2 - p.1) hS
    obtain ⟨huv_mem, huv_ne, huv_pos⟩ := mem_filter.1 huvS
    have huv := mem_intervalPairs.1 huv_mem
    refine ⟨if a < u then u else v, by split_ifs <;> omega,
      by split_ifs <;>
        [omega; exact lt_of_le_of_ne huv.2.2 fun h => huv_ne (Prod.ext (by omega) h)],
      fun p hp hpne hpm hmp => by_contra fun hw0 => ?_⟩
    have hp_le := hmax p (mem_filter.2 ⟨hp, hpne, Nat.pos_of_ne_zero hw0⟩)
    have hpb := mem_intervalPairs.1 hp
    split_ifs at hpm hmp
    · exact hw p.1 p.2 u v (Nat.pos_of_ne_zero hw0) huv_pos ⟨hpm, hmp, by omega⟩
    · exact hw u v p.1 p.2 huv_pos (Nat.pos_of_ne_zero hw0) ⟨by omega, hpm, hmp⟩
  · exact ⟨a + 1, by omega, hab, fun p hp hpne _ _ =>
      by_contra fun hw0 => hS ⟨p, mem_filter.2 ⟨hp, hpne, Nat.pos_of_ne_zero hw0⟩⟩⟩

/-! ### Modulo-`(2 ^ k - 1)` doubling arithmetic -/

private theorem two_pow_pred_pos {k : ℕ} (hk : 1 ≤ k) : 0 < 2 ^ k - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))

private theorem two_pow_le_two_pow_sub_one {k : ℕ} {j : Fin k} :
    2 ^ j.val ≤ 2 ^ k - 1 := by
  have h1 : 2 ^ j.val * 2 ≤ 2 ^ k := (pow_succ 2 j.val) ▸ Nat.pow_le_pow_right (by omega) j.isLt
  have h2 : 0 < 2 ^ j.val := Nat.pow_pos (by omega)
  omega

private def prevJ {k : ℕ} (hk : 1 ≤ k) : Fin k ≃ Fin k where
  toFun j := ⟨(j.val + (k - 1)) % k, Nat.mod_lt _ hk⟩
  invFun j := ⟨(j.val + 1) % k, Nat.mod_lt _ hk⟩
  left_inv j := Fin.ext <| by
    dsimp only
    rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel hk, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]
  right_inv j := Fin.ext <| by
    dsimp only
    rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_cancel' hk, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]

private def step {k : ℕ} (hk : 1 ≤ k) (j : Fin k) : Fin (2 ^ k - 1) ≃ Fin (2 ^ k - 1) where
  toFun x := ⟨(x.val + 2 ^ j.val) % (2 ^ k - 1), Nat.mod_lt _ (two_pow_pred_pos hk)⟩
  invFun y := ⟨(y.val + (2 ^ k - 1 - 2 ^ j.val)) % (2 ^ k - 1),
    Nat.mod_lt _ (two_pow_pred_pos hk)⟩
  left_inv x := Fin.ext <| by
    dsimp only
    rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_cancel' two_pow_le_two_pow_sub_one,
      Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  right_inv y := Fin.ext <| by
    dsimp only
    rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel two_pow_le_two_pow_sub_one,
      Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]

private theorem step_prevJ_step_prevJ {k : ℕ} (hk : 1 ≤ k) (j : Fin k) (x : Fin (2 ^ k - 1)) :
    step hk (prevJ hk j) (step hk (prevJ hk j) x) = step hk j x := by
  ext
  have hdbl {m : ℕ} (hm : 1 ≤ m) : 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
    rw [← mul_two, ← pow_succ, Nat.sub_add_cancel hm]
  simp only [step, prevJ, Equiv.coe_fn_mk, Nat.mod_add_mod, add_assoc]
  by_cases hj : j.val = 0
  · have h1 := Nat.one_le_pow k 2 (by omega)
    rw [hj, zero_add, Nat.mod_eq_of_lt (show k - 1 < k by omega), pow_zero, hdbl hk,
      show x.val + 2 ^ k = x.val + 1 + (2 ^ k - 1) by omega, Nat.add_mod_right]
  · rw [show j.val + (k - 1) = (j.val - 1) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show j.val - 1 < k by omega), hdbl (by omega)]

private theorem step_le_iff {k : ℕ} (hk : 1 ≤ k) (j : Fin k) (x : Fin (2 ^ k - 1)) :
    step hk j x ≤ x ↔ 2 ^ k - 1 - 2 ^ j.val ≤ x.val := by
  have hle : 2 ^ j.val ≤ 2 ^ k - 1 := two_pow_le_two_pow_sub_one
  have hpos : 0 < 2 ^ j.val := Nat.pow_pos (by omega)
  have hx := x.isLt
  simp only [step, Equiv.coe_fn_mk, Fin.le_def]
  by_cases hlt : x.val + 2 ^ j.val < 2 ^ k - 1
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem card_filter_step_le {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    #{x : Fin (2 ^ k - 1) | step hk j x ≤ x} = 2 ^ j.val := by
  simp only [step_le_iff, ForMathlib.Fin.card_filter_le_val]
  exact Nat.sub_sub_self two_pow_le_two_pow_sub_one

private theorem sum_step_le_const {k : ℕ} (hk : 1 ≤ k) (c : ℕ) :
    ∑ j : Fin k, ∑ x : Fin (2 ^ k - 1), (if step hk j x ≤ x then c else 0) = (2 ^ k - 1) * c := by
  simp only [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, card_filter_step_le hk]
  rw [← sum_mul, Nat.sum_fin_two_pow]

/-! ### Strong induction over intervals -/

private def intervalWeight (w : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  ∑ p ∈ intervalPairs a b, w p.1 p.2

private def intervalCost (w : ℕ → ℕ → ℕ) {D : ℕ} (a b : ℕ) (f : ℕ → Fin D) : ℕ :=
  ∑ p ∈ intervalPairs a b, if f p.2 ≤ f p.1 then w p.1 p.2 else 0

private theorem intervalCost_glue {w : ℕ → ℕ → ℕ} {D a m b : ℕ}
    (ham : a < m) (hmb : m < b)
    (hzero : ∀ p ∈ intervalPairs a b, p ≠ (a, b) → p.1 < m → m < p.2 → w p.1 p.2 = 0)
    (f₁ f₂ : ℕ → Fin D) (hm : f₁ m = f₂ m) :
    intervalCost w a b (fun t => if t ≤ m then f₁ t else f₂ t) =
      (if f₂ b ≤ f₁ a then w a b else 0) +
        intervalCost w a m f₁ + intervalCost w m b f₂ := by
  rw [intervalCost, sum_intervalPairs_split ham hmb fun p hp hpne h1 h2 => by
    simp only [hzero p hp hpne h1 h2, ite_self]]
  simp only [ham.le, Nat.not_le.2 hmb, ↓reduceIte]
  refine congrArg₂ (· + ·) (congrArg _ (sum_congr rfl fun p hp => ?_))
    (sum_congr rfl fun p hp => ?_)
  · have hpm := mem_intervalPairs.1 hp
    simp only [show p.1 ≤ m by omega, hpm.2.2, ↓reduceIte]
  · have hpm := mem_intervalPairs.1 hp
    by_cases h1 : p.1 ≤ m
    · simp only [le_antisymm h1 hpm.1, le_refl, show ¬ p.2 ≤ m by omega, ↓reduceIte, hm]
    · simp only [h1, show ¬ p.2 ≤ m by omega, ↓reduceIte]

private theorem exists_interval_grading_family {w : ℕ → ℕ → ℕ} (hw : NonCrossing w)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ n a b, b - a = n → a < b →
      ∃ g : Fin k → Fin (2 ^ k - 1) → ℕ → Fin (2 ^ k - 1),
        (∀ j x, g j x a = x) ∧
        (∀ j x, g j x b = step hk j x) ∧
        ∑ j : Fin k, ∑ x : Fin (2 ^ k - 1), intervalCost w a b (g j x) ≤
          (2 ^ k - 1) * intervalWeight w a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hlen hab
    by_cases hsplit : a + 1 < b
    · obtain ⟨m, ham, hmb, hzero⟩ := exists_nonCrossing_split hw hsplit
      obtain ⟨g₁, hg₁a, hg₁m, hcost₁⟩ := ih (m - a) (by omega) a m rfl ham
      obtain ⟨g₂, hg₂m, hg₂b, hcost₂⟩ := ih (b - m) (by omega) m b rfl hmb
      let g : Fin k → Fin (2 ^ k - 1) → ℕ → Fin (2 ^ k - 1) := fun j x t =>
        if t ≤ m then g₁ (prevJ hk j) x t else g₂ (prevJ hk j) (step hk (prevJ hk j) x) t
      refine ⟨g, fun j x => by simp only [g, ham.le, ↓reduceIte, hg₁a],
        fun j x => by simp only [g, Nat.not_le.2 hmb, ↓reduceIte, hg₂b, step_prevJ_step_prevJ], ?_⟩
      have hgcost (j x) := intervalCost_glue ham hmb hzero (g₁ (prevJ hk j) x)
        (g₂ (prevJ hk j) (step hk (prevJ hk j) x)) (by rw [hg₁m, hg₂m])
      simp only [g, hgcost, hg₁a, hg₂b, step_prevJ_step_prevJ, sum_add_distrib,
        sum_step_le_const hk]
      rw [Equiv.sum_comp (prevJ hk) (fun j => ∑ x, intervalCost w a m (g₁ j x)),
        Equiv.sum_comp (prevJ hk) (fun j => ∑ x, intervalCost w m b (g₂ j (step hk j x))),
        sum_congr rfl fun j _ => Equiv.sum_comp (step hk j) (fun x => intervalCost w m b (g₂ j x)),
        show intervalWeight w a b = w a b + intervalWeight w a m + intervalWeight w m b from
          sum_intervalPairs_split ham hmb hzero, mul_add, mul_add]
      omega
    · obtain rfl : b = a + 1 := by omega
      refine ⟨fun j x t => if t ≤ a then x else step hk j x,
        fun _ _ => by simp only [le_refl, ↓reduceIte],
        fun _ _ => by simp only [show ¬ a + 1 ≤ a by omega, ↓reduceIte], ?_⟩
      simp only [intervalCost, intervalWeight, intervalPairs_succ, sum_singleton, le_refl,
        show ¬ a + 1 ≤ a by omega, ↓reduceIte, sum_step_le_const hk, le_refl]

/-! ### Depth-reduction step -/

/-- Combinatorial depth-reduction lemma for Valiant series-parallel DAGs (after [Valiant1977],
uninspected locally, used for the [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1(2)
circuit lower bound in `BoundedTreewidthCircuitLB`):
if `E` admits a Valiant series-parallel labeling, then for every `k ≥ 1`, removing a subset
`F ⊆ E` with `k * #F ≤ #E` (at most `1 / k` of the edges) leaves a `(2 ^ k - 1)`-level grading
`Cslib.IsGrading (E \ F) (2 ^ k - 1) g`. Since `g` takes values `< 2 ^ k - 1` and strictly
increases along every edge of `E \ F`, every directed path in `E \ F` visits at most `2 ^ k - 1`
vertices (at most `2 ^ k - 2` edges). -/
theorem exists_sdiff_grading {V : Type*} [DecidableEq V] {E : Finset (V × V)} {ℓ : V → ℕ}
    (h : IsValiantSPLabeling E ℓ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F ⊆ E, k * #F ≤ #E ∧ ∃ g : V → ℕ, IsGrading (E \ F) (2 ^ k - 1) g := by
  let M : ℕ := E.sup (fun e => ℓ e.2) + 1
  let w : ℕ → ℕ → ℕ := fun u v => #{e ∈ E | (ℓ e.1, ℓ e.2) = (u, v)}
  have hmaps : ∀ e ∈ E, (ℓ e.1, ℓ e.2) ∈ intervalPairs 0 M := fun e he =>
    mem_intervalPairs.2 ⟨Nat.zero_le _, h.1 e he,
      (le_sup (f := fun e => ℓ e.2) he).trans (Nat.le_succ _)⟩
  have hweight : intervalWeight w 0 M = #E := Finset.card_eq_sum_card_fiberwise hmaps |>.symm
  have hw : NonCrossing w := fun u₁ v₁ u₂ v₂ h1 h2 => by
    obtain ⟨e₁, he₁⟩ := card_pos.1 h1
    obtain ⟨e₂, he₂⟩ := card_pos.1 h2
    rw [mem_filter, Prod.mk.injEq] at he₁ he₂
    exact he₁.2.1 ▸ he₁.2.2 ▸ he₂.2.1 ▸ he₂.2.2 ▸ h.2 e₁ he₁.1 e₂ he₂.1
  obtain ⟨g, _, _, hsum⟩ := exists_interval_grading_family hw hk M 0 M rfl (Nat.succ_pos _)
  have hD : 0 < 2 ^ k - 1 := two_pow_pred_pos hk
  let cost : Fin k × Fin (2 ^ k - 1) → ℕ := fun p => intervalCost w 0 M (g p.1 p.2)
  obtain ⟨⟨j₀, x₀⟩, _, hmin⟩ := exists_min_image univ cost ⟨(⟨0, hk⟩, ⟨0, hD⟩), mem_univ _⟩
  let F : Finset (V × V) := E.filter fun e => g j₀ x₀ (ℓ e.2) ≤ g j₀ x₀ (ℓ e.1)
  have hF_card : #F = cost (j₀, x₀) := by
    rw [Finset.card_filter, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_congr rfl (g := fun _ => if g j₀ x₀ p.2 ≤ g j₀ x₀ p.1 then 1 else 0) fun e he => by
      rcases Prod.mk.inj (mem_filter.1 he).2 with ⟨h1, h2⟩
      rw [h1, h2], sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine ⟨F, filter_subset _ _, Nat.le_of_mul_le_mul_left ?_ hD,
    fun v => (g j₀ x₀ (ℓ v)).val, fun v => (g j₀ x₀ (ℓ v)).isLt, fun e he => ?_⟩
  · have hle := card_nsmul_le_sum univ cost _ hmin
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul,
      Fintype.sum_prod_type] at hle
    rw [hF_card, ← mul_assoc, mul_comm (2 ^ k - 1) k]
    exact hle.trans (hweight ▸ hsum)
  · rw [mem_sdiff, mem_filter] at he
    exact Fin.lt_def.1 (lt_of_not_ge fun hle => he.2 ⟨he.1, hle⟩)

end IsValiantSPLabeling

/-! ### Non-vacuity and concrete quantitative witnesses -/

/-- Positive non-injective witness: `K_{2,2}` admits a 2-level Valiant series-parallel labeling. -/
private example :
    IsValiantSPLabeling ({(0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4))
      (fun v => if v.val < 2 then 0 else 1) := by
  unfold IsValiantSPLabeling
  decide

/-- Negative witness: a 4-vertex path with two crossing chords (whose underlying undirected graph is
the diamond graph `K_4 - {0, 3}`) admits no Valiant series-parallel labeling at all. -/
private example (ℓ : Fin 4 → ℕ) :
    ¬ IsValiantSPLabeling ({(0, 1), (1, 2), (2, 3), (0, 2), (1, 3)} : Finset (Fin 4 × Fin 4))
      ℓ := by
  intro h
  have h01 : ℓ 0 < ℓ 1 := h.1 (0, 1) (by simp)
  have h12 : ℓ 1 < ℓ 2 := h.1 (1, 2) (by simp)
  have h23 : ℓ 2 < ℓ 3 := h.1 (2, 3) (by simp)
  exact h.2 (0, 2) (by simp) (1, 3) (by simp) ⟨h01, h12, h23⟩

/-- Concrete `k = 2` instantiation on a 4-edge directed path: removing at most `2` edges leaves a
`3`-level grading. -/
private example :
    let E : Finset (Fin 5 × Fin 5) := {(0, 1), (1, 2), (2, 3), (3, 4)}
    ∃ F ⊆ E, 2 * #F ≤ 4 ∧ ∃ g : Fin 5 → ℕ, IsGrading (E \ F) 3 g := by
  intro E
  have hsp : IsValiantSPLabeling E Fin.val := by
    unfold IsValiantSPLabeling
    decide
  simpa only [show 2 ^ 2 - 1 = 3 by decide, show #E = 4 by decide] using
    hsp.exists_sdiff_grading (k := 2) (by decide)

end Cslib
