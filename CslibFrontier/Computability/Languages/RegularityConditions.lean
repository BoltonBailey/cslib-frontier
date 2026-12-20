/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.SyntacticMonoid
public import Mathlib.Order.WellQuasiOrder

import CslibFrontier.Computability.Languages.RegularLanguage
import CslibFrontier.Foundations.Order.WellQuasiOrdersHigmanLemmaAndKruskalTreeTheorem
import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Set.Finite.List

/-!
# Regularity and Finiteness Conditions

This module formalizes regularity characterizations and pumping separations from
de Luca and Varricchio's survey [DeLucaVarricchio1997] (Handbook of Formal Languages, Volume 1,
Chapter 11), building directly on Mathlib's `DFA` / `Language.leftQuotient` /
`Language.isRegular_iff_finite_range_leftQuotient`, CSLib's `Language.MyhillCongruence` /
`Language.SyntacticMonoid`, and Frontier's Higman subword lemma
(`Cslib.Order.WellQuasiOrdersAndKruskalTree.wellQuasiOrdered_sublistForall₂_iff`).

## Overview

1. **Classical pumping property and separation (`HasPumpingProperty`, `pumpingCounterexample`):**
   Every regular language satisfies Mathlib's `DFA.pumping_lemma` (`IsRegular.hasPumpingProperty`),
   over any alphabet `α : Type u`. However, the classical pumping property is strictly weaker than
   regularity even over `Fin 3`: the language
   `pumpingCounterexample = { w | 0 ∉ w } ∪ { 0^k 1^n 2^n | k ≥ 1, n ≥ 0 }` satisfies
   `HasPumpingProperty` (with `p = 1`) while failing `Language.IsRegular` (infinitely many
   distinct left quotients).
2. **Jaffe's necessary and sufficient pumping lemma** (`HasJaffePumping`,
   `isRegular_iff_hasJaffePumping`; [Jaffe1978], [DeLucaVarricchio1997]):
   Strengthening the pumping conclusion so that all pumped variants `u ++ v^k ++ w` have the same
   left quotient as `y` (`∀ k z, u ++ v^k ++ w ++ z ∈ L ↔ y ++ z ∈ L`) yields an exact
   characterization of regularity over every finite alphabet `[Finite α]`. Necessity
   (`IsRegular.hasJaffePumping`) and the implication `HasJaffePumping L → HasPumpingProperty L`
   hold over arbitrary alphabets, while sufficiency strictly requires `[Finite α]`
   (`exists_hasJaffePumping_not_isRegular` gives the infinite-alphabet witness
   `{ [n, n] | n : ℕ }` over `ℕ`). Pumping down suffices: the cancellation condition
   `HasJaffeCancellation` (only `k = 0`) is a third equivalent condition
   (`isRegular_iff_hasJaffeCancellation`), as Yu remarks [Yu1997, §4.1]. The sufficiency proof
   uses only cancellation and shows that every left quotient is the left quotient of a word
   shorter than the constant.
3. **Ehrenfeucht–Haussler–Rozenberg monotone well-quasi-order characterization**
   (`IsMonotoneWQO`, `isRegular_iff_exists_isMonotoneWQO_upward`,
   `isRegular_iff_exists_isMonotoneWQO_downward`; [EhrenfeuchtHausslerRozenberg1983],
   [DeLucaVarricchio1997]):
   Over an arbitrary (possibly infinite) alphabet `α : Type u`, a language `L` is regular if and
   only if `L` is upward-closed (equivalently, downward-closed) with respect to a two-sided
   monotone well-quasi-order on `List α`. For `α : Type`, CSLib's two-sided `L.MyhillCongruence.r`
   witnesses the forward direction (`isMonotoneWQO_myhillCongruence`, using finiteness of
   `L.MyhillQuotient` / `L.SyntacticMonoid`). Two-sided monotonicity is sharp:
   `exists_rightMonotoneWQO_not_isRegular` constructs a non-regular language over `Bool` that is
   upward-closed under a right-monotone WQO.
4. **Haines's regularity theorem** (`isMonotoneWQO_sublist`, `IsRegular.of_sublist_upward`,
   `IsRegular.of_sublist_downward`; [Haines1969]):
   Combining the monotone WQO characterization with Higman's subword lemma shows that every
   language over a finite alphabet closed under scattered superwords or scattered subwords is
   regular.

## Main definitions

* `Cslib.Language.HasPumpingProperty`: the classical DFA pumping property matching
  `DFA.pumping_lemma`.
* `Cslib.Language.pumpingCounterexample`: concrete non-regular language over `Fin 3` satisfying
  `HasPumpingProperty`.
* `Cslib.Language.HasJaffePumping`: Jaffe's Nerode-invariant pumping condition [Jaffe1978].
* `Cslib.Language.HasJaffeCancellation`: its pump-down-only form [Yu1997, §4.1].
* `Cslib.Language.IsMonotoneWQO`: two-sided monotone well-quasi-order on `List α`
  [EhrenfeuchtHausslerRozenberg1983].

## Main results

* `Cslib.Language.IsRegular.hasPumpingProperty`,
  `Cslib.Language.hasPumpingProperty_pumpingCounterexample`,
  `Cslib.Language.not_isRegular_pumpingCounterexample`: necessity of classical pumping and its
  strict separation from regularity.
* `Cslib.Language.IsRegular.hasJaffePumping`, `Cslib.Language.HasJaffePumping.hasPumpingProperty`,
  `Cslib.Language.HasJaffePumping.isRegular`, `Cslib.Language.isRegular_iff_hasJaffePumping`,
  `Cslib.Language.exists_hasJaffePumping_not_isRegular`: Jaffe's necessary and sufficient pumping
  lemma [Jaffe1978]; [Yu1997, §4.1, Lemma 4.3] and sharpness of `[Finite α]`.
* `Cslib.Language.HasJaffePumping.hasJaffeCancellation`,
  `Cslib.Language.HasJaffeCancellation.isRegular`,
  `Cslib.Language.isRegular_iff_hasJaffeCancellation`: the cancellation form [Yu1997, §4.1].
* `Cslib.Language.isMonotoneWQO_myhillCongruence`,
  `Cslib.Language.isRegular_iff_exists_isMonotoneWQO_upward`,
  `Cslib.Language.isRegular_iff_exists_isMonotoneWQO_downward`,
  `Cslib.Language.exists_rightMonotoneWQO_not_isRegular`: the Ehrenfeucht–Haussler–Rozenberg
  generalized Myhill–Nerode theorem [EhrenfeuchtHausslerRozenberg1983] and sharpness of two-sided
  monotonicity.
* `Cslib.Language.isMonotoneWQO_sublist`, `Cslib.Language.IsRegular.of_sublist_upward`,
  `Cslib.Language.IsRegular.of_sublist_downward`: Haines's regularity theorem for subword- and
  superword-closed languages over finite alphabets [Haines1969].

## References

* [A. de Luca and S. Varricchio, *Regularity and Finiteness Conditions*][DeLucaVarricchio1997]
* [J. M. Jaffe, *A Necessary and Sufficient Pumping Lemma for Regular Languages*][Jaffe1978]
* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §4.1][Yu1997]
* [A. Ehrenfeucht, D. Haussler, and G. Rozenberg, *On Regularity of Context-Free
  Languages*][EhrenfeuchtHausslerRozenberg1983]
* [L. H. Haines, *On Free Monoids Partially Ordered by Embedding*][Haines1969]
-/

public section

universe u

namespace Cslib.Language

open scoped Computability List

variable {α : Type u}

/-! ### 1. Classical pumping property and separation from regularity -/

/-- A language `L` satisfies the **classical pumping property** if there exists a pumping length
`p ≥ 1` such that every word `x ∈ L` of length at least `p` factors as `x = a ++ b ++ c` with
`a.length + b.length ≤ p`, `b ≠ []`, and `{a} * {b}∗ * {c} ≤ L`. -/
@[expose] def HasPumpingProperty (L : _root_.Language α) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ ∀ x ∈ L, p ≤ x.length →
    ∃ a b c : List α, x = a ++ b ++ c ∧ a.length + b.length ≤ p ∧ b ≠ [] ∧
      ({a} * {b}∗ * {c} : _root_.Language α) ≤ L

/-- Membership in `{a} * {b}∗ * {c}` is equivalent to being `a ++ (List.replicate k b).flatten ++ c`
for some `k : ℕ`. -/
theorem mem_pumpSet_iff {a b c w : List α} :
    w ∈ ({a} * {b}∗ * {c} : _root_.Language α) ↔
      ∃ k : ℕ, w = a ++ (List.replicate k b).flatten ++ c :=
  ⟨fun hw =>
    let ⟨_, hab, _, hc, h1⟩ := Language.mem_mul.mp hw
    let ⟨_, ha, _, hb, h2⟩ := Language.mem_mul.mp hab
    let ⟨k, hk⟩ := mem_kstar_singleton_iff.mp hb
    ⟨k, (ha : _ = a) ▸ (hc : _ = c) ▸ hk ▸ h2 ▸ h1.symm⟩,
   fun ⟨k, h⟩ => Language.mem_mul.mpr
    ⟨_, Language.mem_mul.mpr ⟨a, rfl, _, mem_kstar_singleton_iff.mpr ⟨k, rfl⟩, rfl⟩,
     c, rfl, h.symm⟩⟩

/-- Every regular language satisfies the classical pumping property (directly via Mathlib's
`DFA.pumping_lemma`). -/
theorem IsRegular.hasPumpingProperty {L : _root_.Language α} (h : L.IsRegular) :
    HasPumpingProperty L := by
  obtain ⟨σ, _, M, rfl⟩ := h
  have : Nonempty σ := ⟨M.start⟩
  exact ⟨Fintype.card σ, Fintype.card_pos, fun _ hx hlen => M.pumping_lemma hx hlen⟩

/-- The language `{ w | 0 ∉ w } ∪ { 0^k 1^n 2^n | k ≥ 1, n ≥ 0 }` over `Fin 3`, a standard
witness separating the classical pumping property from regularity. -/
@[expose] def pumpingCounterexample : _root_.Language (Fin 3) :=
  {w | (0 : Fin 3) ∉ w ∨ ∃ k n : ℕ, 1 ≤ k ∧
    w = List.replicate k (0 : Fin 3) ++ List.replicate n 1 ++ List.replicate n 2}

/-- `pumpingCounterexample` satisfies the classical pumping property with pumping length `p = 1`. -/
theorem hasPumpingProperty_pumpingCounterexample : HasPumpingProperty pumpingCounterexample := by
  refine ⟨1, le_rfl, fun x hx hlen => ?_⟩
  rcases hx with hno0 | ⟨k, n, hk, rfl⟩
  · cases x with
    | nil => simp at hlen
    | cons a t =>
      refine ⟨[], [a], t, rfl, by simp, List.cons_ne_nil _ _, fun w hw => ?_⟩
      obtain ⟨m, rfl⟩ := mem_pumpSet_iff.mp hw
      left
      simp only [List.nil_append, List.flatten_replicate_singleton, List.mem_append,
        List.mem_replicate]
      grind
  · cases k with
    | zero => omega
    | succ k' =>
      refine ⟨[], [0], List.replicate k' 0 ++ List.replicate n 1 ++ List.replicate n 2,
        by simp [List.replicate_succ], by simp, List.cons_ne_nil _ _, fun w hw => ?_⟩
      obtain ⟨m, rfl⟩ := mem_pumpSet_iff.mp hw
      simp only [List.nil_append, List.flatten_replicate_singleton, ← List.append_assoc,
        ← List.replicate_add]
      by_cases hmk : m + k' = 0
      · left
        simp [hmk, List.mem_replicate]
      · exact Or.inr ⟨m + k', n, by omega, rfl⟩

/-- `pumpingCounterexample` is not regular, since the prefixes `0 :: 1^n` have pairwise distinct
left quotients. -/
theorem not_isRegular_pumpingCounterexample : ¬ pumpingCounterexample.IsRegular := by
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  intro hfin
  let pref : ℕ → List (Fin 3) := fun n => (0 : Fin 3) :: List.replicate n 1
  have hinj : Function.Injective (pumpingCounterexample.leftQuotient ∘ pref) := by
    intro i j hij
    dsimp only [Function.comp_apply] at hij
    have hmem' : List.replicate i (2 : Fin 3) ∈ pumpingCounterexample.leftQuotient (pref j) :=
      hij ▸ Or.inr ⟨1, i, le_rfl, by simp [pref]⟩
    rcases hmem' with hno0 | ⟨k, n, _, heq⟩
    · exact absurd (List.mem_append_left _ List.mem_cons_self) hno0
    · have h1 := congrArg (List.count (1 : Fin 3)) heq
      have h2 := congrArg (List.count (2 : Fin 3)) heq
      simp only [pref, List.cons_append, List.count_cons, List.count_append, List.count_replicate,
        beq_self_eq_true, beq_iff_eq, Fin.reduceEq, ↓reduceIte, Nat.add_zero, Nat.zero_add] at h1 h2
      lia
  exact Set.infinite_range_of_injective hinj
    (hfin.subset (Set.range_comp_subset_range pref pumpingCounterexample.leftQuotient))

/-! ### 2. Jaffe's necessary and sufficient pumping lemma -/

/-- **Jaffe's pumping condition** [Jaffe1978]; [DeLucaVarricchio1997]: there exists `m : ℕ` such
that every word `y` with `m ≤ y.length` factors as `y = u ++ v ++ w` with `v ≠ []` and every
pumped word `u ++ v^k ++ w` (`k : ℕ`) Nerode-equivalent to `y` with respect to `L`. -/
@[expose] def HasJaffePumping (L : _root_.Language α) : Prop :=
  ∃ m : ℕ, ∀ y : List α, m ≤ y.length →
    ∃ u v w : List α, y = u ++ v ++ w ∧ v ≠ [] ∧
      ∀ (k : ℕ) (z : List α),
        u ++ (List.replicate k v).flatten ++ w ++ z ∈ L ↔ y ++ z ∈ L

/-- Every regular language satisfies Jaffe's pumping condition, over an arbitrary
(possibly infinite) alphabet [Jaffe1978]. -/
theorem IsRegular.hasJaffePumping {L : _root_.Language α} (h : L.IsRegular) :
    HasJaffePumping L := by
  obtain ⟨σ, _, M, rfl⟩ := h
  refine ⟨Fintype.card σ, fun y hy => ?_⟩
  obtain ⟨q, u, v, w, hy_eq, _, hv, hu, hloop, hw⟩ := M.evalFrom_split (s := M.start) hy rfl
  refine ⟨u, v, w, hy_eq, hv, fun k z => ?_⟩
  have hpow : M.evalFrom q (List.replicate k v).flatten = q :=
    M.evalFrom_of_pow hloop (mem_kstar_singleton_iff.mpr ⟨k, rfl⟩)
  simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, hu, hpow, hw]

/-- Jaffe's pumping condition implies the classical pumping property over every alphabet `α`. -/
theorem HasJaffePumping.hasPumpingProperty {L : _root_.Language α} (h : HasJaffePumping L) :
    HasPumpingProperty L := by
  obtain ⟨m, hm⟩ := h
  have hm_pos : 1 ≤ m := by
    by_contra h0
    obtain ⟨u, v, w, hnil, hv, _⟩ := hm [] (by lia)
    have hnil' := hnil.symm
    simp only [List.append_eq_nil_iff] at hnil'
    exact hv hnil'.1.2
  refine ⟨m, hm_pos, fun x hx hlen => ?_⟩
  obtain ⟨u, v, w, hsplit, hv, hpump⟩ := hm (x.take m) (by simp [hlen])
  have hx_eq : x = u ++ v ++ (w ++ x.drop m) := by
    rw [← List.append_assoc, ← hsplit, List.take_append_drop]
  have huv_len : u.length + v.length ≤ m := by
    have := congrArg List.length hsplit
    grind
  refine ⟨u, v, w ++ x.drop m, hx_eq, huv_len, hv, fun s hs => ?_⟩
  obtain ⟨k, rfl⟩ := mem_pumpSet_iff.mp hs
  have hmem := (hpump k (x.drop m)).mpr (by simpa only [List.take_append_drop] using hx)
  change u ++ (List.replicate k v).flatten ++ (w ++ x.drop m) ∈ L
  rwa [← List.append_assoc]

/-- **Jaffe's cancellation condition**: Jaffe's pumping condition for `k = 0` only. There exists
`m : ℕ` such that every word `y` with `m ≤ y.length` factors as `y = u ++ v ++ w` with `v ≠ []`
and `u ++ w` Nerode-equivalent to `y`. Yu notes that this weaker form also characterizes
regularity [Yu1997, §4.1, remark after Lemma 4.4]. -/
@[expose] def HasJaffeCancellation (L : _root_.Language α) : Prop :=
  ∃ m : ℕ, ∀ y : List α, m ≤ y.length →
    ∃ u v w : List α, y = u ++ v ++ w ∧ v ≠ [] ∧ ∀ z : List α, u ++ w ++ z ∈ L ↔ y ++ z ∈ L

/-- Jaffe's pumping condition implies the cancellation condition (take `k = 0`). -/
theorem HasJaffePumping.hasJaffeCancellation {L : _root_.Language α} (h : HasJaffePumping L) :
    HasJaffeCancellation L :=
  let ⟨m, hm⟩ := h
  ⟨m, fun y hy =>
    let ⟨u, v, w, hsplit, hv, hpump⟩ := hm y hy
    ⟨u, v, w, hsplit, hv, fun z => by simpa using hpump 0 z⟩⟩

/-- Under the cancellation condition with constant `m`, every word is Nerode-equivalent to a word
shorter than `m`, i.e. every left quotient of `L` is the left quotient of such a word
[Yu1997, §4.1, proof of Lemma 4.3]. -/
theorem exists_nerode_short_of_cancellation {L : _root_.Language α} {m : ℕ}
    (hm : ∀ y : List α, m ≤ y.length →
      ∃ u v w : List α, y = u ++ v ++ w ∧ v ≠ [] ∧ ∀ z : List α, u ++ w ++ z ∈ L ↔ y ++ z ∈ L)
    (x : List α) : ∃ x' : List α, x'.length < m ∧ ∀ z : List α, x' ++ z ∈ L ↔ x ++ z ∈ L := by
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases Nat.lt_or_ge n m with hlt | hge
    · exact ⟨x, hn ▸ hlt, fun _ => Iff.rfl⟩
    obtain ⟨u, v, w, rfl, hv, hcancel⟩ := hm x (hn ▸ hge)
    have hlen : (u ++ w).length < n := by
      have := List.length_pos_of_ne_nil hv
      grind
    obtain ⟨x', hx', hq⟩ := ih _ hlen (u ++ w) rfl
    exact ⟨x', hx', fun z => (hq z).trans (hcancel z)⟩

/-- Over a finite alphabet, Jaffe's cancellation condition implies regularity
[Yu1997, §4.1, Lemma 4.3 and the remark after Lemma 4.4]. -/
theorem HasJaffeCancellation.isRegular [Finite α] {L : _root_.Language α}
    (h : HasJaffeCancellation L) : L.IsRegular := by
  obtain ⟨m, hm⟩ := h
  refine Language.isRegular_iff_finite_range_leftQuotient.mpr
    (((List.finite_length_lt α m).image (_root_.Language.leftQuotient L)).subset ?_)
  rintro _ ⟨x, rfl⟩
  obtain ⟨x', hx', hq⟩ := exists_nerode_short_of_cancellation hm x
  exact ⟨x', hx', Set.ext hq⟩

/-- Over a finite alphabet, Jaffe's pumping condition implies regularity [Jaffe1978]. -/
theorem HasJaffePumping.isRegular [Finite α] {L : _root_.Language α} (h : HasJaffePumping L) :
    L.IsRegular :=
  h.hasJaffeCancellation.isRegular

/-- **Jaffe's necessary and sufficient pumping lemma** [Jaffe1978]; [DeLucaVarricchio1997]:
over a finite alphabet, a language is regular if and only if it satisfies Jaffe's pumping
condition. -/
theorem isRegular_iff_hasJaffePumping [Finite α] (L : _root_.Language α) :
    L.IsRegular ↔ HasJaffePumping L :=
  ⟨IsRegular.hasJaffePumping, HasJaffePumping.isRegular⟩

/-- **Cancellation form of Jaffe's lemma** [Yu1997, §4.1, remark after Lemma 4.4]: over a finite
alphabet, a language is regular if and only if it satisfies Jaffe's cancellation condition. -/
theorem isRegular_iff_hasJaffeCancellation [Finite α] (L : _root_.Language α) :
    L.IsRegular ↔ HasJaffeCancellation L :=
  ⟨fun h => (IsRegular.hasJaffePumping h).hasJaffeCancellation, HasJaffeCancellation.isRegular⟩

/-- Sharpness of `[Finite α]` in Jaffe's pumping lemma: over the infinite alphabet `ℕ`, the
non-regular language `{ [n, n] | n : ℕ }` satisfies `HasJaffePumping` (with `m = 4`). -/
theorem exists_hasJaffePumping_not_isRegular :
    ∃ L : _root_.Language ℕ, HasJaffePumping L ∧ ¬ L.IsRegular := by
  let L : _root_.Language ℕ := {w | ∃ n : ℕ, w = [n, n]}
  refine ⟨L, ⟨4, fun y hy => ?_⟩, ?_⟩
  · have hnot : ∀ s : List ℕ, 3 ≤ s.length → s ∉ L := by
      rintro s hs ⟨n, rfl⟩
      simp at hs
    refine ⟨y.take 3, [y[3]'(by lia)], y.drop 4, ?_, List.cons_ne_nil _ _, fun k z =>
      iff_of_false (hnot _ (by simp; lia)) (hnot _ (by simp; lia))⟩
    rw [← List.take_succ_eq_append_getElem (by lia), List.take_append_drop]
  · rw [Language.isRegular_iff_finite_range_leftQuotient]
    intro hfin
    have hinj : Function.Injective (L.leftQuotient ∘ fun n : ℕ => [n]) := by
      intro i j hij
      dsimp only [Function.comp_apply] at hij
      obtain ⟨n, hn⟩ : [i] ∈ L.leftQuotient [j] := hij ▸ ⟨i, rfl⟩
      grind
    exact Set.infinite_range_of_injective hinj
      (hfin.subset (Set.range_comp_subset_range (fun n : ℕ => [n]) L.leftQuotient))

/-! ### 3. Ehrenfeucht–Haussler–Rozenberg monotone well-quasi-order characterization -/

/-- A binary relation `r` on `List α` is a **monotone well-quasi-order**
[EhrenfeuchtHausslerRozenberg1983]; [DeLucaVarricchio1997] if it is a reflexive, transitive
well-quasi-order compatible with two-sided concatenation. -/
structure IsMonotoneWQO {α : Type u} (r : List α → List α → Prop) : Prop where
  /-- `r` is a preorder (reflexive and transitive). -/
  isPreorder : IsPreorder (List α) r
  /-- `r` is a well-quasi-order. -/
  wqo : WellQuasiOrdered r
  /-- `r` is preserved by two-sided concatenation. -/
  monotone : ∀ u v x y : List α, r u v → r (x ++ u ++ y) (x ++ v ++ y)

/-- Two-sided monotonicity and transitivity give simultaneous concatenation monotonicity. -/
theorem IsMonotoneWQO.append {r : List α → List α → Prop} (hr : IsMonotoneWQO r)
    {u₁ v₁ u₂ v₂ : List α} (h₁ : r u₁ v₁) (h₂ : r u₂ v₂) :
    r (u₁ ++ u₂) (v₁ ++ v₂) :=
  hr.isPreorder.trans _ (v₁ ++ u₂) _
    (by simpa only [List.nil_append] using hr.monotone u₁ v₁ [] u₂ h₁)
    (by simpa only [List.append_nil] using hr.monotone u₂ v₂ v₁ [] h₂)

/-- For any regular language over `α : Type`, CSLib's two-sided Myhill congruence
`L.MyhillCongruence.r` (equivalently, the kernel of `L.homSyntacticMonoid` into the finite
syntactic monoid `L.SyntacticMonoid`) is a monotone well-quasi-order. -/
theorem isMonotoneWQO_myhillCongruence {α : Type} {L : _root_.Language α} (h : L.IsRegular) :
    IsMonotoneWQO L.MyhillCongruence.r where
  isPreorder :=
    { refl := L.MyhillCongruence.iseqv.refl
      trans := fun _ _ _ => L.MyhillCongruence.iseqv.trans }
  wqo := by
    have : Finite L.MyhillQuotient := (Language.IsRegular.iff_finite_myhillQuotient L).mp h
    intro f
    obtain ⟨m, n, hlt, heq⟩ := Finite.wellQuasiOrdered (· = · : L.MyhillQuotient → _ → Prop)
      (fun k => (⟦f k⟧ : L.MyhillQuotient))
    exact ⟨m, n, hlt, Quotient.exact heq⟩
  monotone u v x y huv :=
    L.MyhillCongruence.right_cov.elim y (L.MyhillCongruence.left_cov.elim x huv)

/-- **Ehrenfeucht–Haussler–Rozenberg theorem** (generalized Myhill–Nerode theorem)
[EhrenfeuchtHausslerRozenberg1983]; [DeLucaVarricchio1997]:
over an arbitrary (possibly infinite) alphabet `α`, a language `L : Language α` is regular if and
only if `L` is upward-closed with respect to some monotone well-quasi-order on `List α`. -/
theorem isRegular_iff_exists_isMonotoneWQO_upward (L : _root_.Language α) :
    L.IsRegular ↔
      ∃ r : List α → List α → Prop, IsMonotoneWQO r ∧ ∀ x y, x ∈ L → r x y → y ∈ L := by
  constructor
  · rintro ⟨σ, _, M, rfl⟩
    refine ⟨fun u v => ∀ q : σ, M.evalFrom q u = M.evalFrom q v,
      ⟨{ refl := fun _ _ => rfl, trans := fun _ _ _ h₁ h₂ q => (h₁ q).trans (h₂ q) }, fun f => ?_,
        fun _ _ _ _ huv q => by simp only [DFA.evalFrom_of_append, huv]⟩,
      fun _ _ hx hxy => by rwa [DFA.mem_accepts, DFA.eval, ← hxy M.start]⟩
    obtain ⟨m, n, hlt, heq⟩ := Finite.wellQuasiOrdered (· = · : (σ → σ) → _ → Prop)
      (fun k q => M.evalFrom q (f k))
    exact ⟨m, n, hlt, congrFun heq⟩
  · rintro ⟨r, hr, hup⟩
    rw [Language.isRegular_iff_finite_range_leftQuotient]
    by_contra hinf
    have : IsPreorder (List α) r := hr.isPreorder
    let e := (show (Set.range L.leftQuotient).Infinite from hinf).natEmbedding
    choose x hx_eq using fun k => (e k).property
    have hx_ne : ∀ i j, i ≠ j → L.leftQuotient (x i) ≠ L.leftQuotient (x j) := fun i j hij heq =>
      hij (e.injective (Subtype.ext ((hx_eq i).symm.trans (heq.trans (hx_eq j)))))
    obtain ⟨g, hg⟩ := hr.wqo.exists_monotone_subseq x
    have hsub : ∀ i j, i ≤ j → L.leftQuotient (x (g i)) ≤ L.leftQuotient (x (g j)) :=
      fun i j hij z hz => hup _ _ hz
        (by simpa only [List.nil_append] using hr.monotone _ _ [] z (hg i j hij))
    have hdiff : ∀ k, ∃ z : List α,
        z ∈ L.leftQuotient (x (g (k + 1))) ∧ z ∉ L.leftQuotient (x (g k)) := by
      intro k
      by_contra hall
      push Not at hall
      exact hx_ne _ _ (g.strictMono (Nat.lt_succ_self k)).ne
        (le_antisymm (hsub k (k + 1) (Nat.le_succ k)) fun z hz => hall z hz)
    choose z hz_in hz_out using hdiff
    obtain ⟨i, j, hij, hzij⟩ := hr.wqo z
    exact hz_out j (hup _ _ (hsub (i + 1) j hij (hz_in i))
      (by simpa only [List.append_nil] using hr.monotone _ _ (x (g j)) [] hzij))

/-- Dual form of the Ehrenfeucht–Haussler–Rozenberg theorem
[EhrenfeuchtHausslerRozenberg1983]; [DeLucaVarricchio1997]: a language `L` is regular if and only
if `L` is downward-closed with respect to some monotone well-quasi-order on `List α`. -/
theorem isRegular_iff_exists_isMonotoneWQO_downward (L : _root_.Language α) :
    L.IsRegular ↔
      ∃ r : List α → List α → Prop, IsMonotoneWQO r ∧ ∀ x y, y ∈ L → r x y → x ∈ L := by
  rw [← Language.IsRegular_compl, isRegular_iff_exists_isMonotoneWQO_upward]
  exact exists_congr fun r => and_congr_right fun _ =>
    ⟨fun h x y hy hxy => by_contra fun hx => h x y hx hxy hy,
     fun h x y hx hxy hy => hx (h x y hy hxy)⟩

/-! ### 4. Sharpness of two-sided monotonicity in Ehrenfeucht–Haussler–Rozenberg -/

/-- Sharpness of two-sided monotonicity in the Ehrenfeucht–Haussler–Rozenberg theorem:
over `Bool`, the non-regular ballot-prefix language
`L = { w | ∀ p <+: w, p.count true ≤ p.count false }` is upward-closed under a right-monotone
well-quasi-order (namely `L.leftQuotient u ≤ L.leftQuotient v`). -/
theorem exists_rightMonotoneWQO_not_isRegular :
    ∃ (L : _root_.Language Bool) (r : List Bool → List Bool → Prop),
      IsPreorder (List Bool) r ∧
      WellQuasiOrdered r ∧
      (∀ u v y : List Bool, r u v → r (u ++ y) (v ++ y)) ∧
      (∀ x y : List Bool, x ∈ L → r x y → y ∈ L) ∧
      ¬ L.IsRegular := by
  classical
  let L : _root_.Language Bool := {w | ∀ p, p <+: w → p.count true ≤ p.count false}
  let r : List Bool → List Bool → Prop := fun u v => L.leftQuotient u ≤ L.leftQuotient v
  refine ⟨L, r, { refl := fun _ => le_rfl, trans := fun _ _ _ => le_trans }, ?_, ?_, ?_, ?_⟩
  · have hprod : WellQuasiOrdered (fun p q : Bool × ℕ => p.1 = q.1 ∧ p.2 ≤ q.2) :=
      (Finite.wellQuasiOrdered (· = · : Bool → Bool → Prop)).prod (wellQuasiOrdered_le (α := ℕ))
    intro f
    obtain ⟨i, j, hij, htag, hle⟩ :=
      hprod fun k => (decide (f k ∈ L), (f k).count false - (f k).count true)
    refine ⟨i, j, hij, fun z hz p hp => ?_⟩
    have hfi : f i ∈ L := fun q hq => hz q (hq.trans (List.prefix_append _ _))
    have hfj : f j ∈ L := of_decide_eq_true (htag.symm.trans (decide_eq_true hfi))
    by_cases hplen : p.length ≤ (f j).length
    · exact hfj p ((List.isPrefix_append_of_length hplen).mp hp)
    · have hp_eq : p = f j ++ z.take (p.length - (f j).length) := by
        simpa [List.take_append, List.take_of_length_le (Nat.le_of_not_ge hplen)] using
          List.prefix_iff_eq_take.mp hp
      have hiq := hz (f i ++ z.take (p.length - (f j).length))
        ((List.prefix_append_right_inj (f i)).mpr (List.take_prefix _ z))
      have hfi_self := hfi (f i) (List.prefix_refl _)
      have hfj_self := hfj (f j) (List.prefix_refl _)
      have ht := congrArg (List.count true) hp_eq
      have hf := congrArg (List.count false) hp_eq
      simp only [List.count_append] at hiq ht hf
      lia
  · intro u v y huv z hz
    change (v ++ y) ++ z ∈ L
    rw [List.append_assoc]
    exact huv (show u ++ (y ++ z) ∈ L from List.append_assoc u y z ▸ hz)
  · intro x y hx hxy
    have hnil : y ++ [] ∈ L := hxy (show x ++ [] ∈ L from by simpa only [List.append_nil] using hx)
    simpa only [List.append_nil] using hnil
  · rw [Language.isRegular_iff_finite_range_leftQuotient]
    intro hfin
    have hinj : Function.Injective (L.leftQuotient ∘ fun m => List.replicate m false) := by
      intro i j hij
      dsimp only [Function.comp_apply] at hij
      by_contra hne
      wlog hlt : i < j generalizing i j
      · exact this hij.symm (Ne.symm hne) (by lia)
      have hmem : List.replicate j true ∈ L.leftQuotient (List.replicate j false) := by
        intro p hp
        have hp' : p = (List.replicate j false ++ List.replicate j true).take p.length :=
          List.prefix_iff_eq_take.mp hp
        set k := p.length
        rw [hp', List.take_append, List.length_replicate, List.take_replicate, List.take_replicate]
        simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
          Bool.true_eq_false, Bool.false_eq_true, beq_iff_eq, Nat.add_zero, Nat.zero_add]
        lia
      have hself := (hij.symm ▸ hmem)
        (List.replicate i false ++ List.replicate j true) (List.prefix_refl _)
      simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
        Bool.true_eq_false, Bool.false_eq_true, beq_iff_eq, Nat.add_zero, Nat.zero_add] at hself
      lia
    exact Set.infinite_range_of_injective hinj
      (hfin.subset (Set.range_comp_subset_range (fun m => List.replicate m false) L.leftQuotient))

/-! ### 5. Haines's regularity theorem via Higman's subword lemma -/

/-- Over a finite alphabet, the scattered-subword order `(· <+ ·)` is a monotone well-quasi-order
on `List α` (by Higman's lemma). -/
theorem isMonotoneWQO_sublist [Finite α] :
    IsMonotoneWQO (· <+ · : List α → List α → Prop) where
  isPreorder := { refl := List.Sublist.refl, trans := fun _ _ _ => List.Sublist.trans }
  wqo f := by
    obtain ⟨i, j, hij, h⟩ :=
      (Cslib.Order.WellQuasiOrdersAndKruskalTree.wellQuasiOrdered_sublistForall₂_iff
        (· = · : α → α → Prop)).mp (Finite.wellQuasiOrdered _) f
    exact ⟨i, j, hij, by simpa [List.sublistForall₂_iff] using h⟩
  monotone _ _ x y h :=
    List.Sublist.append (List.Sublist.append (List.Sublist.refl x) h) (List.Sublist.refl y)

/-- **Haines's regularity theorem (upward-closed form)** [Haines1969]: over a finite alphabet,
every language closed under scattered superwords (`x <+ y`) is regular. -/
theorem IsRegular.of_sublist_upward [Finite α] {L : _root_.Language α}
    (hL : ∀ x y : List α, x ∈ L → x <+ y → y ∈ L) : L.IsRegular :=
  (isRegular_iff_exists_isMonotoneWQO_upward L).mpr ⟨(· <+ ·), isMonotoneWQO_sublist, hL⟩

/-- **Haines's regularity theorem (downward-closed form)** [Haines1969]: over a finite alphabet,
every language closed under scattered subwords (`x <+ y`) is regular. -/
theorem IsRegular.of_sublist_downward [Finite α] {L : _root_.Language α}
    (hL : ∀ x y : List α, y ∈ L → x <+ y → x ∈ L) : L.IsRegular :=
  (isRegular_iff_exists_isMonotoneWQO_downward L).mpr ⟨(· <+ ·), isMonotoneWQO_sublist, hL⟩

/-! ### Inline client witnesses -/

/-- Separation client: `pumpingCounterexample` satisfies the classical pumping property but fails
Jaffe's pumping characterization. -/
private example :
    HasPumpingProperty pumpingCounterexample ∧ ¬ HasJaffePumping pumpingCounterexample :=
  ⟨hasPumpingProperty_pumpingCounterexample,
    fun h => not_isRegular_pumpingCounterexample h.isRegular⟩

/-- Client of Haines's regularity theorem: for every `n`, the words containing `n` (not
necessarily contiguous) occurrences of `true` form a regular language. -/
private example (n : ℕ) :
    _root_.Language.IsRegular {w : List Bool | List.replicate n true <+ w} :=
  IsRegular.of_sublist_upward fun _ _ hx hxy => List.Sublist.trans hx hxy

end Cslib.Language
