/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Additivity and the union bound for discrete outer measures

The outer measure of a discrete distribution is additive on disjoint events: every set is
Carathéodory-measurable for it (`PMF.toOuterMeasure_caratheodory`). For arbitrary events it is
subadditive; since every probability is finite, the union bound also holds for the real-valued
probabilities `(p.toOuterMeasure s).toReal`. The counting bound `sum_toReal_indicator_le`
generalizes the disjoint case to events that overlap at most `Q` times.

## Main results

* `Cslib.Probability.PMF.toOuterMeasure_union_of_disjoint`: additivity on two disjoint events.
* `Cslib.Probability.PMF.toOuterMeasure_biUnion_finset`: additivity on finitely many pairwise
  disjoint events.
* `Cslib.Probability.PMF.sum_toOuterMeasure_le_one`: the probabilities of finitely many pairwise
  disjoint events add up to at most `1`.
* `Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le`: the union bound for
  real-valued probabilities of finitely many events.
* `Cslib.Probability.PMF.toOuterMeasure_toReal_le_card_mul`: uniform finite union bound for
  real-valued probabilities of a covered event.
* `Cslib.Probability.PMF.toOuterMeasure_toReal_le_add`: binary union bound for real-valued
  probabilities of a covered event.
* `Cslib.Probability.PMF.toOuterMeasure_exists_pair_le`: the union bound for a symmetric event
  indexed by distinct pairs from a finite set.
* `Cslib.Probability.PMF.sum_toReal_indicator_le`: if every outcome satisfies at most `Q` of
  finitely many predicates, their probabilities add up to at most `Q`.
* `Cslib.Probability.PMF.toOuterMeasure_any_le`: the union bound for a Boolean predicate checked
  over a list via `List.any`.
* `Cslib.Probability.PMF.toOuterMeasure_lookup_isSome_le`: the union bound for finding a random
  key in an association list.
* `Cslib.Probability.PMF.sum_exists_eq_true_bind_le`: finite union bound for Boolean predicates
  implied pointwise by a family of finite existential witnesses.
* `Cslib.Probability.PMF.iSup_disjoint_fiber_eq`: tightness of pairwise-disjoint fibers under a
  monotone family of discrete distributions.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {α : Type*}

/-- The probability of a union of two disjoint events is the sum of their probabilities. -/
theorem toOuterMeasure_union_of_disjoint (p : PMF α) {s t : Set α} (h : Disjoint s t) :
    p.toOuterMeasure (s ∪ t) = p.toOuterMeasure s + p.toOuterMeasure t := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  exact tsum_congr fun y => congrFun (Set.indicator_union_of_disjoint h (⇑p)) y

/-- The probability of a union of finitely many pairwise disjoint events is the sum of their
probabilities. -/
theorem toOuterMeasure_biUnion_finset {ι : Type*} (p : PMF α) (J : Finset ι) {B : ι → Set α}
    (hB : (J : Set ι).PairwiseDisjoint B) :
    p.toOuterMeasure (⋃ j ∈ J, B j) = ∑ j ∈ J, p.toOuterMeasure (B j) := by
  simp only [PMF.toOuterMeasure_apply, Finset.indicator_biUnion J B hB]
  exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable

/-- The probabilities of finitely many pairwise disjoint events add up to at most `1`. -/
theorem sum_toOuterMeasure_le_one {ι : Type*} (p : PMF α) (J : Finset ι) {B : ι → Set α}
    (hB : (J : Set ι).PairwiseDisjoint B) : ∑ j ∈ J, p.toOuterMeasure (B j) ≤ 1 := by
  simpa only [← toOuterMeasure_biUnion_finset p J hB] using toOuterMeasure_le_one p _

/-- **Union bound** for real-valued probabilities: the probability of a union of finitely many
events is at most the sum of their probabilities. -/
theorem toOuterMeasure_toReal_biUnion_finset_le {ι : Type*} (p : PMF α) (J : Finset ι)
    (B : ι → Set α) :
    (p.toOuterMeasure (⋃ j ∈ J, B j)).toReal ≤ ∑ j ∈ J, (p.toOuterMeasure (B j)).toReal := by
  ennreal_to_real using MeasureTheory.measure_biUnion_finset_le (μ := p.toOuterMeasure) J B

/-- **Uniform finite union bound** for real-valued probabilities: if every outcome in `E` belongs
to some event `B i` (`i ∈ J`) and each `B i` has probability at most `c`, then
`(p.toOuterMeasure E).toReal ≤ J.card * c`. -/
theorem toOuterMeasure_toReal_le_card_mul {ι : Type*} (p : PMF α) (J : Finset ι)
    (B : ι → Set α) {E : Set α} {c : ℝ} (hsub : ∀ x ∈ E, ∃ i ∈ J, x ∈ B i)
    (hB : ∀ i ∈ J, (p.toOuterMeasure (B i)).toReal ≤ c) :
    (p.toOuterMeasure E).toReal ≤ J.card * c :=
  ((ENNReal.toReal_mono (toOuterMeasure_ne_top p _)
    (p.toOuterMeasure.mono fun x hx =>
      let ⟨_, hi, hxi⟩ := hsub x hx; Set.mem_biUnion hi hxi)).trans
    (toOuterMeasure_toReal_biUnion_finset_le p J B)).trans <|
    (Finset.sum_le_card_nsmul J _ c hB).trans_eq (nsmul_eq_mul _ _)

/-- **Binary union bound** for real-valued probabilities: if `E` is covered by `s` and `t`, then
`(p.toOuterMeasure E).toReal ≤ (p.toOuterMeasure s).toReal + (p.toOuterMeasure t).toReal`. -/
theorem toOuterMeasure_toReal_le_add (p : PMF α) {E s t : Set α}
    (hsub : ∀ x ∈ E, x ∈ s ∨ x ∈ t) :
    (p.toOuterMeasure E).toReal ≤ (p.toOuterMeasure s).toReal + (p.toOuterMeasure t).toReal := by
  ennreal_to_real using (p.toOuterMeasure.mono (s₁ := E) (s₂ := s ∪ t) hsub).trans
    (MeasureTheory.measure_union_le (μ := p.toOuterMeasure) s t)

/-- If a symmetric event has probability at most `ε` for each pair of distinct elements of
`s`, it holds for some such pair with probability at most `(s.card.choose 2) * ε`. -/
theorem toOuterMeasure_exists_pair_le {ι : Type*} (p : PMF α) (s : Finset ι)
    (event : α → ι → ι → Prop) (hsymm : ∀ ω a b, event ω a b → event ω b a)
    {ε : ℝ≥0∞}
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → p.toOuterMeasure {ω | event ω a b} ≤ ε) :
    p.toOuterMeasure {ω | ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ event ω a b} ≤
      (s.card.choose 2 : ℝ≥0∞) * ε := by
  classical
  let events (pair : Finset ι) : Set α :=
    {ω | ∃ a ∈ pair, ∃ b ∈ pair, a ≠ b ∧ event ω a b}
  have hcover : {ω | ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ event ω a b} ⊆
      ⋃ pair ∈ s.powersetCard 2, events pair := by
    rintro ω ⟨a, ha, b, hb, hne, hp⟩
    have hsub : ({a, b} : Finset ι) ⊆ s := Finset.insert_subset_iff.mpr
      ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    exact Set.mem_iUnion₂.mpr ⟨{a, b},
      Finset.mem_powersetCard.mpr ⟨hsub, Finset.card_pair hne⟩,
      a, by simp, b, by simp, hne, hp⟩
  have hpair (pair : Finset ι) (hp : pair ∈ s.powersetCard 2) :
      p.toOuterMeasure (events pair) ≤ ε := by
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    refine (MeasureTheory.measure_mono ?_).trans (h a (hsub (by simp)) b (hsub (by simp)) hab)
    rintro ω ⟨x, hx, y, hy, hxy, he⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact he
    · exact hsymm _ _ _ he
    · exact (hxy rfl).elim
  calc
    _ ≤ p.toOuterMeasure (⋃ pair ∈ s.powersetCard 2, events pair) :=
      MeasureTheory.measure_mono hcover
    _ ≤ ∑ pair ∈ s.powersetCard 2, p.toOuterMeasure (events pair) :=
      MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _pair ∈ s.powersetCard 2, ε := Finset.sum_le_sum hpair
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]

/-- If each outcome in the support of `p : PMF α` satisfies `pred x m = true` for at most `Q`
indices `m : M`, then the sum over `m : M` of `Pr_{x ← p}[pred x m = true]` is at most `Q`. -/
theorem sum_toReal_indicator_le {M : Type*} [Fintype M] (p : PMF α)
    (pred : α → M → Bool) (Q : ℕ)
    (hcard : ∀ x ∈ p.support, (Finset.univ.filter fun m => pred x m = true).card ≤ Q) :
    (∑ m : M, ((p.map fun x => pred x m) true).toReal) ≤ (Q : ℝ) := by
  have hterm (m : M) :
      ((p.map fun x => pred x m) true).toReal =
        ∑' x : α, (p x).toReal * if pred x m = true then 1 else 0 := by
    simp only [_root_.PMF.map, Function.comp_def, bind_apply_toReal_tsum]
    exact tsum_congr fun x => by cases pred x m <;> simp
  simp_rw [hterm]
  have hsumm (m : M) :
      Summable (fun x : α => (p x).toReal * if pred x m = true then (1 : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun x => by split_ifs <;> positivity)
      (fun x => by split_ifs <;> simp [ENNReal.toReal_nonneg]) (summable_toReal p)
  rw [← Summable.tsum_finsetSum (fun m _ => hsumm m)]
  have hsum_eq : (fun x : α => ∑ m : M, (p x).toReal * if pred x m = true then (1 : ℝ) else 0) =
      fun x : α => (p x).toReal * ∑ m : M, if pred x m = true then (1 : ℝ) else 0 :=
    funext fun _ => (Finset.mul_sum ..).symm
  rw [hsum_eq]
  refine tsum_toReal_mul_le_of_support p (hsum_eq ▸ summable_sum fun m _ => hsumm m) fun x hx => ?_
  simpa only [Finset.sum_boole] using Nat.cast_le.mpr (hcard x hx)

/-- A sample hits a list of keys with probability at most its length times the largest
allowed point mass. Repeated keys are allowed. -/
theorem toOuterMeasure_mem_list_le {κ : Type*} (p : PMF α) (f : α → κ) {δ : ℝ≥0∞}
    (hpoint : ∀ k, p.toOuterMeasure {a | f a = k} ≤ δ) (keys : List κ) :
    p.toOuterMeasure {a | f a ∈ keys} ≤ keys.length * δ := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    simpa only [List.mem_cons, Set.ofPred_or, List.length_cons, Nat.cast_add_one, add_mul,
      one_mul, add_comm] using
      (MeasureTheory.measure_union_le (μ := p.toOuterMeasure) {a | f a = k} {a | f a ∈ ks}).trans
        (add_le_add (hpoint k) ih)

/-- **Union bound for `List.any`**: if each element `b ∈ l` satisfies
`Pr_{a ← p}[P b a = true] ≤ δ`, then `Pr_{a ← p}[l.any (fun b => P b a) = true] ≤ l.length * δ`. -/
theorem toOuterMeasure_any_le {β : Type*} (p : PMF α) (l : List β) (P : β → α → Bool) {δ : ℝ≥0∞}
    (hstep : ∀ b ∈ l, p.toOuterMeasure {a | P b a = true} ≤ δ) :
    p.toOuterMeasure {a | l.any (fun b => P b a) = true} ≤ l.length * δ := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simpa only [List.any_cons, Bool.or_eq_true, Set.ofPred_or, List.length_cons,
      Nat.cast_add_one, add_mul, one_mul, add_comm] using
      (MeasureTheory.measure_union_le (μ := p.toOuterMeasure)
        {a | P hd a = true} {a | tl.any (fun b => P b a) = true}).trans
        (add_le_add (hstep hd List.mem_cons_self)
          (ih fun b hb => hstep b (List.mem_cons_of_mem hd hb)))

/-- **Union bound for association-list lookups**: if a key `f a` of an outcome `a ← p` equals
any fixed key with probability at most `δ`, then it is found in an association list `cache`
with probability at most `cache.length * δ`. -/
theorem toOuterMeasure_lookup_isSome_le {κ V : Type*} [BEq κ] [LawfulBEq κ] (p : PMF α)
    (f : α → κ) {δ : ℝ≥0∞} (hpoint : ∀ k, p.toOuterMeasure {a | f a = k} ≤ δ)
    (cache : List (κ × V)) :
    p.toOuterMeasure {a | (cache.lookup (f a)).isSome} ≤ cache.length * δ := by
  refine (p.toOuterMeasure.mono fun a ha => ?_).trans
    ((toOuterMeasure_mem_list_le p f hpoint (cache.map Prod.fst)).trans_eq
      (by rw [List.length_map]))
  obtain ⟨e, he, hit⟩ := List.lookup_isSome_iff.mp ha
  exact List.mem_map.mpr ⟨e, he, (eq_of_beq hit).symm⟩

/-- Finite union bound for Boolean predicates: if `f a = true` implies `P a b = true` for some
witness `b : β`, then `Pr[f a = true] ≤ ∑ b, Pr[P a b = true]`. -/
theorem sum_exists_eq_true_bind_le {β : Type*} [Fintype β]
    (μ : PMF α) (P : α → β → Bool) (f : α → Bool)
    (hf : ∀ a, f a = true → ∃ b, P a b = true) :
    (μ.bind fun a => _root_.PMF.pure (f a)) true ≤
      ∑ b : β, (μ.bind fun a => _root_.PMF.pure (P a b)) true := by
  have hcov : {a | f a = true} ⊆ ⋃ b ∈ (Finset.univ : Finset β), {a | P a b = true} :=
    fun a ha => let ⟨b, hb⟩ := hf a ha; Set.mem_iUnion₂.mpr ⟨b, Finset.mem_univ b, hb⟩
  have hle : μ.toOuterMeasure {a | f a = true} ≤
      ∑ b : β, μ.toOuterMeasure {a | P a b = true} :=
    (MeasureTheory.measure_mono hcov).trans
      (MeasureTheory.measure_biUnion_finset_le Finset.univ fun b => {a | P a b = true})
  simpa only [← bind_pure_decide_apply_true, Bool.decide_eq_true] using hle

/-- Tightness of pairwise-disjoint fibers under a monotone probability family: if each fiber
`fib a ⊆ all` has monotone outer measure bounded below in the limit by `μ a`, then the union
event `all` has limit probability `1` and every fiber achieves equality with `μ a`. -/
theorem iSup_disjoint_fiber_eq {β : Type*} (μ : PMF α) (ν : ℕ → PMF β)
    (fib : α → Set β) (all : Set β)
    (hmono : ∀ a, Monotone fun t => (ν t).toOuterMeasure (fib a))
    (hsub : ∀ a, fib a ⊆ all) (hdisj : Pairwise fun a₁ a₂ => Disjoint (fib a₁) (fib a₂))
    (hle : ∀ a, μ a ≤ ⨆ t, (ν t).toOuterMeasure (fib a)) :
    (⨆ t, (ν t).toOuterMeasure all) = 1 ∧
      ∀ a, (⨆ t, (ν t).toOuterMeasure (fib a)) = μ a := by
  have hsum_t (t : ℕ) :
      (∑' a, (ν t).toOuterMeasure (fib a)) ≤ (ν t).toOuterMeasure all := by
    have hunion : (⋃ a, fib a) ⊆ all := Set.iUnion_subset hsub
    refine le_trans ?_ ((ν t).toOuterMeasure.mono hunion)
    have hmem_ind : ∀ s : Set β, (ν t).toOuterMeasure s = ∑' b, s.indicator (ν t) b := fun s =>
      PMF.toOuterMeasure_apply (ν t) s
    change (∑' a, (ν t).toOuterMeasure (fib a)) ≤ (ν t).toOuterMeasure (⋃ a, fib a)
    simp_rw [hmem_ind]
    rw [tsum_comm]
    refine tsum_le_tsum fun b => ?_
    by_cases hb : b ∈ ⋃ a, fib a
    · obtain ⟨a₀, ha₀⟩ := Set.mem_iUnion.mp hb
      rw [Set.indicator_of_mem hb, tsum_eq_single a₀]
      · rw [Set.indicator_of_mem ha₀]
      · intro a hne
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) ha₀) _
    · rw [Set.indicator_of_notMem hb]
      exact le_of_eq (tsum_eq_zero_iff.mpr fun a =>
        Set.indicator_of_notMem (fun ha => hb (Set.mem_iUnion.mpr ⟨a, ha⟩)) _)
  have hsum_le : (∑' a, ⨆ t, (ν t).toOuterMeasure (fib a)) ≤ ⨆ t, (ν t).toOuterMeasure all := by
    rw [ENNReal.tsum_iSup_of_monotone hmono]
    exact iSup_le fun t => (hsum_t t).trans (le_iSup (fun k => (ν k).toOuterMeasure all) t)
  have hall_eq : (⨆ t, (ν t).toOuterMeasure all) = 1 :=
    le_antisymm (iSup_le fun t => toOuterMeasure_le_one (ν t) all)
      ((μ.tsum_coe ▸ tsum_le_tsum hle).trans hsum_le)
  have hzero : (∑' a, ((⨆ t, (ν t).toOuterMeasure (fib a)) - μ a)) = 0 := by
    refine nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp ?_)
    rw [← μ.tsum_coe, ← tsum_add, μ.tsum_coe, add_zero,
      tsum_congr fun a => add_tsub_cancel_of_le (hle a)]
    exact hsum_le.trans_eq hall_eq
  exact ⟨hall_eq, fun a => le_antisymm (tsub_eq_zero_iff_le.mp (tsum_eq_zero_iff.mp hzero a))
      (hle a)⟩

end Cslib.Probability.PMF
