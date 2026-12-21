/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal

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
  simp only [PMF.toOuterMeasure_apply, Set.indicator_union_of_disjoint h, tsum_add]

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
  (ENNReal.toReal_mono (toOuterMeasure_ne_top p _) (p.toOuterMeasure.mono fun _ hx =>
    (hsub _ hx).elim fun _ ⟨hi, hxi⟩ => Set.mem_biUnion hi hxi)).trans <|
    (toOuterMeasure_toReal_biUnion_finset_le p J B).trans
      ((Finset.sum_le_card_nsmul J _ c hB).trans_eq (nsmul_eq_mul _ _))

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
  let ev (q : Finset ι) : Set α := {ω | ∃ a ∈ q, ∃ b ∈ q, a ≠ b ∧ event ω a b}
  refine ((MeasureTheory.measure_mono (t := ⋃ q ∈ s.powersetCard 2, ev q) ?_).trans
    (MeasureTheory.measure_biUnion_finset_le _ _)).trans ?_
  · rintro ω ⟨a, ha, b, hb, hne, hp⟩
    exact Set.mem_iUnion₂.mpr ⟨{a, b}, Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb), Finset.card_pair hne⟩,
      a, by simp, b, by simp, hne, hp⟩
  · refine (Finset.sum_le_card_nsmul _ _ ε fun q hq => ?_).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_powersetCard])
    obtain ⟨hsub, a, b, hab, rfl⟩ := (Finset.mem_powersetCard.mp hq).imp_right Finset.card_eq_two.mp
    refine (MeasureTheory.measure_mono (s := ev {a, b}) fun ω ⟨x, hx, y, hy, hxy, he⟩ => ?_).trans
      (h a (hsub (by simp)) b (hsub (by simp)) hab)
    grind

/-- If each outcome in the support of `p : PMF α` satisfies `pred x m = true` for at most `Q`
indices `m : M`, then the sum over `m : M` of `Pr_{x ← p}[pred x m = true]` is at most `Q`. -/
theorem sum_toReal_indicator_le {M : Type*} [Fintype M] (p : PMF α)
    (pred : α → M → Bool) (Q : ℕ)
    (hcard : ∀ x ∈ p.support, (Finset.univ.filter fun m => pred x m = true).card ≤ Q) :
    (∑ m : M, ((p.map fun x => pred x m) true).toReal) ≤ (Q : ℝ) := by
  suffices ∑ m : M, (p.map fun x => pred x m) true ≤ (Q : ℝ≥0∞) by ennreal_to_real using this
  simp only [PMF.map_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine (tsum_le_tsum fun x => ?_).trans_eq (by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul])
  by_cases hx : x ∈ p.support
  · simpa only [Finset.sum_ite, Finset.sum_const, mul_zero, add_zero, nsmul_eq_mul,
      mul_comm _ (p x), @eq_comm _ true] using mul_le_mul_right (Nat.cast_le.mpr (hcard x hx)) (p x)
  · simp [(p.apply_eq_zero_iff x).mpr hx]

private theorem toOuterMeasure_exists_mem_list_le {β : Type*} (p : PMF α) (l : List β)
    (P : β → α → Prop) {δ : ℝ≥0∞} (hstep : ∀ b ∈ l, p.toOuterMeasure {a | P b a} ≤ δ) :
    p.toOuterMeasure {a | ∃ b ∈ l, P b a} ≤ l.length * δ := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simpa only [List.mem_cons, exists_eq_or_imp, Set.ofPred_or, List.length_cons,
      Nat.cast_add_one, add_mul, one_mul, add_comm] using
      (MeasureTheory.measure_union_le (μ := p.toOuterMeasure) {a | P hd a} _).trans
        (add_le_add (hstep _ List.mem_cons_self) (ih fun _ h => hstep _ (List.mem_cons_of_mem _ h)))

/-- A sample hits a list of keys with probability at most its length times the largest
allowed point mass. Repeated keys are allowed. -/
theorem toOuterMeasure_mem_list_le {κ : Type*} (p : PMF α) (f : α → κ) {δ : ℝ≥0∞}
    (hpoint : ∀ k, p.toOuterMeasure {a | f a = k} ≤ δ) (keys : List κ) :
    p.toOuterMeasure {a | f a ∈ keys} ≤ keys.length * δ := by
  simpa only [exists_eq_right'] using
    toOuterMeasure_exists_mem_list_le p keys (fun k a => f a = k) fun k _ => hpoint k

/-- **Union bound for `List.any`**: if each element `b ∈ l` satisfies
`Pr_{a ← p}[P b a = true] ≤ δ`, then `Pr_{a ← p}[l.any (fun b => P b a) = true] ≤ l.length * δ`. -/
theorem toOuterMeasure_any_le {β : Type*} (p : PMF α) (l : List β) (P : β → α → Bool) {δ : ℝ≥0∞}
    (hstep : ∀ b ∈ l, p.toOuterMeasure {a | P b a = true} ≤ δ) :
    p.toOuterMeasure {a | l.any (fun b => P b a) = true} ≤ l.length * δ := by
  simpa only [List.any_eq_true] using
    toOuterMeasure_exists_mem_list_le p l (fun b a => P b a = true) hstep

/-- **Union bound for association-list lookups**: if a key `f a` of an outcome `a ← p` equals
any fixed key with probability at most `δ`, then it is found in an association list `cache`
with probability at most `cache.length * δ`. -/
theorem toOuterMeasure_lookup_isSome_le {κ V : Type*} [BEq κ] [LawfulBEq κ] (p : PMF α)
    (f : α → κ) {δ : ℝ≥0∞} (hpoint : ∀ k, p.toOuterMeasure {a | f a = k} ≤ δ)
    (cache : List (κ × V)) :
    p.toOuterMeasure {a | (cache.lookup (f a)).isSome} ≤ cache.length * δ := by
  simpa only [List.lookup_isSome_iff, beq_iff_eq, @eq_comm _ (f _)] using
    toOuterMeasure_exists_mem_list_le p cache (fun e a => f a = e.1) fun e _ => hpoint e.1

/-- Finite union bound for Boolean predicates: if `f a = true` implies `P a b = true` for some
witness `b : β`, then `Pr[f a = true] ≤ ∑ b, Pr[P a b = true]`. -/
theorem sum_exists_eq_true_bind_le {β : Type*} [Fintype β]
    (μ : PMF α) (P : α → β → Bool) (f : α → Bool)
    (hf : ∀ a, f a = true → ∃ b, P a b = true) :
    (μ.bind fun a => _root_.PMF.pure (f a)) true ≤
      ∑ b : β, (μ.bind fun a => _root_.PMF.pure (P a b)) true := by
  simpa only [← bind_pure_decide_apply_true, Bool.decide_eq_true] using
    (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) (s := {a | f a = true}) fun a ha =>
      Set.mem_iUnion.mpr (hf a ha)).trans
      (MeasureTheory.measure_iUnion_fintype_le μ.toOuterMeasure fun b => {a | P a b = true})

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
  have hsum_le : (∑' a, ⨆ t, (ν t).toOuterMeasure (fib a)) ≤ ⨆ t, (ν t).toOuterMeasure all := by
    rw [ENNReal.tsum_iSup_of_monotone hmono]
    refine iSup_le fun t => (tsum_eq_iSup_sum.trans_le <| iSup_le fun J => ?_).trans
      (le_iSup (fun k => (ν k).toOuterMeasure all) t)
    rw [← toOuterMeasure_biUnion_finset (ν t) J (hdisj.set_pairwise _)]
    exact (ν t).toOuterMeasure.mono (Set.iUnion₂_subset fun a _ => hsub a)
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
