/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.ResK
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Segerlind–Buss–Impagliazzo covering-number switching lemma

This module formalizes the covering-number switching lemma for small random restrictions from
Segerlind, Buss, and Impagliazzo [SegerlindBussImpagliazzo2004], together with the generic
DNF normalization, greedy packing-vs-cover dichotomy, and shallow decision-tree vocabulary reused
by both the `w`-CNF lower bound (`ResKLowerBound`) and the `Res(k) ⊊ Res(k + 1)` hierarchy
(`ResKHierarchy`).

Over the finite product space `ω : V → Fin (2 * M)`, `decodeRestrict M ω` fixes each variable
independently to `true` or `false` with probability `1 / (2 * M)` each and leaves it free with
probability `1 - 1 / M`. Every `k`-DNF `F` simplifies under `decodeRestrict M ω` to a function
computed by a `DecisionTree` of depth at most `sbiHeight M k b` except on a fraction at most
`(1 / 2 : ℝ) ^ b` of outcomes (`sbiSwitching_prob_le`).

The primary text of [SegerlindBussImpagliazzo2004] was not directly consulted for theorem-level
locators; the statements below are presented as self-contained formalizations in this library's
exact models.

## Main definitions

* `Cslib.Logic.PL.SBI.decodeCoord`, `Cslib.Logic.PL.SBI.decodeRestrict`,
  `Cslib.Logic.PL.SBI.restrictProb`: finite probability space for independent `1 / M` random
  restrictions.
* `Cslib.Logic.PL.SBI.termSatisfiedBy`, `Cslib.Logic.PL.SBI.normalizeDNF`,
  `Cslib.Logic.PL.SBI.termKeys`: DNF normalization and literal-key extraction.
* `Cslib.Logic.PL.SBI.sbiCover`, `Cslib.Logic.PL.SBI.sbiHeight`,
  `Cslib.Logic.PL.SBI.HasShallowTree`: cover thresholds, decision-tree depth bounds, and shallow
  decision-tree existence after restriction.

## Main results

* `Cslib.Logic.PL.SBI.normalizeDNF_spec`: deduplicating literals and dropping contradictory terms
  preserves DNF semantics while enforcing variable-nodup terms.
* `Cslib.Logic.PL.SBI.exists_disjoint_or_cover_by`: greedy key-disjoint packing vs. small
  key-cover dichotomy for `k`-DNFs without the empty term.
* `Cslib.Logic.PL.SBI.sbiSwitching_prob_le`: Segerlind–Buss–Impagliazzo covering-number switching
  lemma for small restrictions.

## Implementation notes

* `restrictProb M P` is defined via `Probability.PMF.uniformOfFintype (V → Fin (2 * M))` (with
  `0` on the empty sample space `M = 0`), so coordinate-disjoint events factor via
  `Probability.PMF.toOuterMeasure_pi_inter_eq_mul`.
* The packing-vs-cover dichotomy is parameterized by an arbitrary key map `key : Literal W → U`
  (`exists_disjoint_or_cover_by`), letting `ResKLowerBound` specialize to single variables
  (`Prod.fst`) and `ResKHierarchy` specialize to XOR blocks (`Prod.fst ∘ Prod.fst`).

## References

* [N. Segerlind, S. Buss, R. Impagliazzo, *A switching lemma for small restrictions and lower
  bounds for k-DNF resolution*][SegerlindBussImpagliazzo2004]
-/

public section

namespace Cslib.Logic.PL

namespace SBI

open Cslib.BitString Finset

/-! ### Finite probability space and independence for small restrictions -/

/-- Decode a coordinate sample in `Fin (2 * M)` into a partial truth value: `0 ↦ some true`,
`1 ↦ some false`, and all remaining `2 * M - 2` values map to `none` (free). -/
@[expose] def decodeCoord (M : ℕ) (a : Fin (2 * M)) : Option Bool :=
  if a.val = 0 then some true
  else if a.val = 1 then some false
  else none

/-- Decode a sample `ω : V → Fin (2 * M)` into a partial assignment of `V`. -/
@[expose] def decodeRestrict {V : Type*} (M : ℕ) (ω : V → Fin (2 * M)) :
    PartialAssignment V :=
  fun v => decodeCoord M (ω v)

private lemma card_decodeCoord_eq_some {M : ℕ} (hM : 1 ≤ M) (b : Bool) :
    (Finset.univ.filter fun a : Fin (2 * M) => decodeCoord M a = some b).card = 1 := by
  have hset : (Finset.univ.filter fun a : Fin (2 * M) => decodeCoord M a = some b) =
      {⟨if b then 0 else 1, by cases b <;> simp <;> omega⟩} := by
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, decodeCoord, Fin.ext_iff]
    cases b <;> split_ifs <;> simp_all
  rw [hset, card_singleton]

private lemma card_decodeCoord_ne_none {M : ℕ} (hM : 1 ≤ M) :
    (Finset.univ.filter fun a : Fin (2 * M) => decodeCoord M a ≠ none).card = 2 := by
  have hset : (Finset.univ.filter fun a : Fin (2 * M) => decodeCoord M a ≠ none) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext a
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, decodeCoord, Fin.ext_iff]
    split_ifs <;> simp_all
  rw [hset, card_pair (by simp [Fin.ext_iff])]

section RestrictProb

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform probability over the finite space `V → Fin (2 * M)` (zero when the space is empty). -/
@[expose] noncomputable def restrictProb (M : ℕ) (P : (V → Fin (2 * M)) → Prop) : ℝ :=
  open Classical in
  if _ : Nonempty (V → Fin (2 * M)) then
    ((Probability.PMF.uniformOfFintype (V → Fin (2 * M))).toOuterMeasure {ω | P ω}).toReal
  else 0

variable {M : ℕ}

private lemma restrictProb_eq_uniform [Nonempty (Fin (2 * M))]
    (P : (V → Fin (2 * M)) → Prop) :
    restrictProb M P =
      ((Probability.PMF.uniformOfFintype (V → Fin (2 * M))).toOuterMeasure {ω | P ω}).toReal := by
  simp [restrictProb, (inferInstance : Nonempty (V → Fin (2 * M)))]

private lemma restrictProb_nonneg (P : (V → Fin (2 * M)) → Prop) : 0 ≤ restrictProb M P := by
  classical
  unfold restrictProb
  split_ifs <;> positivity

private lemma restrictProb_eq_one_of_forall (hM : 1 ≤ M)
    {P : (V → Fin (2 * M)) → Prop} (h : ∀ ω, P ω) : restrictProb M P = 1 := by
  have : Nonempty (Fin (2 * M)) := ⟨⟨0, by omega⟩⟩
  rw [restrictProb_eq_uniform, Set.eq_univ_iff_forall.mpr h, PMF.toOuterMeasure_apply,
    Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]

private lemma restrictProb_eq_zero_of_not {P : (V → Fin (2 * M)) → Prop} (h : ∀ ω, ¬ P ω) :
    restrictProb M P = 0 := by
  classical
  simp [restrictProb, Set.eq_empty_iff_forall_notMem.mpr h]

private lemma restrictProb_and_of_disjoint (hM : 1 ≤ M) {S T : Finset V} (hST : Disjoint S T)
    {P Q : (V → Fin (2 * M)) → Prop}
    (hP : ∀ ω₁ ω₂, (∀ v ∈ S, ω₁ v = ω₂ v) → (P ω₁ ↔ P ω₂))
    (hQ : ∀ ω₁ ω₂, (∀ v ∈ T, ω₁ v = ω₂ v) → (Q ω₁ ↔ Q ω₂)) :
    restrictProb M (fun ω => P ω ∧ Q ω) = restrictProb M P * restrictProb M Q := by
  have : Nonempty (Fin (2 * M)) := ⟨⟨0, by omega⟩⟩
  simp only [restrictProb_eq_uniform, ← Probability.PMF.pi_uniformOfFintype]
  rw [Set.ofPred_and,
    Probability.PMF.toOuterMeasure_pi_inter_eq_mul _ (Finset.disjoint_coe.mpr hST)
      (fun _ _ h => propext (hP _ _ h)) (fun _ _ h => propext (hQ _ _ h)),
    ENNReal.toReal_mul]

/-- `restrictProb` is monotone with respect to pointwise implication of events. -/
theorem restrictProb_mono {P Q : (V → Fin (2 * M)) → Prop} (hPQ : ∀ ω, P ω → Q ω) :
    restrictProb M P ≤ restrictProb M Q := by
  classical
  unfold restrictProb
  split_ifs
  · exact ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hPQ)
  · exact le_rfl

private lemma restrictProb_eq_of_iff {P Q : (V → Fin (2 * M)) → Prop} (hPQ : ∀ ω, P ω ↔ Q ω) :
    restrictProb M P = restrictProb M Q :=
  congrArg (restrictProb M) (funext fun ω => propext (hPQ ω))

private lemma restrictProb_forall_coord (hM : 1 ≤ M) (S : Finset V)
    (P : V → Fin (2 * M) → Prop) [∀ v, DecidablePred (P v)] :
    restrictProb M (fun ω => ∀ v ∈ S, P v (ω v)) =
      ∏ v ∈ S, ((Finset.univ.filter (P v)).card : ℝ) / (2 * M : ℝ) := by
  have : Nonempty (Fin (2 * M)) := ⟨⟨0, by omega⟩⟩
  let E : V → Set (Fin (2 * M)) := fun v => if v ∈ S then {a | P v a} else Set.univ
  have hset : {ω : V → Fin (2 * M) | ∀ v ∈ S, P v (ω v)} = {ω | ∀ v, ω v ∈ E v} := by
    ext ω
    simp [E]
  rw [restrictProb_eq_uniform, hset, ← Probability.PMF.pi_uniformOfFintype,
    Probability.PMF.toOuterMeasure_pi_forall, ENNReal.toReal_prod,
    ← Finset.prod_subset (Finset.subset_univ S) fun v _ hv => by
      simp only [E, hv, ↓reduceIte, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe,
        ENNReal.toReal_one]]
  refine Finset.prod_congr rfl fun v hv => ?_
  simp only [E, hv, ↓reduceIte, Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Set.mem_ofPred_eq, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]

/-- Finite union bound for `restrictProb` over a `Fintype` index set. -/
theorem restrictProb_exists_le {α : Type*} [Fintype α] (P : α → (V → Fin (2 * M)) → Prop) :
    restrictProb M (fun ω => ∃ a, P a ω) ≤ ∑ a : α, restrictProb M (P a) := by
  classical
  unfold restrictProb
  split_ifs
  · rw [Set.ofPred_exists]
    simpa only [Finset.mem_univ, Set.iUnion_true] using
      Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le
        (Probability.PMF.uniformOfFintype _) Finset.univ fun a => {ω | P a ω}
  · simp

private lemma restrictProb_not (hM : 1 ≤ M) (P : (V → Fin (2 * M)) → Prop) :
    restrictProb M (fun ω => ¬ P ω) = 1 - restrictProb M P := by
  have : Nonempty (Fin (2 * M)) := ⟨⟨0, by omega⟩⟩
  rw [restrictProb_eq_uniform, restrictProb_eq_uniform]
  exact Probability.PMF.toOuterMeasure_toReal_compl
    (Probability.PMF.uniformOfFintype (V → Fin (2 * M))) {ω | P ω}

/-- Binary union bound for `restrictProb`. -/
theorem restrictProb_or_le (P Q : (V → Fin (2 * M)) → Prop) :
    restrictProb M (fun ω => P ω ∨ Q ω) ≤ restrictProb M P + restrictProb M Q := by
  classical
  unfold restrictProb
  split_ifs
  · exact Probability.PMF.toOuterMeasure_toReal_le_add _ fun _ h => h
  · simp

/-- Any event of probability strictly less than `1` fails on at least one sample `ω`. -/
theorem exists_not_of_restrictProb_lt_one (hM : 1 ≤ M)
    {P : (V → Fin (2 * M)) → Prop} (hlt : restrictProb M P < 1) :
    ∃ ω : V → Fin (2 * M), ¬ P ω := by
  by_contra hall
  push Not at hall
  linarith [restrictProb_eq_one_of_forall hM hall]

/-- Probability that every variable in a finite set `S` is fixed by `decodeRestrict M ω`. -/
theorem restrictProb_all_fixed (hM : 1 ≤ M) (S : Finset V) :
    restrictProb M (fun ω => ∀ v ∈ S, decodeCoord M (ω v) ≠ none) = (1 / (M : ℝ)) ^ S.card := by
  rw [restrictProb_forall_coord hM S (fun _ a => decodeCoord M a ≠ none), ← Finset.prod_const]
  refine Finset.prod_congr rfl fun _ _ => ?_
  rw [card_decodeCoord_ne_none hM]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hM0]

end RestrictProb

/-! ### DNF normalization and greedy packing-vs-cover dichotomy -/

section Normalize

variable {V : Type*} [DecidableEq V]

/-- Normalize a DNF by deduplicating each term and dropping contradictory terms. -/
@[expose] def normalizeDNF (F : DNF V) : DNF V :=
  (F.map List.dedup).filter fun t => t.all fun l => decide ((l.1, !l.2) ∉ t)

/-- Normalized terms have distinct variables, bounded length, and identical evaluation to `F`. -/
theorem normalizeDNF_spec {k : ℕ} {F : DNF V} (hk : DNF.termWidth F ≤ k) :
    (∀ t ∈ normalizeDNF F, (t.map Prod.fst).Nodup ∧ t.length ≤ k) ∧
    (∀ σ, (normalizeDNF F).eval σ = F.eval σ) := by
  refine ⟨?_, ?_⟩
  · intro t' ht'
    obtain ⟨hmem_map, hcons⟩ := List.mem_filter.1 ht'
    obtain ⟨t, htF, rfl⟩ := List.mem_map.1 hmem_map
    refine ⟨(List.nodup_dedup t).map_on fun ⟨vx, bx⟩ hx ⟨vy, by_⟩ hy heq => ?_, ?_⟩
    · have hopp : (vx, !bx) ∉ t.dedup := of_decide_eq_true (List.all_eq_true.1 hcons _ hx)
      cases bx <;> cases by_ <;> simp_all
    · rw [← List.card_toFinset]
      exact (DNF.termWidth_le_iff.1 hk) t htF
  · intro σ
    rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
    simp only [normalizeDNF, List.mem_filter, List.mem_map, List.all_eq_true, decide_eq_true_eq,
      Term.eval_eq_true_iff]
    constructor
    · rintro ⟨_, ⟨⟨t, htF, rfl⟩, -⟩, hev⟩
      exact ⟨t, htF, fun l hl => hev l (List.mem_dedup.2 hl)⟩
    · rintro ⟨t, htF, hev⟩
      refine ⟨t.dedup, ⟨⟨t, htF, rfl⟩, fun l hl hopp => ?_⟩,
        fun l hl => hev l (List.mem_dedup.1 hl)⟩
      have h1 := hev l (List.mem_dedup.1 hl)
      have h2 := hev (l.1, !l.2) (List.mem_dedup.1 hopp)
      cases l.2 <;> simp_all

end Normalize

section GreedyCover

variable {W U : Type*} [DecidableEq U]

/-- Finset of keys extracted from literals of a term `t` via `key : Literal W → U`. -/
@[expose] def termKeys (key : Literal W → U) (t : Term W) : Finset U :=
  (t.map key).toFinset

/-- Greedy maximal sublist of terms with pairwise disjoint `termKeys key`. -/
private def greedyDisjointBy (key : Literal W → U) : DNF W → List (Term W)
  | [] => []
  | t :: rest =>
    let ts := greedyDisjointBy key rest
    if ∀ u ∈ ts, Disjoint (termKeys key t) (termKeys key u) then t :: ts else ts

private lemma greedyDisjointBy_spec (key : Literal W → U) :
    ∀ F : DNF W,
      (∀ t ∈ greedyDisjointBy key F, t ∈ F) ∧
      (greedyDisjointBy key F).Pairwise
        (fun t₁ t₂ => Disjoint (termKeys key t₁) (termKeys key t₂)) ∧
      (∀ t ∈ F, t ≠ [] → ∃ u ∈ greedyDisjointBy key F,
        ¬ Disjoint (termKeys key t) (termKeys key u))
  | [] => by simp [greedyDisjointBy]
  | t :: rest => by
    obtain ⟨hsub, hpw, hmax⟩ := greedyDisjointBy_spec key rest
    simp only [greedyDisjointBy]
    split_ifs with h
    · refine ⟨fun u hu => by grind, List.pairwise_cons.2 ⟨h, hpw⟩, fun w hw hne => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil w hne
        exact ⟨w, List.mem_cons_self, Finset.not_disjoint_iff.2
          ⟨key l, List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩),
            List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩)⟩⟩
      · obtain ⟨u, hu, hnd⟩ := hmax w hw hne
        exact ⟨u, List.mem_cons_of_mem t hu, hnd⟩
    · refine ⟨fun u hu => List.mem_cons_of_mem t (hsub u hu), hpw, fun w hw hne => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · push Not at h
        exact h
      · exact hmax w hw hne

/-- Greedy key-disjoint packing vs. small key-cover dichotomy for a `k`-DNF without `[]`. -/
theorem exists_disjoint_or_cover_by (key : Literal W → U)
    {k : ℕ} {F : DNF W} (hk : ∀ t ∈ F, t.length ≤ k) (hnil : [] ∉ F) (s : ℕ) :
    (∃ ts : List (Term W), (∀ t ∈ ts, t ∈ F) ∧
      ts.Pairwise (fun t₁ t₂ => Disjoint (termKeys key t₁) (termKeys key t₂)) ∧
      s ≤ k * ts.length) ∨
    (∃ S : Finset U, S.card ≤ s ∧ ∀ t ∈ F, ∃ l ∈ t, key l ∈ S) := by
  classical
  let ts := greedyDisjointBy key F
  obtain ⟨hsub, hpw, hmax⟩ := greedyDisjointBy_spec key F
  by_cases hs : s ≤ k * ts.length
  · exact Or.inl ⟨ts, hsub, hpw, hs⟩
  · right
    let S : Finset U := ts.toFinset.biUnion (termKeys key)
    have hScard : S.card ≤ k * ts.length :=
      (Finset.card_biUnion_le.trans <|
        (Finset.sum_le_card_nsmul _ _ k fun t ht =>
          ((List.toFinset_card_le _).trans (List.length_map _).le).trans
            (hk t (hsub t (List.mem_toFinset.1 ht)))).trans <| by
          simpa [Nat.mul_comm] using Nat.mul_le_mul_right k (List.toFinset_card_le ts))
    refine ⟨S, hScard.trans (by omega), fun t ht => ?_⟩
    obtain ⟨u, hu, hnd⟩ := hmax t ht fun h => hnil (h ▸ ht)
    obtain ⟨_, hv1, hv2⟩ := Finset.not_disjoint_iff.1 hnd
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv1)
    exact ⟨l, hl, Finset.mem_biUnion.2 ⟨u, List.mem_toFinset.2 hu, hv2⟩⟩

end GreedyCover

/-! ### Term satisfaction probabilities under small restrictions -/

/-- A partial assignment fixes every literal of a term `t` to `true`. -/
@[expose] def termSatisfiedBy {V : Type*} (ρ : PartialAssignment V) (t : Term V) : Prop :=
  ∀ l ∈ t, ρ l.1 = some l.2

private lemma termSatisfiedBy_decodeRestrict_congr {V : Type*} [DecidableEq V] {M : ℕ}
    {t : Term V} {ω₁ ω₂ : V → Fin (2 * M)} (h : ∀ v ∈ termKeys Prod.fst t, ω₁ v = ω₂ v) :
    termSatisfiedBy (decodeRestrict M ω₁) t ↔ termSatisfiedBy (decodeRestrict M ω₂) t := by
  simp only [termSatisfiedBy, decodeRestrict]
  exact forall₂_congr fun l hl => by
    rw [h l.1 (List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩))]

section TermProb

variable {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}

private lemma restrictProb_termSatisfiedBy (hM : 1 ≤ M) (t : Term V)
    (hnd : (t.map Prod.fst).Nodup) :
    restrictProb M (fun ω => termSatisfiedBy (decodeRestrict M ω) t) =
      (1 / (2 * M : ℝ)) ^ t.length := by
  classical
  have hiff (ω : V → Fin (2 * M)) :
      termSatisfiedBy (decodeRestrict M ω) t ↔
        ∀ v ∈ termKeys Prod.fst t, ∀ l ∈ t, l.1 = v → decodeCoord M (ω v) = some l.2 := by
    simp only [termSatisfiedBy, decodeRestrict, termKeys, List.mem_toFinset, List.mem_map]
    grind
  rw [restrictProb_eq_of_iff hiff,
    restrictProb_forall_coord hM (termKeys Prod.fst t)
      (P := fun v a => ∀ l ∈ t, l.1 = v → decodeCoord M a = some l.2),
    ← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnd, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun v hv => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
  have huniq : ∀ l' ∈ t, l'.1 = l.1 → l'.2 = l.2 := fun l' hl' heq =>
    congrArg Prod.snd ((List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnd)).1 hnd l' hl' l hl heq)
  have hfilt : (Finset.univ.filter fun a : Fin (2 * M) =>
      ∀ l' ∈ t, l'.1 = l.1 → decodeCoord M a = some l'.2) =
      Finset.univ.filter fun a : Fin (2 * M) => decodeCoord M a = some l.2 :=
    Finset.filter_congr fun _ _ => ⟨fun h => h l hl rfl, fun h l' hl' heq => huniq l' hl' heq ▸ h⟩
  rw [hfilt, card_decodeCoord_eq_some hM l.2, Nat.cast_one]

private lemma restrictProb_forall_not_termSatisfiedBy {k : ℕ} (hM : 1 ≤ M) :
    ∀ (ts : List (Term V)),
      (∀ t ∈ ts, (t.map Prod.fst).Nodup ∧ t.length ≤ k) →
      ts.Pairwise (fun t₁ t₂ => Disjoint (termKeys Prod.fst t₁) (termKeys Prod.fst t₂)) →
      restrictProb M (fun ω => ∀ t ∈ ts, ¬ termSatisfiedBy (decodeRestrict M ω) t) ≤
        (1 - (1 / (2 * M : ℝ)) ^ k) ^ ts.length
  | [], _, _ => by
    rw [List.length_nil, pow_zero]
    exact (restrictProb_eq_one_of_forall hM fun _ _ hl => absurd hl List.not_mem_nil).le
  | t :: rest, hts, hpw => by
    classical
    obtain ⟨hdisj_t, hpw_rest⟩ := List.pairwise_cons.1 hpw
    have ht := hts t List.mem_cons_self
    have hdisj : Disjoint (termKeys Prod.fst t) (rest.toFinset.biUnion (termKeys Prod.fst)) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun u hu => hdisj_t u (List.mem_toFinset.1 hu)
    rw [restrictProb_eq_of_iff (fun _ => List.forall_mem_cons),
      restrictProb_and_of_disjoint hM hdisj
      (fun _ _ h => not_congr (termSatisfiedBy_decodeRestrict_congr h))
      (fun _ _ h => forall₂_congr fun u hu => not_congr <|
        termSatisfiedBy_decodeRestrict_congr fun v hv =>
          h v (Finset.mem_biUnion.2 ⟨u, List.mem_toFinset.2 hu, hv⟩)),
      restrictProb_not hM, restrictProb_termSatisfiedBy hM t ht.1, List.length_cons, pow_succ']
    have hq_le1 : 1 / (2 * M : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : 1 ≤ 2 * M))
    have h1 : 1 - (1 / (2 * M : ℝ)) ^ t.length ≤ 1 - (1 / (2 * M : ℝ)) ^ k :=
      sub_le_sub_left (pow_le_pow_of_le_one (by positivity) hq_le1 ht.2) 1
    exact mul_le_mul h1
      (restrictProb_forall_not_termSatisfiedBy hM rest
        (fun u hu => hts u (List.mem_cons_of_mem t hu)) hpw_rest)
      (restrictProb_nonneg _) (sub_nonneg.2 (pow_le_one₀ (by positivity) hq_le1))

end TermProb

/-! ### Variable-cover substitution and decision-tree query lifting -/

section CoverSubst

variable {V : Type*} [DecidableEq V]

/-- Restrict a DNF by an assignment `α : S → Bool` to a finset of variables `S`. -/
private def substFinset (F : DNF V) (S : Finset V) (α : S → Bool) : DNF V :=
  F.filterMap fun t =>
    if ∀ l ∈ t, ∀ h : l.1 ∈ S, α ⟨l.1, h⟩ = l.2 then
      some (t.filter fun l => decide (l.1 ∉ S))
    else
      none

private lemma substFinset_width_le {k : ℕ} {F : DNF V} {S : Finset V}
    (hk : ∀ t ∈ F, t.length ≤ k + 1) (hcov : ∀ t ∈ F, ∃ l ∈ t, l.1 ∈ S) (α : S → Bool) :
    DNF.termWidth (substFinset F S α) ≤ k := by
  rw [DNF.termWidth_le_iff]
  intro t' ht'
  obtain ⟨t, htF, hspec⟩ := List.mem_filterMap.1 ht'
  split_ifs at hspec with hok
  · cases hspec
    obtain ⟨l, hl, hlS⟩ := hcov t htF
    have hlt : (t.filter fun x => decide (x.1 ∉ S)).length < t.length :=
      List.length_filter_lt_length_iff_exists.2 ⟨l, hl, by simp [hlS]⟩
    exact (List.toFinset_card_le _).trans (Nat.le_of_lt_succ (hlt.trans_le (hk t htF)))

private lemma eval_substFinset (F : DNF V) (S : Finset V) (α : S → Bool) {x : V → Bool}
    (hx : ∀ v (hv : v ∈ S), x v = α ⟨v, hv⟩) :
    (substFinset F S α).eval x = F.eval x := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨t', ht', hev'⟩
    obtain ⟨t, htF, hspec⟩ := List.mem_filterMap.1 ht'
    split_ifs at hspec with hok
    · cases hspec
      refine ⟨t, htF, (Term.eval_eq_true_iff x t).2 fun l hl => ?_⟩
      by_cases hlS : l.1 ∈ S
      · rw [hx l.1 hlS, hok l hl hlS]
      · exact (Term.eval_eq_true_iff x _).1 hev' l (List.mem_filter.2 ⟨hl, by simp [hlS]⟩)
  · rintro ⟨t, htF, hev⟩
    have hok : ∀ l ∈ t, ∀ h : l.1 ∈ S, α ⟨l.1, h⟩ = l.2 := fun l hl h =>
      (hx l.1 h).symm.trans ((Term.eval_eq_true_iff x t).1 hev l hl)
    refine ⟨t.filter fun l => decide (l.1 ∉ S),
      List.mem_filterMap.2 ⟨t, htF, ite_eq_left_iff.2 fun h => absurd hok h⟩,
      (Term.eval_eq_true_iff x _).2 fun l hl =>
        (Term.eval_eq_true_iff x t).1 hev l (List.mem_filter.1 hl).1⟩

/-- Build a decision tree querying the free variables of `L` under `ρ`, then branching to the
corresponding leaf tree `leafTree α`. -/
private def queryList (ρ : PartialAssignment V) :
    List V → ((V → Bool) → DecisionTree V Bool) → (V → Bool) → DecisionTree V Bool
  | [], leafTree, acc => leafTree acc
  | v :: rest, leafTree, acc =>
    match ρ v with
    | some b => queryList ρ rest leafTree (Function.update acc v b)
    | none =>
      DecisionTree.node v
        (queryList ρ rest leafTree (Function.update acc v false))
        (queryList ρ rest leafTree (Function.update acc v true))

private lemma depth_queryList_le (ρ : PartialAssignment V) (h : ℕ) :
    ∀ (L : List V) (leafTree : (V → Bool) → DecisionTree V Bool) (acc : V → Bool),
      (∀ α, (leafTree α).depth ≤ h) →
      (queryList ρ L leafTree acc).depth ≤ L.length + h
  | [], _, acc, hleaf => by simpa [queryList] using hleaf acc
  | v :: rest, leafTree, acc, hleaf => by
    simp only [queryList, List.length_cons]
    cases ρ v with
    | some b => exact (depth_queryList_le ρ h rest leafTree _ hleaf).trans (by omega)
    | none =>
      simp only [DecisionTree.depth]
      have h0 := depth_queryList_le ρ h rest leafTree (Function.update acc v false) hleaf
      have h1 := depth_queryList_le ρ h rest leafTree (Function.update acc v true) hleaf
      omega

private lemma eval_queryList (ρ : PartialAssignment V) :
    ∀ (L : List V) (leafTree : (V → Bool) → DecisionTree V Bool)
      (acc x : V → Bool),
      ∃ α : V → Bool,
        (∀ v ∈ L, α v = ρ.fill x v) ∧
        (∀ v ∉ L, α v = acc v) ∧
        (queryList ρ L leafTree acc).eval x = (leafTree α).eval x
  | [], _, acc, _ => ⟨acc, by simp, fun _ _ => rfl, rfl⟩
  | v :: rest, leafTree, acc, x => by
    have hstep : (queryList ρ (v :: rest) leafTree acc).eval x =
        (queryList ρ rest leafTree (Function.update acc v (ρ.fill x v))).eval x := by
      simp only [queryList]
      cases hρ : ρ v with
      | some b => simp [PartialAssignment.fill_of_eq_some hρ]
      | none =>
        simp only [DecisionTree.eval, PartialAssignment.fill_of_eq_none hρ]
        cases x v <;> rfl
    obtain ⟨α, hαL, hαout, hev⟩ :=
      eval_queryList ρ rest leafTree (Function.update acc v (ρ.fill x v)) x
    refine ⟨α, ?_, ?_, hstep.trans hev⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · by_cases hur : u ∈ rest
        · exact hαL u hur
        · rw [hαout u hur, Function.update_self]
      · exact hαL u hu
    · intro u hu
      rw [hαout u fun h => hu (List.mem_cons_of_mem v h),
        Function.update_of_ne fun h : u = v => hu (h ▸ List.mem_cons_self)]

end CoverSubst

/-! ### Cover thresholds, shallow decision trees, and the SBI switching lemma -/

/-- Cover threshold at level `k` for target failure exponent `b` and restriction parameter `M`. -/
@[expose] def sbiCover (M k b : ℕ) : ℕ :=
  k * b * (2 * M) ^ k

/-- Decision-tree depth bound in the SBI covering-number switching lemma. -/
@[expose] def sbiHeight (M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => sbiCover M (k + 1) b + sbiHeight M k (b + sbiCover M (k + 1) b)

private lemma add_sbiHeight_le (M : ℕ) (hM : 1 ≤ M) :
    ∀ k b : ℕ, b + sbiHeight M k b ≤ b * (k + 1) ^ k * (2 * M) ^ (k * (k + 1) / 2)
  | 0, b => by simp [sbiHeight]
  | k + 1, b => by
    simp only [sbiHeight]
    rw [← add_assoc]
    have hstep : b + sbiCover M (k + 1) b ≤ b * (k + 2) * (2 * M) ^ (k + 1) := by
      simp only [sbiCover]
      nlinarith [Nat.one_le_pow (k + 1) (2 * M) (by omega)]
    have htri : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
      rw [← Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      congr 1
      ring
    calc (b + sbiCover M (k + 1) b) + sbiHeight M k (b + sbiCover M (k + 1) b)
        ≤ (b + sbiCover M (k + 1) b) * (k + 1) ^ k * (2 * M) ^ (k * (k + 1) / 2) :=
          add_sbiHeight_le M hM k _
      _ ≤ (b * (k + 2) * (2 * M) ^ (k + 1)) * (k + 2) ^ k * (2 * M) ^ (k * (k + 1) / 2) := by
          gcongr
          omega
      _ = b * (k + 2) ^ (k + 1) * (2 * M) ^ ((k + 1) * (k + 2) / 2) := by
          rw [← htri, pow_succ', pow_add]
          ring

/-- Explicit upper bound on `sbiHeight M k b`. -/
theorem sbiHeight_le (M k b : ℕ) :
    sbiHeight M k b ≤ b * (k + 1) ^ k * (2 * M) ^ (k * (k + 1) / 2) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · suffices ∀ k b, sbiHeight 0 k b = 0 by simp [this]
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro b
      simp [sbiHeight, sbiCover, ih]
  · exact (Nat.le_add_left _ _).trans (add_sbiHeight_le M hM k b)

/-- Predicate saying `F ↾ ρ` has a decision tree of depth at most `h`. -/
@[expose] def HasShallowTree {V : Type*} (F : DNF V) (ρ : PartialAssignment V) (h : ℕ) : Prop :=
  ∃ T : DecisionTree V Bool, T.depth ≤ h ∧ T.Computes (fun x => F.eval (ρ.fill x))

/-- Semantically equivalent DNFs have the same shallow decision-tree depth under any restriction. -/
theorem hasShallowTree_iff_of_eval_eq {V : Type*} {F₁ F₂ : DNF V}
    (heq : ∀ σ, F₁.eval σ = F₂.eval σ) (ρ : PartialAssignment V) (h : ℕ) :
    HasShallowTree F₁ ρ h ↔ HasShallowTree F₂ ρ h :=
  exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => by simp only [heq]

/-- A `0`-width DNF is constant under every restriction, so it has a depth-`0` decision tree. -/
theorem hasShallowTree_zero_of_termWidth_zero {V : Type*} [DecidableEq V] {F : DNF V}
    (hF : DNF.termWidth F ≤ 0) (ρ : PartialAssignment V) : HasShallowTree F ρ 0 := by
  by_cases hnil : [] ∈ F
  · exact ⟨DecisionTree.leaf true, le_rfl,
      fun x => ((DNF.eval_eq_true_iff _ F).mpr ⟨[], hnil, rfl⟩).symm⟩
  · refine ⟨DecisionTree.leaf false, le_rfl, fun x => ?_⟩
    simp only [DecisionTree.eval_leaf]
    symm
    rw [Bool.eq_false_iff, ne_eq, DNF.eval_eq_true_iff]
    rintro ⟨t, htF, -⟩
    have h0 : t.toFinset = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp (DNF.termWidth_le_iff.mp hF t htF))
    have hnil_t : t = [] := List.eq_nil_iff_forall_not_mem.mpr fun l hl => by
      simpa [h0] using List.mem_toFinset.mpr hl
    exact hnil (hnil_t ▸ htF)

/-- If a restriction satisfies some term of `F`, then `F ↾ ρ` evaluates to `true` and admits a
depth-`0` (hence depth-`≤ h`) decision tree. -/
theorem hasShallowTree_of_termSatisfiedBy {V : Type*} {F : DNF V} {ρ : PartialAssignment V}
    {h : ℕ} {t : Term V} (ht : t ∈ F) (hsat : termSatisfiedBy ρ t) :
    HasShallowTree F ρ h := by
  refine ⟨DecisionTree.leaf true, Nat.zero_le _, fun x => ?_⟩
  simp only [DecisionTree.eval_leaf]
  symm
  rw [DNF.eval_eq_true_iff]
  exact ⟨t, ht, (Term.eval_eq_true_iff _ t).mpr fun l hl =>
    PartialAssignment.fill_of_eq_some (hsat l hl) x⟩

/-- Exponential packing bound `(1 - (1 / D) ^ k) ^ m ≤ (1 / 2) ^ b` when `b * D ^ k ≤ m`. -/
theorem one_sub_inv_pow_le_half_pow {D : ℝ} (hD : 1 ≤ D) {k b m : ℕ}
    (hm : (b : ℝ) * D ^ k ≤ (m : ℝ)) :
    (1 - (1 / D) ^ k) ^ m ≤ (1 / 2 : ℝ) ^ b := by
  have hDpos : (0 : ℝ) < D := by linarith
  have hq_le1 : (1 / D) ^ k ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hDpos).mpr hD)
  refine (pow_le_pow_left₀ (by linarith)
    (show 1 - (1 / D) ^ k ≤ Real.exp (-((1 / D) ^ k)) by
      linarith [Real.add_one_le_exp (-((1 / D) ^ k))]) m).trans ?_
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hbm : (b : ℝ) ≤ (m : ℝ) * (1 / D) ^ k := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hm
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  real_log [he]

/-- Union-bound cancellation `2 ^ a * (1 / 2) ^ (b + C) ≤ (1 / 2) ^ b` when `a ≤ C`. -/
theorem two_pow_mul_half_pow_add_le {a C b : ℕ} (ha : a ≤ C) :
    ((2 ^ a : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (b + C) ≤ (1 / 2 : ℝ) ^ b := by
  calc ((2 ^ a : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (b + C)
      ≤ (2 : ℝ) ^ C * (1 / 2 : ℝ) ^ (b + C) := by
        push_cast
        gcongr
        norm_num
    _ = (1 / 2 : ℝ) ^ b := by
        rw [pow_add, one_div, inv_pow, inv_pow]
        field_simp

private lemma hasShallowTree_of_cover_subst {V : Type*} [DecidableEq V] {F : DNF V}
    {ρ : PartialAssignment V} {S : Finset V} {c h : ℕ} (hScard : S.card ≤ c)
    (hall : ∀ α : S → Bool, HasShallowTree (substFinset F S α) ρ h) :
    HasShallowTree F ρ (c + h) := by
  choose T hTd hTc using hall
  let leafTree : (V → Bool) → DecisionTree V Bool := fun acc => T fun v => acc v.val
  refine ⟨queryList ρ S.toList leafTree (fun _ => false), ?_, fun x => ?_⟩
  · have hdepth := depth_queryList_le ρ h S.toList leafTree (fun _ => false) fun acc => hTd _
    rw [Finset.length_toList] at hdepth
    exact hdepth.trans (Nat.add_le_add_right hScard h)
  · obtain ⟨α, hαL, -, hev⟩ := eval_queryList ρ S.toList leafTree (fun _ => false) x
    rw [hev, hTc (fun v => α v.val) x]
    exact eval_substFinset F S (fun v => α v.val) fun v hv =>
      (hαL v (Finset.mem_toList.mpr hv)).symm

/-- **Segerlind–Buss–Impagliazzo covering-number switching lemma for small restrictions**
[SegerlindBussImpagliazzo2004]: for every `k`-DNF `F` over `V` and every `M ≥ 1`, `b : ℕ`, the
fraction of random restrictions `ω : V → Fin (2 * M)` under which `F ↾ ρ` fails to have a decision
tree of depth at most `sbiHeight M k b` is at most `(1 / 2 : ℝ) ^ b`. -/
theorem sbiSwitching_prob_le {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ} (hM : 1 ≤ M) :
    ∀ (k b : ℕ) (F : DNF V), DNF.termWidth F ≤ k →
      restrictProb M (fun ω => ¬ HasShallowTree F (decodeRestrict M ω) (sbiHeight M k b)) ≤
        (1 / 2 : ℝ) ^ b
  | 0, b, F, hk => by
    rw [sbiHeight, restrictProb_eq_zero_of_not fun ω =>
      not_not.mpr (hasShallowTree_zero_of_termWidth_zero hk (decodeRestrict M ω))]
    positivity
  | k + 1, b, F, hk => by
    classical
    let F' := normalizeDNF F
    obtain ⟨hF'spec, hF'eval⟩ := normalizeDNF_spec hk
    rw [restrictProb_eq_of_iff fun ω =>
      not_congr (hasShallowTree_iff_of_eval_eq (fun σ => (hF'eval σ).symm)
        (decodeRestrict M ω) (sbiHeight M (k + 1) b))]
    by_cases hnil : [] ∈ F'
    · rw [restrictProb_eq_zero_of_not fun ω =>
        not_not.mpr (hasShallowTree_of_termSatisfiedBy hnil fun _ hl => (List.not_mem_nil hl).elim)]
      positivity
    · rcases exists_disjoint_or_cover_by Prod.fst (fun t ht => (hF'spec t ht).2) hnil
          (sbiCover M (k + 1) b) with ⟨ts, hts_sub, hts_pw, hts_len⟩ | ⟨S, hScard, hScov⟩
      · have hm : b * (2 * M) ^ (k + 1) ≤ ts.length :=
          Nat.le_of_mul_le_mul_left (by simpa [sbiCover, mul_assoc] using hts_len) (Nat.succ_pos k)
        exact ((restrictProb_mono fun ω hbad t ht hsat =>
            hbad (hasShallowTree_of_termSatisfiedBy (hts_sub t ht) hsat)).trans
          (restrictProb_forall_not_termSatisfiedBy hM ts
            (fun t ht => hF'spec t (hts_sub t ht)) hts_pw)).trans
          (one_sub_inv_pow_le_half_pow (by exact_mod_cast (by omega : 1 ≤ 2 * M))
            (by exact_mod_cast hm))
      · let b' := b + sbiCover M (k + 1) b
        calc restrictProb M (fun ω =>
                ¬ HasShallowTree F' (decodeRestrict M ω) (sbiHeight M (k + 1) b))
            ≤ ∑ α : S → Bool, restrictProb M (fun ω =>
                ¬ HasShallowTree (substFinset F' S α) (decodeRestrict M ω) (sbiHeight M k b')) :=
              (restrictProb_mono fun ω hbad =>
                not_forall.mp fun hall => hbad (hasShallowTree_of_cover_subst hScard hall)).trans
                (restrictProb_exists_le _)
          _ ≤ (Fintype.card (S → Bool) : ℝ) * (1 / 2 : ℝ) ^ b' := by
              simpa only [Finset.card_univ, nsmul_eq_mul] using
                Finset.sum_le_card_nsmul Finset.univ _ ((1 / 2 : ℝ) ^ b') fun α _ =>
                  sbiSwitching_prob_le hM k b' (substFinset F' S α)
                    (substFinset_width_le (fun t ht => (hF'spec t ht).2) hScov α)
          _ ≤ (1 / 2 : ℝ) ^ b := by
              simpa [Fintype.card_fun] using two_pow_mul_half_pow_add_le hScard

end SBI

end Cslib.Logic.PL
