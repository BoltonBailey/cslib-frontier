/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Relation.Acyclic
public import CslibFrontier.GameTheory.SocialChoice.StochasticDominance
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith

/-!
# Random assignment: stochastic dominance, efficiency, fairness and incentives

Foundations for the house allocation / random assignment problem with `n` agents and `n`
indivisible objects (`Fin n`), without monetary transfers and without initial endowments,
following the framework of Bogomolnaia and Moulin ([BogomolnaiaMoulin2001]; note: the primary
article PDF has not been consulted locally, so theorem/lemma/page numbers are not cited).

A **strict preference profile** `p : Profile n` assigns to each agent `i : Fin n` a bijection
`p i : Equiv.Perm (Fin n)` listing agent `i`'s strict ranking from best (`k = 0`) to worst
(`k = n - 1`). Thus `p i k` is agent `i`'s `k`-th preferred object, and `(p i).symm o` is the
rank of object `o` in agent `i`'s preference order (smaller rank means strictly preferred).

A **random assignment** (probabilistic assignment / bistochastic matrix) is a matrix
`P : Matrix (Fin n) (Fin n) ℝ` lying in `doublyStochastic ℝ (Fin n)`. Entry `P i o` is the
probability that agent `i` receives object `o`. By Birkhoff's theorem (already formalized in
Mathlib as `exists_eq_sum_perm_of_mem_doublyStochastic`), every doubly stochastic matrix can be
realized as a probability distribution over deterministic assignments `Equiv.Perm (Fin n)`.

## Main definitions

* `Cslib.GameTheory.RandomAssignment.Profile`: strict preference profiles `Fin n → Equiv.Perm`.
* `Cslib.GameTheory.RandomAssignment.AssignmentRule`: maps profiles to `Matrix (Fin n) (Fin n) ℝ`.
* `Cslib.GameTheory.RandomAssignment.SDDominates` / `SDDominatesStrict`: first-order stochastic
  dominance relative to a strict ranking `π` (abbreviations for
  `Cslib.GameTheory.SocialChoice.SDDominates` / `SDDominatesStrict` along `Ranking.ofPerm π`).
* `Cslib.GameTheory.RandomAssignment.IsEqualTreatmentOfEquals`: equal agents get equal lotteries.
* `Cslib.GameTheory.RandomAssignment.IsSDEnvyFree`: `sd`-envy-freeness.
* `Cslib.GameTheory.RandomAssignment.IsSDEfficient`: ordinal (`sd`-) efficiency.
* `Cslib.GameTheory.RandomAssignment.IsExPostEfficient`: convex combination of Pareto-efficient
  deterministic matchings.
* `Cslib.GameTheory.RandomAssignment.IsSDStrategyProof` / `IsWeaklySDStrategyProof`: strong and
  weak `sd`-strategy-proofness.
* `Cslib.GameTheory.RandomAssignment.tradeRel`: the pairwise trade relation `a ≻_P b`.

## Main results

* `Cslib.GameTheory.RandomAssignment.sdDominates_iff_forall_antitone`: first-order stochastic
  dominance is equivalent to weakly higher expected utility under every rank-consistent utility.
* `Cslib.GameTheory.RandomAssignment.isSDEfficient_iff_isAcyclicTrade`: a doubly stochastic matrix
  is `sd`-efficient if and only if its trade relation `tradeRel p P` is `Relation.Acyclic`.
* `Cslib.GameTheory.RandomAssignment.IsSDEfficient.isExPostEfficient`: `sd`-efficiency implies
  ex-post efficiency (via Mathlib's Birkhoff–von Neumann theorem).
* `Cslib.GameTheory.RandomAssignment.IsSDStrategyProof.adjSwap_invariance`: adjacent-swap
  invariance under `sd`-strategy-proof rules.

## References

* [BogomolnaiaMoulin2001] (primary article PDF not consulted; section/theorem locators
  unverified).
-/

public section

namespace Cslib.GameTheory.RandomAssignment

open Finset Matrix

/-- A strict preference profile for `n` agents over `n` objects. Agent `i`'s `k`-th preferred
object is `p i k`, with `0` most preferred and `n - 1` least preferred. Thus `(p i).symm o` is the
rank of object `o` for agent `i`. -/
abbrev Profile (n : ℕ) : Type := Fin n → Equiv.Perm (Fin n)

/-- A random assignment rule maps a preference profile to an `n × n` real matrix whose `(i, o)`
entry represents the probability that agent `i` receives object `o`. -/
abbrev AssignmentRule (n : ℕ) : Type := Profile n → Matrix (Fin n) (Fin n) ℝ

/-- An assignment rule is *feasible* if it always returns a doubly stochastic matrix. -/
@[expose] def IsFeasible {n : ℕ} (φ : AssignmentRule n) : Prop :=
  ∀ p : Profile n, φ p ∈ doublyStochastic ℝ (Fin n)

/-- First-order stochastic dominance: lottery `x` weakly `sd`-dominates lottery `y` with respect to
the strict ranking `π` when every upper contour set `{π r | r ≤ k}` receives at least as much
probability mass under `x` as under `y`. -/
abbrev SDDominates {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) : Prop :=
  SocialChoice.SDDominates (SocialChoice.Ranking.ofPerm π) x y

/-- Strict first-order stochastic dominance: `x` weakly `sd`-dominates `y` and strictly dominates it
at some object. -/
abbrev SDDominatesStrict {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) : Prop :=
  SocialChoice.SDDominatesStrict (SocialChoice.Ranking.ofPerm π) x y

/-- First-order stochastic dominance characterizes weakly higher expected utility across all
von Neumann–Morgenstern utility vectors consistent with the strict preference ranking `π`. -/
theorem sdDominates_iff_forall_antitone {n : ℕ} (π : Equiv.Perm (Fin n)) {x y : Fin n → ℝ}
    (hsum : ∑ o : Fin n, x o = ∑ o : Fin n, y o) :
    SDDominates π x y ↔
      ∀ u : Fin n → ℝ, Antitone (fun k : Fin n => u (π k)) →
        ∑ o : Fin n, y o * u o ≤ ∑ o : Fin n, x o * u o := by
  rw [SDDominates, SocialChoice.sdDominates_iff_forall_monotone _ hsum]
  refine forall_congr' fun u => imp_congr ?_ Iff.rfl
  exact ⟨fun h k₁ k₂ hk => hk.eq_or_lt.elim (fun he => he ▸ le_rfl) fun hlt =>
      h (π k₁) (π k₂) (by simpa using hlt),
    fun h a b hab => by simpa using h (le_of_lt ((SocialChoice.Ranking.ofPerm_prefers π).mp hab))⟩

/-- Equal treatment of equals (ETE): agents with identical strict preferences receive the exact
same lottery row. -/
@[expose] def IsEqualTreatmentOfEquals {n : ℕ} (p : Profile n)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, p i = p j → P i = P j

/-- Stochastic-dominance (`sd`-) envy-freeness: every agent's own lottery weakly `sd`-dominates
every other agent's lottery under that agent's strict preference order. -/
@[expose] def IsSDEnvyFree {n : ℕ} (p : Profile n) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, SDDominates (p i) (P i) (P j)

lemma IsSDEnvyFree.equalTreatmentOfEquals {n : ℕ} {p : Profile n} {P : Matrix (Fin n) (Fin n) ℝ}
    (hef : IsSDEnvyFree p P) : IsEqualTreatmentOfEquals p P :=
  fun i j hij => (hef i j).antisymm (hij.symm ▸ hef j i)

/-- Ordinal (`sd`-) efficiency of a random assignment `P`: `P` is doubly stochastic and no other
doubly stochastic matrix `Q` weakly `sd`-dominates `P` for every agent and strictly for at least
one agent. -/
@[expose] def IsSDEfficient {n : ℕ} (p : Profile n) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P ∈ doublyStochastic ℝ (Fin n) ∧
    ¬ ∃ Q ∈ doublyStochastic ℝ (Fin n),
      (∀ i : Fin n, SDDominates (p i) (Q i) (P i)) ∧
      ∃ i : Fin n, SDDominatesStrict (p i) (Q i) (P i)

/-- Deterministic Pareto efficiency of a bijection `μ : Equiv.Perm (Fin n)`: no bijection `ν` gives
every agent a weakly better rank and at least one agent a strictly better rank. -/
@[expose] def IsParetoEfficientPerm {n : ℕ} (p : Profile n) (μ : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ ν : Equiv.Perm (Fin n),
    (∀ i : Fin n, (p i).symm (ν i) ≤ (p i).symm (μ i)) ∧
    ∃ i : Fin n, (p i).symm (ν i) < (p i).symm (μ i)

/-- Ex-post efficiency: `P` is a convex combination of deterministic Pareto-efficient matchings. -/
@[expose] def IsExPostEfficient {n : ℕ} (p : Profile n) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ w : Equiv.Perm (Fin n) → ℝ,
    (∀ μ, 0 ≤ w μ) ∧
    ∑ μ : Equiv.Perm (Fin n), w μ = 1 ∧
    (∀ μ, 0 < w μ → IsParetoEfficientPerm p μ) ∧
    ∑ μ : Equiv.Perm (Fin n), w μ • μ.permMatrix ℝ = P

/-- Strong `sd`-strategy-proofness: for every profile `p`, agent `i`, and alternative report `π'`,
truth-telling weakly `sd`-dominates misreporting `π'` under `i`'s true preference `p i`. -/
@[expose] def IsSDStrategyProof {n : ℕ} (φ : AssignmentRule n) : Prop :=
  ∀ (p : Profile n) (i : Fin n) (π' : Equiv.Perm (Fin n)),
    SDDominates (p i) (φ p i) (φ (Function.update p i π') i)

/-- Weak `sd`-strategy-proofness: no unilateral misreport strictly `sd`-dominates truth-telling
under the agent's true preference. -/
@[expose] def IsWeaklySDStrategyProof {n : ℕ} (φ : AssignmentRule n) : Prop :=
  ∀ (p : Profile n) (i : Fin n) (π' : Equiv.Perm (Fin n)),
    ¬ SDDominatesStrict (p i) (φ (Function.update p i π') i) (φ p i)

lemma IsSDStrategyProof.weaklySDStrategyProof {n : ℕ} {φ : AssignmentRule n}
    (hsp : IsSDStrategyProof φ) : IsWeaklySDStrategyProof φ :=
  fun p i π' hstrict => hstrict.not_reverse (hsp p i π')

/-- Swapping two adjacent ranks `k` and `k + 1` in agent `i`'s preference leaves the probability of
every other object unchanged and preserves the sum of the two swapped objects' probabilities. -/
theorem IsSDStrategyProof.adjSwap_invariance {n : ℕ} {φ : AssignmentRule n}
    (hsp : IsSDStrategyProof φ) (p : Profile n) (i : Fin n) (k : Fin n) (hk : k.val + 1 < n)
    (π' : Equiv.Perm (Fin n))
    (hswap : π' = Equiv.swap (p i k) (p i ⟨k.val + 1, hk⟩) * p i) :
    (∀ r : Fin n, r ≠ k → r ≠ ⟨k.val + 1, hk⟩ →
      φ (Function.update p i π') i (p i r) = φ p i (p i r)) ∧
    φ (Function.update p i π') i (p i k) +
      φ (Function.update p i π') i (p i ⟨k.val + 1, hk⟩) =
    φ p i (p i k) + φ p i (p i ⟨k.val + 1, hk⟩) := by
  have hrel : SocialChoice.Ranking.ofPerm π' =
      (SocialChoice.Ranking.ofPerm (p i)).relabel (Equiv.swap (p i k) (p i ⟨k.val + 1, hk⟩)) := by
    rw [hswap, Equiv.Perm.mul_def, SocialChoice.Ranking.ofPerm_relabel]
  have hback : SocialChoice.SDDominates
      ((SocialChoice.Ranking.ofPerm (p i)).relabel (Equiv.swap (p i k) (p i ⟨k.val + 1, hk⟩)))
      (φ (Function.update p i π') i) (φ p i) := by
    simpa only [SDDominates, Function.update_self, Function.update_idem, Function.update_eq_self,
      hrel] using hsp (Function.update p i π') i (p i)
  have ⟨hloc, _, hsum⟩ := (hsp p i π').adjacentSwap_eq
    (SocialChoice.Ranking.ofPerm_adjacent (p i) k hk) hback
  exact ⟨fun r hr1 hr2 => (hloc (p i r) ((p i).injective.ne hr1) ((p i).injective.ne hr2)).symm,
    hsum.symm⟩

/-- The pairwise trade (envy/improvement) relation induced by a random assignment `P`: there is a
directed edge `a ≻_P b` if some agent `i` receives positive probability of `b` and strictly
prefers `a` over `b`. -/
@[expose] def tradeRel {n : ℕ} (p : Profile n) (P : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n) : Prop :=
  ∃ i : Fin n, 0 < P i b ∧ (p i).symm a < (p i).symm b

open Cslib.ForMathlib.Relation (exists_cycle_chain_of_transGen exists_nodup_of_cycle_chain)
open Cslib.ForMathlib.Relation.Acyclic (exists_rank)

/-- Every simple cycle extracted from a self-loop in `tradeRel p P`, reusing
`Cslib.ForMathlib.Relation.exists_cycle_chain_of_transGen` and
`Cslib.ForMathlib.Relation.exists_nodup_of_cycle_chain`. -/
lemma exists_simple_tradeCycle {n : ℕ} {p : Profile n} {P : Matrix (Fin n) (Fin n) ℝ}
    {a : Fin n} (h : Relation.TransGen (tradeRel p P) a a) :
    ∃ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Fin n),
      Function.Injective c ∧
      ∀ j : Fin m, tradeRel p P (c ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (c j) := by
  obtain ⟨l₀, hal, hch₀⟩ := exists_cycle_chain_of_transGen (Relation.transGen_swap.mpr h)
  obtain ⟨l, hlne, hlnd, -, hlch⟩ := exists_nodup_of_cycle_chain (List.ne_nil_of_mem hal) hch₀
  rcases l with _ | ⟨x, t⟩
  · exact absurd rfl hlne
  rw [Cycle.chain_coe_cons] at hlch
  set m := (x :: t).length
  have hm_pos : 0 < m := Nat.zero_lt_succ _
  have hget_chain : ∀ k (hk : k < m),
      tradeRel p P ((x :: t)[(k + 1) % m]'(Nat.mod_lt _ hm_pos)) ((x :: t)[k]) := by
    intro k hk
    have hlt_ext : k + 1 < (x :: t ++ [x]).length := by simp [m] at hk ⊢; omega
    have hrel := List.isChain_iff_getElem.mp hlch k hlt_ext
    change tradeRel p P (x :: t ++ [x])[k + 1] (x :: t ++ [x])[k] at hrel
    rw [List.getElem_append_left hk] at hrel
    by_cases hlast : k + 1 = m
    · rw [List.getElem_append_right (by omega)] at hrel
      simpa [m, hlast] using hrel
    · have hlt' : k + 1 < m := by omega
      rw [List.getElem_append_left hlt'] at hrel
      simpa only [Nat.mod_eq_of_lt hlt'] using hrel
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have h0 : (0 + 1) % m = 0 := Nat.mod_eq_zero_of_dvd ⟨1, by omega⟩
    obtain ⟨_, _, hlt'⟩ := hget_chain 0 hm_pos
    exact lt_irrefl _ (by simpa only [h0] using hlt')
  exact ⟨m, hm2, fun j => (x :: t)[j.val],
    fun _ _ h => Fin.ext ((List.Nodup.getElem_inj_iff hlnd).mp h),
    fun j => hget_chain j.val j.isLt⟩

/-- **Bogomolnaia–Moulin ordinal efficiency characterization** ([BogomolnaiaMoulin2001], locator
unverified): a doubly stochastic matrix `P` is `sd`-efficient if and only if its trade relation
`tradeRel p P` is acyclic (`Relation.Acyclic`). -/
theorem isSDEfficient_iff_isAcyclicTrade {n : ℕ} (p : Profile n) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsSDEfficient p P ↔ P ∈ doublyStochastic ℝ (Fin n) ∧ Relation.Acyclic (tradeRel p P) := by
  constructor
  · rintro ⟨hP, hno⟩
    refine ⟨hP, ⟨fun a ha => hno ?_⟩⟩
    obtain ⟨m, hm2, c, hc_inj, hstep⟩ := exists_simple_tradeCycle ha
    have hmpos : 0 < m := by lia
    let : NeZero m := ⟨hmpos.ne'⟩
    have hrotate (j : Fin m) : finRotate m j = ⟨(j.val + 1) % m, Nat.mod_lt _ hmpos⟩ :=
      Fin.ext (by rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hm2])
    simp only [← hrotate] at hstep
    choose agent hpos hpref using hstep
    let next : Fin m → Fin n := fun j => c (finRotate m j)
    have : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min (fun j => P (agent j) (c j))
    let ε : ℝ := P (agent j₀) (c j₀)
    have hε_pos : 0 < ε := hpos j₀
    have hε_le : ∀ j : Fin m, ε ≤ P (agent j) (c j) := hj₀
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i o =>
      P i o + ∑ j : Fin m,
        ((if agent j = i ∧ next j = o then ε else 0) -
         (if agent j = i ∧ c j = o then ε else 0))
    have hPds := mem_doublyStochastic_iff_sum.mp hP
    have hQds : Q ∈ doublyStochastic ℝ (Fin n) := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i o => ?_, fun i => ?_, fun o => ?_⟩
      · simp only [Q, Matrix.of_apply]
        have hpos_sum : 0 ≤ ∑ j : Fin m, (if agent j = i ∧ next j = o then ε else 0) :=
          Finset.sum_nonneg fun j _ => by split_ifs <;> linarith
        have hneg_le : ∑ j : Fin m, (if agent j = i ∧ c j = o then ε else 0) ≤ P i o := by
          by_cases hex : ∃ j : Fin m, agent j = i ∧ c j = o
          · obtain ⟨j, rfl, rfl⟩ := hex
            rw [Finset.sum_eq_single j
              (fun j' _ hj' => ite_eq_right fun h => hj' (hc_inj h.2))
              (fun hj => absurd (Finset.mem_univ j) hj)]
            simp [hε_le j]
          · rw [Finset.sum_eq_zero fun j _ => ite_eq_right_iff.mpr fun h => absurd ⟨j, h⟩ hex]
            exact hPds.1 i o
        rw [Finset.sum_sub_distrib]
        linarith
      · -- Row sums equal 1.
        simp only [Q, Matrix.of_apply, Finset.sum_add_distrib, hPds.2.1 i]
        rw [Finset.sum_comm]
        simp [Finset.sum_sub_distrib, ite_and, Finset.sum_ite_irrel]
      · -- Column sums equal 1 (cyclic shift permutes `c j` to `next j`).
        simp only [Q, Matrix.of_apply, Finset.sum_add_distrib, hPds.2.2 o]
        rw [Finset.sum_comm]
        simp only [Finset.sum_sub_distrib, ite_and, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
        rw [Equiv.sum_comp (finRotate m) (fun j => if c j = o then ε else 0), sub_self, add_zero]
    have hdiff (i a : Fin n) :
        SocialChoice.upperMass (SocialChoice.Ranking.ofPerm (p i)) (Q i) a -
          SocialChoice.upperMass (SocialChoice.Ranking.ofPerm (p i)) (P i) a =
          ∑ j : Fin m,
            ((if agent j = i ∧ (p i).symm (next j) ≤ (p i).symm a then ε else 0) -
             (if agent j = i ∧ (p i).symm (c j) ≤ (p i).symm a then ε else 0)) := by
      rw [SocialChoice.upperMass_ofPerm, SocialChoice.upperMass_ofPerm, ← Finset.sum_sub_distrib]
      simp only [Q, Matrix.of_apply, add_sub_cancel_left]
      rw [Finset.sum_comm]
      simp only [Finset.sum_sub_distrib, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_const_zero]
    have hterm_nonneg (i a : Fin n) (j : Fin m) :
        0 ≤ (if agent j = i ∧ (p i).symm (next j) ≤ (p i).symm a then ε else 0) -
            (if agent j = i ∧ (p i).symm (c j) ≤ (p i).symm a then ε else 0) := by
      by_cases hck : agent j = i ∧ (p i).symm (c j) ≤ (p i).symm a
      · obtain ⟨rfl, h⟩ := hck
        simp only [next, true_and, (hpref j).le.trans h, h, ↓reduceIte, sub_self, le_refl]
      · simp only [hck, ↓reduceIte, sub_zero]
        split_ifs <;> linarith
    have hweak : ∀ i : Fin n, SDDominates (p i) (Q i) (P i) := fun i a =>
      sub_nonneg.mp ((Finset.sum_nonneg fun j _ => hterm_nonneg i a j).trans_eq (hdiff i a).symm)
    refine ⟨Q, hQds, hweak, agent j₀, hweak (agent j₀), next j₀, ?_⟩
    have h := Finset.single_le_sum
      (fun j _ => hterm_nonneg (agent j₀) (next j₀) j) (Finset.mem_univ j₀)
    rw [← hdiff] at h
    simp only [next, true_and, le_refl, ↓reduceIte, (hpref j₀).not_ge, sub_zero] at h
    linarith
  · rintro ⟨hP, hacyc⟩
    refine ⟨hP, ?_⟩
    rintro ⟨Q, hQ, hweak, i₀, hstrict⟩
    let R : Finset (Fin n) := Finset.univ.filter fun a => ∃ i : Fin n, Q i a ≠ P i a
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp (SocialChoice.SDDominatesStrict.iff_ne.mp hstrict).2
    have hRne : R.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₀, ha₀⟩⟩
    obtain ⟨rank, -, hrank⟩ :=
      exists_rank hacyc Finset.univ fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    obtain ⟨a, haR, hmin⟩ := Finset.exists_min_image R rank hRne
    have hsrc : ∀ b ∈ R, ¬ tradeRel p P b a := fun b hb hba =>
      (hrank b a hba).not_ge (hmin b hb)
    have hPds := mem_doublyStochastic_iff_sum.mp hP
    have hQds := mem_doublyStochastic_iff_sum.mp hQ
    have hle : ∀ i : Fin n, P i a ≤ Q i a := by
      intro i
      rcases (hPds.1 i a).eq_or_lt with hzero | hpos
      · rw [← hzero]; exact hQds.1 i a
      · have hdom := hweak i a
        rw [SocialChoice.upperMass_ofPerm, SocialChoice.upperMass_ofPerm] at hdom
        have ha_mem : a ∈ Finset.univ.filter (fun o : Fin n => (p i).symm o ≤ (p i).symm a) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl⟩
        rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ ha_mem] at hdom
        have hpref_eq :
            ∑ o ∈ (Finset.univ.filter fun o => (p i).symm o ≤ (p i).symm a).erase a, Q i o =
              ∑ o ∈ (Finset.univ.filter fun o => (p i).symm o ≤ (p i).symm a).erase a, P i o :=
          Finset.sum_congr rfl fun b hb => by
            obtain ⟨hb_ne, hb_le⟩ := Finset.mem_erase.mp hb
            have hba : (p i).symm b < (p i).symm a :=
              lt_of_le_of_ne (Finset.mem_filter.mp hb_le).2 ((p i).symm.injective.ne hb_ne)
            by_contra hne
            exact hsrc b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hne⟩) ⟨i, hpos, hba⟩
        linarith
    have hcol : ∑ i : Fin n, (Q i a - P i a) = 0 := by
      rw [Finset.sum_sub_distrib, hQds.2.2 a, hPds.2.2 a, sub_self]
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp haR).2
    exact hi (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      sub_nonneg.mpr (hle i)).mp hcol i (Finset.mem_univ i)))

lemma IsSDEfficient.not_twoCycle {n : ℕ} {p : Profile n} {P : Matrix (Fin n) (Fin n) ℝ}
    (heff : IsSDEfficient p P) {i j a b : Fin n}
    (hib : 0 < P i b) (hij : (p i).symm a < (p i).symm b)
    (hja : 0 < P j a) (hji : (p j).symm b < (p j).symm a) : False :=
  ((isSDEfficient_iff_isAcyclicTrade p P).mp heff).2.irrefl a
    (Relation.TransGen.trans (Relation.TransGen.single ⟨i, hib, hij⟩)
      (Relation.TransGen.single ⟨j, hja, hji⟩))

/-- Every `sd`-efficient random assignment is ex-post efficient: in any Birkhoff–von Neumann
decomposition into permutation matrices, every positively weighted matching is Pareto efficient. -/
theorem IsSDEfficient.isExPostEfficient {n : ℕ} {p : Profile n} {P : Matrix (Fin n) (Fin n) ℝ}
    (heff : IsSDEfficient p P) : IsExPostEfficient p P := by
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic heff.1
  refine ⟨w, hw_nn, hw_sum, ?_, hw_eq⟩
  intro μ hwμ ⟨ν, hweak, i₀, hstrict⟩
  let Q : Matrix (Fin n) (Fin n) ℝ :=
    P + w μ • (ν.permMatrix ℝ - μ.permMatrix ℝ)
  have hPds := mem_doublyStochastic_iff_sum.mp heff.1
  have hperm (σ : Equiv.Perm (Fin n)) :=
    mem_doublyStochastic_iff_sum.mp (permMatrix_mem_doublyStochastic (R := ℝ) (σ := σ))
  have hQds : Q ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    simp only [Q, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hPds.2.1, hPds.2.2,
      (hperm ν).2.1, (hperm μ).2.1, (hperm ν).2.2, (hperm μ).2.2, sub_self, mul_zero, add_zero,
      implies_true, and_true]
    intro i j
    -- `P` dominates the `μ`-summand of its Birkhoff–von Neumann decomposition.
    have hμ : w μ * μ.permMatrix ℝ i j ≤ P i j := by
      rw [← hw_eq, Matrix.sum_apply]
      exact Finset.single_le_sum (f := fun σ => (w σ • σ.permMatrix ℝ) i j)
        (fun σ _ => mul_nonneg (hw_nn σ) ((hperm σ).1 i j)) (Finset.mem_univ μ)
    linarith [mul_nonneg hwμ.le ((hperm ν).1 i j)]
  have hQ_uc : ∀ i a : Fin n,
      SocialChoice.upperMass (SocialChoice.Ranking.ofPerm (p i)) (Q i) a =
        SocialChoice.upperMass (SocialChoice.Ranking.ofPerm (p i)) (P i) a +
        w μ * ((if (p i).symm (ν i) ≤ (p i).symm a then 1 else 0) -
               (if (p i).symm (μ i) ≤ (p i).symm a then 1 else 0)) := fun i a => by
    have hperm_uc (σ : Equiv.Perm (Fin n)) :
        ∑ o : Fin n with (p i).symm o ≤ (p i).symm a, σ.permMatrix ℝ i o =
          if (p i).symm (σ i) ≤ (p i).symm a then 1 else 0 := by
      simp
    simp only [SocialChoice.upperMass_ofPerm, Q, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hperm_uc]
  have hQ_dom : ∀ i : Fin n, SDDominates (p i) (Q i) (P i) := fun i a => by
    rw [hQ_uc]
    have hdiff : (0 : ℝ) ≤ (if (p i).symm (ν i) ≤ (p i).symm a then 1 else 0) -
        (if (p i).symm (μ i) ≤ (p i).symm a then 1 else 0) := by
      by_cases hμ : (p i).symm (μ i) ≤ (p i).symm a
      · simp [hμ, (hweak i).trans hμ]
      · split_ifs <;> norm_num
    nlinarith [hwμ.le]
  refine heff.2 ⟨Q, hQds, hQ_dom, i₀, hQ_dom i₀, ν i₀, ?_⟩
  rw [hQ_uc]
  simp only [le_refl, ↓reduceIte, hstrict.not_ge, sub_zero, mul_one]
  linarith

end Cslib.GameTheory.RandomAssignment
