/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Scheduling.LPT
public import CslibFrontier.GameTheory.LoadBalancing.Basic
public import CslibFrontier.GameTheory.Strategic.Potential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# Existence, convergence, and price of stability of pure Nash equilibria

This module establishes the fundamental existence and convergence properties of pure Nash
equilibria in selfish load-balancing games ([Vocking2007]):

1. **Finite improvement property, existence, and `PoS = 1`** ([Vocking2007]):
   Every uniformly related load-balancing game (allowing zero-weight jobs), as well as every
   unrelated load-balancing game with strictly positive processing times, satisfies the finite
   improvement property (`CostGame.HasFIP`). The proof uses the strict lexicographic decrease of
   the descending sorted load vector (expressed directly via level-set cardinalities, with
   `CostGame.socialCost` breaking ties on zero-weight moves). Because no improving move can
   increase the makespan (`makespan_le_of_improves`), better-response dynamics started from a
   makespan-optimal assignment terminate at an optimal pure Nash equilibrium, giving
   **price of stability `1`** (`exists_isPureNash_makespan_eq_optMakespan`).
2. **Fast convergence on identical machines** ([EvenDarKesselmanMansour2003]; [Vocking2007]):
   Under max-weight best-response dynamics on identical machines, each job moves
   at most once, so every max-weight best-response sequence has length at most `|ι|` and reaches
   a pure Nash equilibrium in at most `|ι|` steps.
3. **LPT yields a pure Nash equilibrium on uniformly related machines**
   ([FotakisKontogiannisKoutsoupiasMavronicolasSpirakis2002]; [Vocking2007]):
   Greedily inserting jobs in non-increasing weight order onto a machine minimizing post-insertion
   load always produces a pure Nash equilibrium. For identical machines this applies directly to
   `Cslib.Algorithms.Lean.Scheduling.lptSchedule`.

## Main definitions

* `Cslib.GameTheory.LoadBalancingGame.IsMaxWeightBestResponseStep`: one step of max-weight
  best-response dynamics.
* `Cslib.GameTheory.LoadBalancingGame.prefixLoad`,
  `Cslib.GameTheory.LoadBalancingGame.IsRelatedLPT`: greedy post-insertion load minimization in
  list order on uniformly related machines.

## Main results

* `Cslib.GameTheory.UnrelatedLoadBalancingGame.hasFIP_of_pos`,
  `Cslib.GameTheory.UnrelatedLoadBalancingGame.exists_isPureNash_makespan_eq_optMakespan_of_pos`:
  FIP and `PoS = 1` for unrelated machines with strictly positive processing times.
* `Cslib.GameTheory.LoadBalancingGame.hasFIP`,
  `Cslib.GameTheory.LoadBalancingGame.exists_isPureNash`,
  `Cslib.GameTheory.LoadBalancingGame.exists_isPureNash_makespan_eq_optMakespan`
  ([Vocking2007]): FIP, pure Nash existence, and `PoS = 1` on uniformly related
  machines.
* `Cslib.GameTheory.LoadBalancingGame.IsIdentical.maxWeightBestResponse_length_le`,
  `Cslib.GameTheory.LoadBalancingGame.IsIdentical.exists_maxWeightBestResponse_isPureNash`
  ([EvenDarKesselmanMansour2003]; [Vocking2007]): every max-weight best-response
  sequence on identical machines activates each job at most once (`≤ |ι|` steps).
* `Cslib.GameTheory.LoadBalancingGame.IsRelatedLPT.isPureNash`,
  `Cslib.GameTheory.LoadBalancingGame.exists_isPureNash_of_lptOrder`,
  `Cslib.GameTheory.LoadBalancingGame.IsIdentical.isRelatedLPT_iff_isListSchedule`,
  `Cslib.GameTheory.LoadBalancingGame.IsIdentical.isPureNash_lptSchedule`,
  `Cslib.GameTheory.LoadBalancingGame.IsIdentical.makespan_lptSchedule_le`
  ([FotakisKontogiannisKoutsoupiasMavronicolasSpirakis2002]; [Graham1969]; [Vocking2007]): LPT
  produces a pure Nash equilibrium on uniformly related machines, and on identical machines
  `Cslib.Algorithms.Lean.Scheduling.lptSchedule` is itself a pure Nash equilibrium achieving
  Graham's `4 / 3 - 1 / (3m)` makespan bound.

## References

* [EvenDarKesselmanMansour2003]
* [FotakisKontogiannisKoutsoupiasMavronicolasSpirakis2002]
* [Graham1969]
* [Vocking2007]
-/

public section

namespace Cslib.GameTheory

open Finset

section LexDesc

/-- Strict lexicographic descent on descendingly sorted load vectors over a finite machine set `M`:
there is a load level `c` above which `L'` and `L` have the same multiplicity of every load value,
and at `c` itself `L'` has strictly fewer machines than `L`. -/
private def LexDesc {M : Type*} [Fintype M] (L' L : M → ℝ) : Prop :=
  open scoped Classical in
  ∃ c : ℝ,
    (∀ x, c < x → #(univ.filter fun j => L' j = x) = #(univ.filter fun j => L j = x)) ∧
    #(univ.filter fun j => L' j = c) < #(univ.filter fun j => L j = c)

private theorem lexDesc_irrefl {M : Type*} [Fintype M] (L : M → ℝ) : ¬ LexDesc L L :=
  fun ⟨_, _, hlt⟩ => lt_irrefl _ hlt

private theorem lexDesc_trans {M : Type*} [Fintype M] {L₁ L₂ L₃ : M → ℝ}
    (h₁ : LexDesc L₁ L₂) (h₂ : LexDesc L₂ L₃) : LexDesc L₁ L₃ := by
  classical
  rcases h₁ with ⟨c₁, heq₁, hlt₁⟩
  rcases h₂ with ⟨c₂, heq₂, hlt₂⟩
  refine ⟨max c₁ c₂, fun x hx => (heq₁ x (lt_of_le_of_lt (le_max_left _ _) hx)).trans
    (heq₂ x (lt_of_le_of_lt (le_max_right _ _) hx)), ?_⟩
  rcases lt_trichotomy c₁ c₂ with h | rfl | h
  · simpa only [max_eq_right h.le, heq₁ c₂ h] using hlt₂
  · simpa only [max_self] using hlt₁.trans hlt₂
  · simpa only [max_eq_left h.le, ← heq₂ c₁ h] using hlt₁

/-- If `L'` agrees with `L` outside `{a, b}`, while `L' a < L a`, `L' b < L a`, and `L b < L a`,
then `LexDesc L' L`. -/
private theorem lexDesc_of_two_below {M : Type*} [Fintype M] {L' L : M → ℝ} {a b : M}
    (hla : L' a < L a) (hlb' : L' b < L a) (hlb : L b < L a)
    (hother : ∀ j, j ≠ a → j ≠ b → L' j = L j) : LexDesc L' L := by
  classical
  refine ⟨L a, fun x hx => congrArg card (Finset.ext fun j => by
    simp only [mem_filter, mem_univ, true_and]
    by_cases hja : j = a <;> by_cases hjb : j = b <;> grind), ?_⟩
  suffices univ.filter (fun j => L' j = L a) = (univ.filter fun j => L j = L a).erase a from
    this ▸ card_erase_lt_of_mem (by simp)
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_erase]
  by_cases hja : j = a <;> by_cases hjb : j = b <;> grind

end LexDesc

namespace UnrelatedLoadBalancingGame

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M]
  (U : UnrelatedLoadBalancingGame ι M)

/-- A strict improvement step never increases the makespan. -/
theorem makespan_le_of_improves [Nonempty M] {A' A : ι → M} (h : U.toCostGame.Improves A' A) :
    U.makespan A' ≤ U.makespan A := by
  rcases h with ⟨i, b, rfl, hlt⟩
  have hlt' : U.load (Function.update A i b) b < U.load A (A i) := by simpa [toCostGame] using hlt
  refine (U.makespan_le_iff _).mpr fun j => ?_
  by_cases hjb : j = b
  · exact hjb ▸ hlt'.le.trans (U.load_le_makespan A (A i))
  · rw [U.load_update A i b j, ite_eq_right (Ne.symm hjb), add_zero]
    have : (0 : ℝ) ≤ if A i = j then U.procTime i j else 0 := by
      split_ifs <;> linarith [U.procTime_nonneg i j]
    linarith [U.load_le_makespan A j]

/-- Makespan never increases along any sequence of improvement steps. -/
theorem makespan_le_of_reflTransGen [Nonempty M] {A B : ι → M}
    (h : Relation.ReflTransGen (flip U.toCostGame.Improves) A B) :
    U.makespan B ≤ U.makespan A :=
  Relation.reflTransGen_le_of_le (r := fun x y => U.makespan y ≤ U.makespan x)
    (fun _ _ hstep => U.makespan_le_of_improves hstep) A B h

/-- Any improving move with positive processing times on both endpoints strictly decreases the
descending sorted load vector. -/
private theorem lexDesc_of_improves {A : ι → M} {i : ι} {b : M}
    (hlt : U.toCostGame.cost i (Function.update A i b) < U.toCostGame.cost i A)
    (hpa : 0 < U.procTime i (A i)) (hpb : 0 < U.procTime i b) :
    LexDesc (U.load (Function.update A i b)) (U.load A) := by
  have hne : b ≠ A i := fun h => by simp [h, toCostGame] at hlt
  have hlt' : U.load (Function.update A i b) b < U.load A (A i) := by simpa [toCostGame] using hlt
  exact lexDesc_of_two_below
    (by rw [U.load_update_self_of_ne A i hne]; linarith) hlt'
    (by rw [U.load_update_of_ne A i hne] at hlt'; linarith)
    fun j h1 h2 => U.load_update_other A i h1 h2

/-- Every unrelated load-balancing game with strictly positive processing times has the finite
improvement property: every improving move strictly lowers the descending sorted load vector. -/
theorem hasFIP_of_pos {ι M : Type*} [Fintype ι] [DecidableEq ι] [Finite M] [DecidableEq M]
    (U : UnrelatedLoadBalancingGame ι M) (hpos : ∀ i j, 0 < U.procTime i j) :
    U.toCostGame.HasFIP := by
  have : Fintype M := Fintype.ofFinite M
  let R : (ι → M) → (ι → M) → Prop := fun A' A => LexDesc (U.load A') (U.load A)
  have : Std.Irrefl R := ⟨fun A => lexDesc_irrefl (U.load A)⟩
  have : IsTrans (ι → M) R := ⟨fun _ _ _ => lexDesc_trans⟩
  exact CostGame.hasFIP_iff_wellFounded.mpr <|
    Subrelation.wf (r := R) (fun ⟨i, b, h, hlt⟩ => h ▸ U.lexDesc_of_improves (h ▸ hlt) (hpos i _)
      (hpos i b)) (Finite.wellFounded_of_trans_of_irrefl R)

/-- **Pure Nash existence and `PoS = 1` for positive unrelated machines**: better-response dynamics
from an optimal schedule reach a pure Nash equilibrium with optimal makespan. -/
theorem exists_isPureNash_makespan_eq_optMakespan_of_pos [Nonempty M]
    (hpos : ∀ i j, 0 < U.procTime i j) :
    ∃ A : ι → M, U.toCostGame.IsPureNash A ∧ U.makespan A = U.optMakespan := by
  obtain ⟨A₀, hA₀⟩ := U.exists_makespan_eq_optMakespan
  obtain ⟨A, hpath, hNE⟩ := (U.hasFIP_of_pos hpos).exists_reflTransGen_isPureNash A₀
  exact ⟨A, hNE, le_antisymm ((U.makespan_le_of_reflTransGen hpath).trans hA₀.le)
    (U.optMakespan_le A)⟩

end UnrelatedLoadBalancingGame

namespace LoadBalancingGame

section FIPAndPoS

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq M]

/-- A strict improvement step never increases the makespan. -/
theorem makespan_le_of_improves [Fintype M] [Nonempty M] (G : LoadBalancingGame ι M)
    {A' A : ι → M} (h : G.toCostGame.Improves A' A) :
    G.makespan A' ≤ G.makespan A :=
  G.toUnrelated.makespan_le_of_improves h

/-- Makespan never increases along any sequence of improvement steps. -/
theorem makespan_le_of_reflTransGen [Fintype M] [Nonempty M] (G : LoadBalancingGame ι M)
    {A B : ι → M} (h : Relation.ReflTransGen (flip G.toCostGame.Improves) A B) :
    G.makespan B ≤ G.makespan A :=
  G.toUnrelated.makespan_le_of_reflTransGen h

/-- **Finite improvement property** ([Vocking2007], §20.1.1, Proposition 20.3, pp. 519–520): every
uniformly related load-balancing game has the finite improvement property (even when zero-weight
jobs are present). Positive-weight improving moves strictly decrease the descending sorted load
vector; zero-weight improving moves leave all machine loads unchanged and strictly decrease
`CostGame.socialCost`. -/
theorem hasFIP [Finite M] (G : LoadBalancingGame ι M) : G.toCostGame.HasFIP := by
  have : Fintype M := Fintype.ofFinite M
  let R : (ι → M) → (ι → M) → Prop := fun A' A => LexDesc (G.load A') (G.load A) ∨
    (G.load A' = G.load A ∧ G.toCostGame.socialCost A' < G.toCostGame.socialCost A)
  have : Std.Irrefl R := ⟨fun _ h => h.elim (lexDesc_irrefl _) fun ⟨_, hlt⟩ => lt_irrefl _ hlt⟩
  have : IsTrans (ι → M) R := ⟨by
    rintro _ _ _ (h₁ | ⟨heq₁, hlt₁⟩) (h₂ | ⟨heq₂, hlt₂⟩)
    exacts [.inl (lexDesc_trans h₁ h₂), .inl (heq₂ ▸ h₁),
      .inl (heq₁.symm ▸ h₂), .inr ⟨heq₁.trans heq₂, hlt₁.trans hlt₂⟩]⟩
  refine CostGame.hasFIP_iff_wellFounded.mpr <|
    Subrelation.wf (r := R) ?_ (Finite.wellFounded_of_trans_of_irrefl R)
  rintro A' A ⟨i, b, rfl, hlt⟩
  rcases (G.weight_nonneg i).eq_or_lt with hw0 | hwpos
  · have hload : G.load (Function.update A i b) = G.load A := funext fun j => by
      rw [load, load, UnrelatedLoadBalancingGame.load_update,
        show G.toUnrelated.procTime i j = 0 from (congrArg (· / _) hw0.symm).trans (zero_div _),
        ite_self, ite_self, sub_zero, add_zero]
    exact .inr ⟨hload, sum_lt_sum (fun k _ => (eq_or_ne k i).elim (· ▸ hlt.le) fun hki => by
      change G.load (Function.update A i b) (Function.update A i b k) ≤ G.load A (A k)
      rw [hload, Function.update_of_ne hki]) ⟨i, mem_univ i, hlt⟩⟩
  · exact .inl (G.toUnrelated.lexDesc_of_improves hlt
      (div_pos hwpos (G.speed_pos _)) (div_pos hwpos (G.speed_pos _)))

/-- **Existence of pure Nash equilibria** ([Vocking2007], §20.1.1, Proposition 20.3, pp. 519–520):
every uniformly related load-balancing game with at least one machine admits a pure Nash
equilibrium. -/
theorem exists_isPureNash [Finite M] [Nonempty M] (G : LoadBalancingGame ι M) :
    ∃ A : ι → M, G.toCostGame.IsPureNash A :=
  G.hasFIP.exists_isPureNash

/-- **Price of stability equals `1`** ([Vocking2007], §20.1.1, p. 520): every uniformly related
load-balancing game admits a pure Nash equilibrium whose makespan equals `optMakespan`. -/
theorem exists_isPureNash_makespan_eq_optMakespan [Fintype M] [Nonempty M]
    (G : LoadBalancingGame ι M) :
    ∃ A : ι → M, G.toCostGame.IsPureNash A ∧ G.makespan A = G.optMakespan := by
  obtain ⟨A₀, hA₀⟩ := G.exists_makespan_eq_optMakespan
  obtain ⟨A, hpath, hNE⟩ := G.hasFIP.exists_reflTransGen_isPureNash A₀
  exact ⟨A, hNE, le_antisymm ((G.makespan_le_of_reflTransGen hpath).trans hA₀.le)
    (G.optMakespan_le A)⟩

end FIPAndPoS

section MaxWeightBestResponse

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq M]

/-- Job `i` is **satisfied** at assignment `A` if no unilateral move strictly lowers its cost. -/
@[expose] def IsSatisfied (G : LoadBalancingGame ι M) (A : ι → M) (i : ι) : Prop :=
  ∀ k : M, G.load A (A i) ≤ G.load A k + G.weight i / G.speed k

theorem isPureNash_iff_forall_isSatisfied (G : LoadBalancingGame ι M) (A : ι → M) :
    G.toCostGame.IsPureNash A ↔ ∀ i, G.IsSatisfied A i :=
  ⟨fun h i k => G.isPureNash_load_le h i k, fun h => (G.isPureNash_iff A).mpr fun i k _ => h i k⟩

/-- One step of **max-weight best-response dynamics** ([EvenDarKesselmanMansour2003];
[Vocking2007]): `A'` arises from `A` by moving an unsatisfied job `i` of maximum
weight among all unsatisfied jobs to a machine `b` minimizing its post-move load. -/
@[expose] def IsMaxWeightBestResponseStep (G : LoadBalancingGame ι M) (A' A : ι → M) (i : ι) :
    Prop :=
  ∃ b : M,
    A' = Function.update A i b ∧
    ¬ G.IsSatisfied A i ∧
    (∀ j, ¬ G.IsSatisfied A j → G.weight j ≤ G.weight i) ∧
    ∀ k : M, G.load A b + G.weight i / G.speed b ≤ G.load A k + G.weight i / G.speed k

/-- Key stability invariant for max-weight best-response on identical machines: after an unsatisfied
job `i` moves to a minimum-load machine `b`, `i` is satisfied and every already-satisfied job `j`
with `weight i ≤ weight j` remains satisfied. -/
private theorem isSatisfied_after_bestResponse {G : LoadBalancingGame ι M} (hId : G.IsIdentical)
    {A' A : ι → M} {i : ι} (hstep : G.IsMaxWeightBestResponseStep A' A i) :
    G.IsSatisfied A' i ∧
      ∀ j, G.IsSatisfied A j → G.weight i ≤ G.weight j → G.IsSatisfied A' j := by
  rcases hstep with ⟨b, rfl, hunsat, -, hmin⟩
  have hmin_load (k : M) : G.load A b ≤ G.load A k := by
    simpa only [hId _, div_one, add_le_add_iff_right] using hmin k
  have hlt_a : G.load A b + G.weight i < G.load A (A i) := by
    obtain ⟨k, hk⟩ := not_forall.mp hunsat
    rw [not_le, hId k, div_one] at hk
    linarith [hmin_load k]
  have hne : b ≠ A i := fun h => by linarith [h ▸ hlt_a, G.weight_nonneg i]
  have hupd (k : M) : G.load (Function.update A i b) k =
      G.load A k - (if A i = k then G.weight i else 0) + (if b = k then G.weight i else 0) := by
    rw [load, load, UnrelatedLoadBalancingGame.load_update,
      show G.toUnrelated.procTime i k = G.weight i from
        (congrArg (G.weight i / ·) (hId k)).trans (div_one _)]
  have hload_ge (k : M) : G.load A b ≤ G.load (Function.update A i b) k := by
    rw [hupd k]
    rcases eq_or_ne (A i) k with rfl | hka
    · rw [ite_eq_left rfl, ite_eq_right hne]
      linarith
    · rw [ite_eq_right hka]
      split_ifs <;> linarith [hmin_load k, G.weight_nonneg i]
  refine ⟨fun k => by
      rw [Function.update_self, hupd b, ite_eq_right hne.symm, ite_eq_left rfl, sub_zero, hId k,
        div_one]
      linarith [hload_ge k],
    fun j hj hwij k => ?_⟩
  rw [Function.update_of_ne (show j ≠ i from fun h => hunsat (h ▸ hj)), hupd (A j), hId k, div_one]
  rcases eq_or_ne b (A j) with hb | hb
  · rw [← hb, ite_eq_right hne.symm, ite_eq_left rfl]
    linarith [hload_ge k]
  · rw [ite_eq_right hb]
    split_ifs <;> linarith [hload_ge k, G.weight_nonneg i,
      show G.load A (A j) ≤ G.load A b + G.weight j by simpa only [hId b, div_one] using hj b]

/-- **Max-weight best-response convergence (job-uniqueness and step bound)**
([EvenDarKesselmanMansour2003]; [Vocking2007], §20.2.2, Theorem 20.6, p. 524): along any sequence
of `T` max-weight best-response steps on identical machines, each job is activated at most once
(`Function.Injective move`), and hence `T ≤ Fintype.card ι`. -/
theorem IsIdentical.maxWeightBestResponse_injective {G : LoadBalancingGame ι M}
    (hId : G.IsIdentical) {T : ℕ} (γ : Fin (T + 1) → (ι → M)) (move : Fin T → ι)
    (hγ : ∀ t : Fin T, G.IsMaxWeightBestResponseStep (γ t.succ) (γ t.castSucc) (move t)) :
    Function.Injective move := by
  have hinv : ∀ t : Fin (T + 1), ∀ s : Fin T, s.val < t.val →
      G.IsSatisfied (γ t) (move s) ∧
      ∀ j : ι, G.weight (move s) < G.weight j → G.IsSatisfied (γ t) j :=
    Fin.induction (fun _ hs => absurd hs (Nat.not_lt_zero _)) fun t ih s hs => by
      obtain ⟨hsat_cur, hpres⟩ := isSatisfied_after_bestResponse hId (hγ t)
      rcases hγ t with ⟨_, _, hunsat_t, hmax_t, _⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
      · have hle : G.weight (move t) ≤ G.weight (move s) :=
          le_of_not_gt fun h => hunsat_t ((ih s hlt).2 (move t) h)
        exact ⟨hpres _ (ih s hlt).1 hle, fun j hj => hpres j ((ih s hlt).2 j hj) (hle.trans hj.le)⟩
      · cases Fin.ext heq
        exact ⟨hsat_cur, fun j hj => hpres j (of_not_not fun hu => (hmax_t j hu).not_gt hj) hj.le⟩
  have hlt_contra {a b : Fin T} (hlt : a.val < b.val) (heq : move a = move b) : False :=
    let ⟨_, _, hunsat, _, _⟩ := hγ b; hunsat (heq ▸ (hinv b.castSucc a hlt).1)
  intro s₁ s₂ heq
  rcases lt_trichotomy s₁.val s₂.val with hlt | heq' | hlt
  exacts [(hlt_contra hlt heq).elim, Fin.ext heq', (hlt_contra hlt heq.symm).elim]

/-- Every sequence of max-weight best-response steps on identical machines has length at most the
number of jobs `|ι|` ([EvenDarKesselmanMansour2003]; [Vocking2007]). -/
theorem IsIdentical.maxWeightBestResponse_length_le {G : LoadBalancingGame ι M}
    (hId : G.IsIdentical) {T : ℕ} (γ : Fin (T + 1) → (ι → M)) (move : Fin T → ι)
    (hγ : ∀ t : Fin T, G.IsMaxWeightBestResponseStep (γ t.succ) (γ t.castSucc) (move t)) :
    T ≤ Fintype.card ι := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective move (hId.maxWeightBestResponse_injective γ move hγ)

private theorem exists_snoc_of_not_isPureNash [Finite M] [Nonempty M]
    {G : LoadBalancingGame ι M} {k : ℕ} (γ : Fin (k + 1) → (ι → M)) (move : Fin k → ι)
    (hγ : ∀ t : Fin k, G.IsMaxWeightBestResponseStep (γ t.succ) (γ t.castSucc) (move t))
    (hNE : ¬ G.toCostGame.IsPureNash (γ (Fin.last k))) :
    ∃ (γ₁ : Fin (k + 2) → (ι → M)) (move₁ : Fin (k + 1) → ι),
      γ₁ 0 = γ 0 ∧
      ∀ t : Fin (k + 1), G.IsMaxWeightBestResponseStep (γ₁ t.succ) (γ₁ t.castSucc) (move₁ t) := by
  classical
  have : Fintype M := Fintype.ofFinite M
  obtain ⟨i₀, hi₀U, hi₀max⟩ := exists_max_image
    (univ.filter fun j => ¬ G.IsSatisfied (γ (Fin.last k)) j) G.weight
    (let ⟨i, hi⟩ := not_forall.mp ((G.isPureNash_iff_forall_isSatisfied _).not.mp hNE)
     ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩)
  obtain ⟨b, hbmin⟩ := Finite.exists_min
    (fun m : M => G.load (γ (Fin.last k)) m + G.weight i₀ / G.speed m)
  refine ⟨Fin.snoc (α := fun _ => ι → M) γ (Function.update (γ (Fin.last k)) i₀ b),
    Fin.snoc (α := fun _ => ι) move i₀, Fin.snoc_castSucc (α := fun _ => ι → M) _ γ 0,
    Fin.lastCases ?_ fun t => by simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hγ t⟩
  simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨b, rfl, (mem_filter.mp hi₀U).2,
    fun j hj => hi₀max j (mem_filter.mpr ⟨mem_univ j, hj⟩), hbmin⟩

/-- Starting from any assignment `A₀` on identical machines, max-weight best-response dynamics
reach a pure Nash equilibrium in at most `|ι|` steps ([EvenDarKesselmanMansour2003];
[Vocking2007]). -/
theorem IsIdentical.exists_maxWeightBestResponse_isPureNash [Finite M] [Nonempty M]
    {G : LoadBalancingGame ι M} (hId : G.IsIdentical) (A₀ : ι → M) :
    ∃ (T : ℕ) (γ : Fin (T + 1) → (ι → M)) (move : Fin T → ι),
      T ≤ Fintype.card ι ∧
      γ 0 = A₀ ∧
      (∀ t : Fin T, G.IsMaxWeightBestResponseStep (γ t.succ) (γ t.castSucc) (move t)) ∧
      G.toCostGame.IsPureNash (γ (Fin.last T)) := by
  suffices h : ∀ d k, d = Fintype.card ι + 1 - k → k ≤ Fintype.card ι →
      ∀ (γ : Fin (k + 1) → (ι → M)) (move : Fin k → ι), γ 0 = A₀ →
        (∀ t : Fin k, G.IsMaxWeightBestResponseStep (γ t.succ) (γ t.castSucc) (move t)) →
        ∃ (T : ℕ) (γ : Fin (T + 1) → (ι → M)) (move : Fin T → ι), T ≤ Fintype.card ι ∧ γ 0 = A₀ ∧
          (∀ t : Fin T, G.IsMaxWeightBestResponseStep (γ t.succ) (γ t.castSucc) (move t)) ∧
          G.toCostGame.IsPureNash (γ (Fin.last T)) from
    h _ 0 rfl (Nat.zero_le _) (fun _ => A₀) Fin.elim0 rfl fun t => t.elim0
  intro d
  induction d with
  | zero => exact fun k hd hk => absurd hk (by omega)
  | succ d ih =>
    intro k hd hk γ move h0 hγ
    by_cases hNE : G.toCostGame.IsPureNash (γ (Fin.last k))
    · exact ⟨k, γ, move, hk, h0, hγ, hNE⟩
    · obtain ⟨γ₁, move₁, h0₁, hγ₁⟩ := exists_snoc_of_not_isPureNash γ move hγ hNE
      exact ih (k + 1) (by omega) (hId.maxWeightBestResponse_length_le γ₁ move₁ hγ₁)
        γ₁ move₁ (h0₁.trans h0) hγ₁

end MaxWeightBestResponse

section RelatedLPT

variable {n : ℕ} {M : Type*} [DecidableEq M]

/-- The load of machine `j` contributed by jobs with index `< k`. -/
@[expose] noncomputable def prefixLoad (G : LoadBalancingGame (Fin n) M) (A : Fin n → M) (k : ℕ)
    (j : M) : ℝ :=
  ∑ r : Fin n with r.val < k ∧ A r = j, G.weight r / G.speed j

/-- **Greedy post-insertion LPT property on uniformly related machines**
([FotakisKontogiannisKoutsoupiasMavronicolasSpirakis2002]; [Vocking2007]): each job
`i`, processed in index order, is assigned to a machine minimizing its post-insertion load
`prefixLoad G A i k + weight i / speed k`. -/
@[expose] def IsRelatedLPT (G : LoadBalancingGame (Fin n) M) (A : Fin n → M) : Prop :=
  ∀ (i : Fin n) (k : M),
    G.prefixLoad A i (A i) + G.weight i / G.speed (A i) ≤
      G.prefixLoad A i k + G.weight i / G.speed k

private theorem prefixLoad_le_load (G : LoadBalancingGame (Fin n) M) (A : Fin n → M) (k : ℕ)
    (j : M) : G.prefixLoad A k j ≤ G.load A j :=
  sum_le_sum_of_subset_of_nonneg (fun r hr => mem_filter.mpr ⟨mem_univ r, (mem_filter.mp hr).2.2⟩)
    fun r _ _ => div_nonneg (G.weight_nonneg r) (G.speed_pos j).le

/-- **LPT produces a pure Nash equilibrium on uniformly related machines**
([FotakisKontogiannisKoutsoupiasMavronicolasSpirakis2002]; [Vocking2007], §20.3.2, Theorem 20.10,
pp. 528–529): if jobs are ordered by non-increasing weight (`Antitone G.weight`) and `A` places
each job greedily on a machine minimizing its post-insertion load, then `A` is a pure Nash
equilibrium. -/
theorem IsRelatedLPT.isPureNash {G : LoadBalancingGame (Fin n) M} {A : Fin n → M}
    (hanti : Antitone G.weight) (hlpt : G.IsRelatedLPT A) :
    G.toCostGame.IsPureNash A := by
  refine (G.isPureNash_iff A).mpr fun i k _ => ?_
  set S : Finset (Fin n) := univ.filter fun r => A r = A i
  have hSne : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
  let r : Fin n := S.max' hSne
  have hAr : A r = A i := (mem_filter.mp (max'_mem S hSne)).2
  have hload_r : G.load A (A i) = G.prefixLoad A r (A r) + G.weight r / G.speed (A r) := by
    rw [hAr, load, toUnrelated, UnrelatedLoadBalancingGame.load, prefixLoad, add_comm,
      ← sum_insert (f := fun u : Fin n => G.weight u / G.speed (A i)) (by simp)]
    exact sum_congr (Finset.ext fun u => by
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      exact ⟨fun hu => (eq_or_lt_of_le (le_max' S u (mem_filter.mpr ⟨mem_univ u, hu⟩))).imp_right
        (⟨·, hu⟩), fun h => h.elim (· ▸ hAr) And.right⟩) fun _ _ => rfl
  linarith [hload_r, hlpt r k, G.prefixLoad_le_load A r k,
    div_le_div_of_nonneg_right (hanti (le_max' S i (mem_filter.mpr ⟨mem_univ i, rfl⟩)))
      (G.speed_pos k).le]

/-- **Existence of an LPT pure Nash equilibrium** for any job ordering on uniformly related
machines ([FotakisKontogiannisKoutsoupiasMavronicolasSpirakis2002]; [Vocking2007]):
every game admits an `IsRelatedLPT` assignment in any given job order. -/
theorem exists_isRelatedLPT [Finite M] [Nonempty M] (G : LoadBalancingGame (Fin n) M) :
    ∃ A : Fin n → M, G.IsRelatedLPT A := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ n ih =>
    let G' : LoadBalancingGame (Fin n) M :=
      ⟨Fin.init G.weight, G.speed, fun i => G.weight_nonneg i.castSucc, G.speed_pos⟩
    obtain ⟨A', hA'⟩ := ih G'
    obtain ⟨b, hbmin⟩ := Finite.exists_min
      (fun k : M => G'.load A' k + G.weight (Fin.last n) / G.speed k)
    let A : Fin (n + 1) → M := Fin.snoc (α := fun _ => M) A' b
    have hpre (k : ℕ) (hk : k ≤ n) (j : M) : G.prefixLoad A k j = G'.prefixLoad A' k j := by
      simp [prefixLoad, sum_filter, Fin.sum_univ_castSucc, A, G', Fin.init, Nat.not_lt.mpr hk]
    refine ⟨A, Fin.lastCases (fun k => by
        have hlast (j : M) : G.prefixLoad A n j = G'.load A' j := by
          rw [hpre n le_rfl j, prefixLoad, load, UnrelatedLoadBalancingGame.load]
          simp only [Fin.is_lt, true_and]
          rfl
        simpa only [Fin.val_last, A, Fin.snoc_last, hlast] using hbmin k)
      fun i k => by
        simpa only [Fin.val_castSucc, A, Fin.snoc_castSucc, hpre i.val i.isLt.le, G', Fin.init]
          using hA' i k⟩

/-- Reindex the jobs of `G` along a permutation `e` of `Fin n`. -/
private def permuteJobs (G : LoadBalancingGame (Fin n) M) (e : Equiv.Perm (Fin n)) :
    LoadBalancingGame (Fin n) M where
  weight := G.weight ∘ e
  speed := G.speed
  weight_nonneg i := G.weight_nonneg (e i)
  speed_pos := G.speed_pos

private theorem isPureNash_comp_symm (G : LoadBalancingGame (Fin n) M)
    (e : Equiv.Perm (Fin n)) {As : Fin n → M}
    (hNE : (G.permuteJobs e).toCostGame.IsPureNash As) :
    G.toCostGame.IsPureNash (As ∘ e.symm) := by
  have hload_eq (j : M) : G.load (As ∘ e.symm) j = (G.permuteJobs e).load As j := by
    rw [G.load_eq_sum_div, (G.permuteJobs e).load_eq_sum_div]
    exact congrArg (· / G.speed j)
      (sum_equiv e.symm (fun _ => by simp) fun _ _ => by simp [permuteJobs])
  exact (G.isPureNash_iff _).mpr fun i k _ => by
    simpa only [hload_eq, permuteJobs, Function.comp_apply, Equiv.apply_symm_apply] using
      (G.permuteJobs e).isPureNash_load_le hNE (e.symm i) k

/-- **LPT algorithm produces a pure Nash equilibrium for any weight vector on uniformly related
machines** ([FotakisKontogiannisKoutsoupiasMavronicolasSpirakis2002]; [Vocking2007]): sorting jobs
via `Cslib.Algorithms.Lean.Scheduling.lptOrder` and applying greedy
post-insertion load minimization yields a pure Nash equilibrium. -/
theorem exists_isPureNash_of_lptOrder [Finite M] [Nonempty M] (G : LoadBalancingGame (Fin n) M) :
    ∃ A : Fin n → M,
      let e := Cslib.Algorithms.Lean.Scheduling.lptOrder G.weight
      let Gs : LoadBalancingGame (Fin n) M :=
        { weight := G.weight ∘ e
          speed := G.speed
          weight_nonneg := fun i => G.weight_nonneg (e i)
          speed_pos := G.speed_pos }
      Gs.IsRelatedLPT (A ∘ e) ∧ G.toCostGame.IsPureNash A :=
  (G.permuteJobs (Cslib.Algorithms.Lean.Scheduling.lptOrder G.weight)).exists_isRelatedLPT.elim
    fun As hAs => ⟨As ∘ _, by simpa only [permuteJobs, Function.comp_def, Equiv.symm_apply_apply]
      using hAs, G.isPureNash_comp_symm _
      (hAs.isPureNash (Cslib.Algorithms.Lean.Scheduling.antitone_comp_lptOrder G.weight))⟩

/-- On identical machines (`Fin n` jobs, `Fin m` machines), `LoadBalancingGame.prefixLoad` agrees
with `Cslib.Algorithms.Lean.Scheduling.prefixLoad`. -/
theorem IsIdentical.prefixLoad_eq_scheduling {m : ℕ} {G : LoadBalancingGame (Fin n) (Fin m)}
    (hId : G.IsIdentical) (A : Fin n → Fin m) (k : ℕ) (j : Fin m) :
    G.prefixLoad A k j = Cslib.Algorithms.Lean.Scheduling.prefixLoad G.weight A k j := by
  rw [prefixLoad, Cslib.Algorithms.Lean.Scheduling.prefixLoad_def]
  exact sum_congr rfl fun _ _ => by rw [hId j, div_one]

/-- On identical machines (`Fin n` jobs, `Fin m` machines), greedy post-insertion LPT
(`IsRelatedLPT`) coincides with Graham's list-scheduling condition
(`Cslib.Algorithms.Lean.Scheduling.IsListSchedule`). -/
theorem IsIdentical.isRelatedLPT_iff_isListSchedule {m : ℕ}
    {G : LoadBalancingGame (Fin n) (Fin m)} (hId : G.IsIdentical) (A : Fin n → Fin m) :
    G.IsRelatedLPT A ↔ Cslib.Algorithms.Lean.Scheduling.IsListSchedule G.weight A := by
  simp only [IsRelatedLPT, Cslib.Algorithms.Lean.Scheduling.isListSchedule_iff,
    hId.prefixLoad_eq_scheduling, hId _, div_one, add_le_add_iff_right]

/-- **Graham's computable `lptSchedule` is a pure Nash equilibrium on identical machines**
([FotakisKontogiannisKoutsoupiasMavronicolasSpirakis2002]; [Vocking2007]). -/
theorem IsIdentical.isPureNash_lptSchedule {m : ℕ} [NeZero m]
    {G : LoadBalancingGame (Fin n) (Fin m)} (hId : G.IsIdentical) :
    G.toCostGame.IsPureNash (Cslib.Algorithms.Lean.Scheduling.lptSchedule G.weight) := by
  rw [Cslib.Algorithms.Lean.Scheduling.lptSchedule_def]
  exact G.isPureNash_comp_symm (Cslib.Algorithms.Lean.Scheduling.lptOrder G.weight)
    (((IsIdentical.isRelatedLPT_iff_isListSchedule (G := G.permuteJobs _) hId _).mpr
      (Cslib.Algorithms.Lean.Scheduling.isListSchedule_listSchedule _)).isPureNash
      (Cslib.Algorithms.Lean.Scheduling.antitone_comp_lptOrder G.weight))

/-- **Graham's `4 / 3 - 1 / (3m)` makespan bound for `lptSchedule` on identical machines**
([Graham1969]; [Vocking2007]). -/
theorem IsIdentical.makespan_lptSchedule_le {m : ℕ} [NeZero m]
    {G : LoadBalancingGame (Fin n) (Fin m)} (hId : G.IsIdentical) :
    G.makespan (Cslib.Algorithms.Lean.Scheduling.lptSchedule G.weight) ≤
      (4 / 3 - 1 / (3 * (m : ℝ))) * G.optMakespan := by
  rw [hId.makespan_eq_scheduling, hId.optMakespan_eq_scheduling]
  exact Cslib.Algorithms.Lean.Scheduling.makespan_lptSchedule_le G.weight G.weight_nonneg

end RelatedLPT

end LoadBalancingGame

end Cslib.GameTheory
