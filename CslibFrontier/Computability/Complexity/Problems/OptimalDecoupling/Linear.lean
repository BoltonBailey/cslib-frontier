/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.Complexity.Problems.OptimalDecoupling
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Algorithms.TemporalNetworks.LinearDecoupling
import CslibFrontier.Computability.Complexity.Problems.RationalLinearProgramming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-! # Optimal temporal decouplings for linear scores

It is NP-hard to decide whether some decoupling of a simple temporal network reaches a given score,
already for quadratic scores (`Problems.OptimalDecoupling`). This module treats scores of degree at
most one. For these the problem reduces to linear programming in polynomial time
([Planken, de Weerdt and Witteveen][PlankenEtAl2010], Section 7).

## Main definitions

* `Cslib.Complexity.OptimalDecoupling.LinearDecoupling`: the instances with a linear score for which
  some decoupling reaches the bound.

## Main results

* `Cslib.Complexity.OptimalDecoupling.linearDecoupling_polyTimeReducible_lpFeasibility`: the
  polynomial-time reduction to the feasibility of linear programs.
* `Cslib.Complexity.OptimalDecoupling.linearDecoupling_mem_NP_inter_coNP`: the problem is in NP and
  in coNP. So it is not NP-hard, unless NP and coNP are equal.
* `Cslib.Complexity.OptimalDecoupling.linearDecoupling_mem_P_of_lpFeasibility_mem_P`: it is in P if
  the feasibility of linear programs is.

## Differences from the source

* **Polynomial time.** Theorem 5 of the source says that the problem can be solved in polynomial
  time, since linear programs can. That fact is not in the library yet, so it is a hypothesis here.
* **Linear program.** The variables are all distances in the decoupling, as in the source. There is
  one more kind of inequality, which can matter if the score uses distances between time-points of
  different agents. One kind of the source follows from the others and is left out: see
  `Algorithms.TemporalNetworks.LinearDecoupling`. Infinite distances are allowed where the score
  does not use them.
* **Decision problem.** The question is whether a bound can be reached, as in Definition 1 of the
  source. Its linear program maximizes the score. How to find the best decoupling is not covered.
* **Agents.** The reduction is for two agents, as in Definition 1, while Section 7 of the source is
  for any number. The linear description of decouplings in
  `Algorithms.TemporalNetworks.LinearDecoupling` is for any number too.
* **NP and coNP.** The source does not discuss these classes for linear scores.
* **Numbers.** The bounds of the network, the coefficients and the bound to reach are integers. The
  bounds of the decoupling lie in any linearly ordered field, and the answer does not depend on it.

## References

* [L. R. Planken, M. M. de Weerdt and C. Witteveen, *Optimal Temporal Decoupling in Multiagent
  Systems*][PlankenEtAl2010], Section 7, Theorem 5
-/

public section

namespace Cslib.Complexity.OptimalDecoupling

open Finset Turing.MultiTapeTM Algorithms.ShortestPaths Algorithms.TemporalNetworks

/-- The instances with a score of degree at most one and a decoupling that reaches the bound. -/
@[expose] def LinearDecoupling (K : Type*) [CommRing K] [LinearOrder K] : Set Instance :=
  {I | (∀ m ∈ I.score, m.factors.length ≤ 1) ∧ HasDecouplingWithScore K I}

/-! ### Linear programs with pairs as variables -/

/-- A linear inequality whose variables are pairs: the sum of the terms is at most the bound. -/
private abbrev Inequality := List (ℤ × (ℕ × ℕ)) × ℤ

/-- The inequality as a row, where the pairs in `P` are the variables. -/
private def row (P : List (ℕ × ℕ)) (t : Inequality) : LinearInequality :=
  ⟨P.map fun e => (t.1.map fun a => if a.2 = e then a.1 else 0).sum, t.2⟩

section Rows

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {P : List (ℕ × ℕ)}

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_row (hP : P.Nodup) (x : ℕ → K) (b : ℤ) (t : List (ℤ × (ℕ × ℕ)))
    (h : ∀ a ∈ t, a.2 ∈ P) : ∑ j ∈ range (row P (t, b)).coeffs.length,
      ((row P (t, b)).coeffs.getD j 0 : K) * x j = (t.map fun a => a.1 * x (P.idxOf a.2)).sum := by
  induction t with
  | nil =>
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj : j < P.length := by simpa [row] using hj
    simp [row, hj]
  | cons a t ih =>
    have ha := List.idxOf_lt_length_of_mem (h a List.mem_cons_self)
    have : ∑ j ∈ range P.length, (if j = P.idxOf a.2 then (a.1 : K) else 0) * x j =
        a.1 * x (P.idxOf a.2) := by
      simp [ite_mul, Finset.sum_ite_eq', ha]
    rw [List.map_cons, List.sum_cons, ← ih fun a ha => h a (List.mem_cons_of_mem _ ha), ← this]
    simp only [row, List.length_map, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    have hi : a.2 = P[j] ↔ j = P.idxOf a.2 :=
      ⟨fun h => by rw [h, hP.idxOf_getElem], by rintro rfl; simp⟩
    simp [List.getD_eq_getElem?_getD, hj, hi, add_mul]

private theorem rows_mem_iff (hP : P.Nodup) {ts : List Inequality}
    (h : ∀ t ∈ ts, ∀ a ∈ t.1, a.2 ∈ P) : ts.map (row P) ∈ LPFeasibility ↔
      ∃ q : ℕ × ℕ → K, ∀ t ∈ ts, (t.1.map fun a => a.1 * q a.2).sum ≤ (t.2 : K) := by
  rw [LPFeasibility.mem_iff_exists_forall_sum_range_le (K := K)]
  simp only [List.forall_mem_map]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun e => x (P.idxOf e), fun t ht => (sum_row hP x t.2 t.1 (h t ht)).symm.trans_le
      (hx t ht)⟩
  · rintro ⟨q, hq⟩
    refine ⟨fun j => q (P.getD j (0, 0)), fun t ht =>
      (sum_row hP _ t.2 t.1 (h t ht)).trans_le ((le_of_eq ?_).trans (hq t ht))⟩
    exact congrArg _ (List.map_congr_left fun a ha => by rw [List.getD_idxOf (h t ht a ha)])

end Rows

/-! ### The linear program of an instance -/

/-- The time-points, each one once. -/
private def points (I : Instance) : List ℕ :=
  selectDistinct I.network.points (List.replicate I.network.points.length true)

/-- The pairs of time-points, whose distances are the variables. -/
private def pairs (I : Instance) : List (ℕ × ℕ) :=
  (points I).flatMap fun i => (points I).map fun j => (i, j)

private def zeroRows (I : Instance) : List Inequality :=
  (points I).map (fun i => ([(1, (i, i))], 0)) ++ (points I).map fun i => ([(-1, (i, i))], 0)

private def triangleRows (I : Instance) : List Inequality :=
  (pairs I).flatMap fun e =>
    (points I).map fun k => ([(1, e), (-1, (e.1, k)), (-1, (k, e.2))], 0)

private def networkRows (I : Instance) : List Inequality :=
  (I.network.constraints.filter fun c => decide ((c.source, c.target) ∈ pairs I)).map fun c =>
    ([(1, (c.source, c.target))], c.bound)

private def crossRows (I : Instance) : List Inequality :=
  ((pairs I).filter fun e => !(decide (e.1 = I.ref) || (decide (e.2 = I.ref) ||
    decide (decide (e.1 ∈ I.first) = decide (e.2 ∈ I.first))))).map fun e =>
      ([(1, (e.1, I.ref)), (1, (I.ref, e.2)), (-1, e)], 0)

private def scoreRow (I : Instance) : Inequality :=
  (I.score.flatMap fun m => m.factors.map fun e => (-m.coeff, e),
    (I.score.map fun m => if m.factors.length = 0 then m.coeff else 0).sum - I.bound)

private def inequalities (I : Instance) : List Inequality :=
  scoreRow I :: (zeroRows I ++ (triangleRows I ++ (networkRows I ++ crossRows I)))

/-- The score is linear, and everything that it mentions is listed. -/
private def isValid (I : Instance) : Bool :=
  decide (I.ref ∈ points I) && I.score.all fun m =>
    decide (m.factors.length ≤ 1) && m.factors.all fun e => decide (e ∈ pairs I)

private def reduce (I : Instance) : List LinearInequality :=
  if isValid I then (inequalities I).map (row (pairs I)) else [⟨[], -1⟩]

attribute [local fun_prop] TemporalNetwork.enc_points_polyTime
  TemporalNetwork.enc_constraints_polyTime encTemporalConstraint_source_polyTime
  encTemporalConstraint_target_polyTime encTemporalConstraint_bound_polyTime

private theorem computableInPolyTime_reduce :
    ComputableInPolyTime reduce enc LPFeasibility.encSystem := by
  have h₁ : ComputableInPolyTime points enc (encList encNat) := by
    unfold points; fun_prop
  have h₂ : ComputableInPolyTime pairs enc (encList (encProd encNat encNat)) := by
    unfold pairs; fun_prop
  let E := encList (encProd (encList (encProd encIntBin (encProd encNat encNat))) encIntBin)
  have h₃ : ComputableInPolyTime zeroRows enc E := by unfold zeroRows; fun_prop
  have h₄ : ComputableInPolyTime triangleRows enc E := by unfold triangleRows; fun_prop
  have h₅ : ComputableInPolyTime networkRows enc E := by unfold networkRows; fun_prop
  have h₆ : ComputableInPolyTime crossRows enc E := by unfold crossRows; fun_prop
  have h₇ : ComputableInPolyTime scoreRow enc
      (encProd (encList (encProd encIntBin (encProd encNat encNat))) encIntBin) := by
    unfold scoreRow; fun_prop
  have h₈ : ComputableInPolyTime isValid enc encBool := by unfold isValid; fun_prop
  unfold reduce inequalities row LPFeasibility.encSystem
  fun_prop

/-! ### Correctness -/

section Correct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {I : Instance}

private theorem mem_points {v : ℕ} : v ∈ points I ↔ v ∈ I.network.points :=
  mem_selectDistinct_replicate

private theorem mem_pairs {e : ℕ × ℕ} :
    e ∈ pairs I ↔ e.1 ∈ I.network.points ∧ e.2 ∈ I.network.points := by
  obtain ⟨i, j⟩ := e
  simp [pairs, mem_points]

private theorem nodup_pairs : (pairs I).Nodup :=
  (nodup_selectDistinct _ _).product (nodup_selectDistinct _ _)

private theorem isValid_iff : isValid I ↔ I.ref ∈ I.network.points ∧ ∀ m ∈ I.score,
    m.factors.length ≤ 1 ∧ ∀ e ∈ m.factors, e.1 ∈ I.network.points ∧ e.2 ∈ I.network.points := by
  simp [isValid, mem_points, mem_pairs]

/-- All pairs in the inequalities are variables. -/
private theorem mem_pairs_of_mem (h : isValid I) :
    ∀ t ∈ inequalities I, ∀ a ∈ t.1, a.2 ∈ pairs I := by
  obtain ⟨hz, hs⟩ := isValid_iff.mp h
  simp only [inequalities, zeroRows, triangleRows, networkRows, crossRows, scoreRow,
    List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter]
  rintro _ (rfl | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨e, he, k, hk, rfl⟩ | ⟨c, ⟨-, hc⟩, rfl⟩ |
    ⟨e, ⟨he, -⟩, rfl⟩) a ha
  · obtain ⟨m, hm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact mem_pairs.mpr ((hs m hm).2 e he)
  all_goals grind [mem_points, mem_pairs]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A linear score is a constant and a linear form. -/
private theorem value_eq (q : ℕ × ℕ → K) : ∀ s : List Monomial, (∀ m ∈ s, m.factors.length ≤ 1) →
    value s (fun i j => q (i, j)) = ((s.map fun m => if m.factors.length = 0 then m.coeff
      else 0).sum : ℤ) - ((s.flatMap fun m => m.factors.map fun e => (-m.coeff, e)).map
        fun a => (a.1 : K) * q a.2).sum
  | [], _ => by simp [value]
  | m :: s, h => by
    have ih := value_eq q s fun m hm => h m (List.mem_cons_of_mem _ hm)
    have hm := h m List.mem_cons_self
    simp only [value, List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append] at ih ⊢
    rw [ih]
    obtain ⟨a, l⟩ := m
    match l, hm with
    | [], _ => simp; ring
    | [e], _ => simp; ring

/-- The linear program says that its variables are the distances of a decoupling that reaches the
bound. -/
private theorem forall_inequalities_iff (h : isValid I) (hz : I.ref ∈ I.network.points)
    (q : ℕ × ℕ → K) :
    (∀ t ∈ inequalities I, (t.1.map fun a => a.1 * q a.2).sum ≤ (t.2 : K)) ↔
      I.bound ≤ value I.score (fun i j => q (i, j)) ∧
        IsDecouplingDistance ⟨I.ref, hz⟩ (fun v => decide (v.val ∈ I.first)) (I.network.matrix K)
          fun i j => q (i.val, j.val) := by
  have hs : ∀ m ∈ I.score, m.factors.length ≤ 1 := fun m hm => ((isValid_iff.mp h).2 m hm).1
  have h₁ : (((scoreRow I).1.map fun a => (a.1 : K) * q a.2).sum ≤ ((scoreRow I).2 : K)) ↔
      I.bound ≤ value I.score (fun i j => q (i, j)) := by
    rw [value_eq q _ hs]
    simp only [scoreRow, Int.cast_sub]
    constructor <;> intro h <;> linarith
  simp only [inequalities, List.forall_mem_cons, List.forall_mem_append, h₁]
  refine and_congr_right fun _ => ?_
  simp only [zeroRows, triangleRows, networkRows, crossRows, List.forall_mem_map,
    List.forall_mem_append, List.forall_mem_flatMap, List.mem_filter, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, mem_points, mem_pairs, decide_eq_true_eq, Prod.forall,
    Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_mul, add_zero]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩
    refine ⟨fun ⟨i, hi⟩ => le_antisymm (h₁ i hi) (neg_nonpos.mp (h₂ i hi)),
      fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ => ?_,
      fun ⟨i, hi⟩ ⟨j, hj⟩ => TemporalNetwork.coe_le_matrix_iff.mpr fun c hc hci hcj => ?_,
      fun ⟨i, hi⟩ ⟨j, hj⟩ hij => ?_⟩
    · linarith [h₃ i j ⟨hi, hj⟩ k hk]
    · subst hci hcj
      exact h₄ c ⟨hc, hi, hj⟩
    · linarith [h₅ i j ⟨⟨hi, hj⟩, by simpa [IsLocalPair, Subtype.ext_iff] using hij⟩]
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨⟨fun i hi => (h₁ ⟨i, hi⟩).le, fun i hi => neg_nonpos.mpr (h₁ ⟨i, hi⟩).ge⟩,
      fun i j hij k hk => ?_, fun c ⟨hc, hi, hj⟩ => ?_, fun i j ⟨hij, h⟩ => ?_⟩
    · linarith [h₂ ⟨i, hij.1⟩ ⟨j, hij.2⟩ ⟨k, hk⟩]
    · exact TemporalNetwork.coe_le_matrix_iff.mp (h₃ ⟨_, hi⟩ ⟨_, hj⟩) c hc rfl rfl
    · linarith [h₄ ⟨i, hij.1⟩ ⟨j, hij.2⟩ (by simpa [IsLocalPair, Subtype.ext_iff] using h)]

private theorem reduce_mem_iff : reduce I ∈ LPFeasibility ↔ I ∈ LinearDecoupling K := by
  by_cases h : isValid I
  · obtain ⟨hz, hs⟩ := isValid_iff.mp h
    rw [reduce, ite_eq_left h, rows_mem_iff (K := K) nodup_pairs (mem_pairs_of_mem h)]
    simp only [forall_inequalities_iff h hz]
    constructor
    · rintro ⟨q, hb, hq⟩
      obtain ⟨C, hC, hc⟩ := hq.exists_isDecoupling
      exact ⟨fun m hm => (hs m hm).1, hz, C, _, fun i j => q (i, j), hC, hc,
        fun m hm e he => ⟨((hs m hm).2 e he).1, ((hs m hm).2 e he).2, rfl⟩, hb⟩
    · rintro ⟨-, hz, C, c, w, hC, hc, hw, hb⟩
      obtain ⟨p, hp, hcp⟩ := hC.exists_isDecouplingDistance hc
      let q : ℕ × ℕ → K := fun e =>
        if h : e.1 ∈ I.network.points ∧ e.2 ∈ I.network.points then p ⟨_, h.1⟩ ⟨_, h.2⟩ else 0
      have hq : (fun i j : {v // v ∈ I.network.points} => q (i.val, j.val)) = p := by
        funext i j; simp [q, i.property, j.property]
      refine ⟨q, hb.trans_eq ?_, hq ▸ hp⟩
      refine congrArg List.sum (List.map_congr_left fun m hm => congrArg ((m.coeff : K) * ·)
        (congrArg List.prod (List.map_congr_left fun e he => ?_)))
      obtain ⟨hi, hj, h⟩ := hw m hm e he
      have := (hcp _ _ (h ▸ WithTop.coe_ne_top)).symm.trans h
      simpa [q, hi, hj] using (WithTop.coe_injective this).symm
  · rw [reduce, ite_eq_right h]
    refine iff_of_false ?_ fun ⟨hs, hz, _, _, _, _, _, hw, _⟩ => h (isValid_iff.mpr
      ⟨hz, fun m hm => ⟨hs m hm, fun e he => ?_⟩⟩)
    · rintro ⟨x, hx⟩
      have := hx _ (List.mem_singleton_self _)
      norm_num at this
    · obtain ⟨hi, hj, -⟩ := hw m hm e he
      exact ⟨hi, hj⟩

end Correct

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Whether a decoupling reaches a linear score reduces to linear programming in polynomial time**
([Planken, de Weerdt and Witteveen][PlankenEtAl2010], Section 7, pp. 793-794). -/
theorem linearDecoupling_polyTimeReducible_lpFeasibility :
    PolyTimeReducible enc LPFeasibility.encSystem (LinearDecoupling K) LPFeasibility :=
  ⟨reduce, computableInPolyTime_reduce, fun _ => reduce_mem_iff.symm⟩

/-- For linear scores the problem is in NP and in coNP. -/
theorem linearDecoupling_mem_NP_inter_coNP : LinearDecoupling K ∈ NP enc ∩ coNP enc :=
  ⟨(linearDecoupling_polyTimeReducible_lpFeasibility K).mem_NP LPFeasibility.mem_NP,
    (linearDecoupling_polyTimeReducible_lpFeasibility K).mem_coNP LPFeasibility.mem_coNP⟩

/-- For linear scores the problem is in P if the feasibility of linear programs is
([Planken, de Weerdt and Witteveen][PlankenEtAl2010], Theorem 5, p. 794, where this is known). -/
theorem linearDecoupling_mem_P_of_lpFeasibility_mem_P
    (h : LPFeasibility ∈ P LPFeasibility.encSystem) : LinearDecoupling K ∈ P enc :=
  (linearDecoupling_polyTimeReducible_lpFeasibility K).mem_P h

/-- The answer is the same in all linearly ordered fields. -/
theorem linearDecoupling_eq (K' : Type*) [Field K'] [LinearOrder K'] [IsStrictOrderedRing K'] :
    LinearDecoupling K = LinearDecoupling K' :=
  Set.ext fun _ => reduce_mem_iff.symm.trans reduce_mem_iff

end Cslib.Complexity.OptimalDecoupling
