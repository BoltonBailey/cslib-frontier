/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.WeightedCut.RealCut
public import Mathlib.Logic.Relation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum flows with capacities in a linearly ordered field

Flows on a finite vertex type `V` with capacities `W : V → V → K` in a linearly ordered field `K`
(for example `ℝ` or `ℚ`), and the max-flow min-cut theorem in this setting. The integral theory
over `ℕ`, with algorithms, is in `CslibFrontier.Algorithms.Lean.MaxFlow.Basic`.

**Source mapping.** [Schrijver2003], Section 10.1 (pp. 148–149), defines flows on a digraph with
real capacities `c : A → ℝ₊`, conservation and the value as net outflow at `s`; Theorem 10.3
(Section 10.2, p. 150) is the max-flow min-cut theorem. This module differs in three ways:

* A flow is a function `f : V × V → K` on all ordered pairs, so absent arcs are pairs of capacity
  `0`. Antiparallel arcs, loops, arcs into `s` and arcs out of `t` are allowed; a loop contributes
  to both the outflow and the inflow of its vertex, so it cancels.
* Capacities lie in an arbitrary linearly ordered field `K` rather than in `ℝ`. This is an
  extension of the source statement.
* Since `K` need not be complete, a maximum flow is not obtained by compactness. It comes from
  linear-programming duality over `K` (`Matrix.exists_isGreatest_of_bddAbove`), and augmenting
  paths need not terminate either.

Since capacities need not be integers, augmenting paths need not terminate. Instead, a maximum
flow is obtained from linear-programming duality over `K`
(`Matrix.exists_isGreatest_of_bddAbove`). Its optimality is then certified by the set of vertices
reachable from `s` in the residual graph: if `t` were reachable, an augmentation along the
reachability relation would increase the value.

## Main definitions

* `Cslib.Algorithms.Lean.MaxFlow.IsFeasibleRealFlow`: capacity and conservation constraints.
* `Cslib.Algorithms.Lean.MaxFlow.realNetOut`: net outflow at a vertex; the value at the source.
* `Cslib.Algorithms.Lean.MaxFlow.IsMaxRealFlow`: the greatest value of a feasible flow.
* `Cslib.Algorithms.Lean.MaxFlow.Residual`: positive-residual-capacity arcs of a flow.
* `Cslib.Algorithms.Lean.MaxFlow.maxMinCut`: vertices that cannot reach the sink in the residual
  graph (the unique maximal minimum `s`–`t` cut for a maximum flow).

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.IsFeasibleRealFlow.realNetOut_eq_sub`: the value of a feasible
  flow equals its net flow across any `s`–`t` cut.
* `Cslib.Algorithms.Lean.MaxFlow.IsFeasibleRealFlow.realNetOut_le_cutWeight`: weak duality.
* `Cslib.Algorithms.Lean.MaxFlow.exists_isMaxRealFlow`: a maximum flow exists.
* `Cslib.Algorithms.Lean.MaxFlow.not_resReachable_of_isMaxRealFlow`: a maximum `s`–`t` flow admits
  no residual path from `s` to `t`.
* `Cslib.Algorithms.Lean.MaxFlow.isMaxRealFlow_minRealCutBetween`: the **max-flow min-cut
  theorem**, the maximum flow value is `minRealCutBetween W s t`.
* `Cslib.Algorithms.Lean.MaxFlow.cutWeight_maxMinCut`,
  `Cslib.Algorithms.Lean.MaxFlow.subset_maxMinCut_of_minCut`: for any maximum `s`–`t` flow `f`,
  `maxMinCut W f t` is a minimum `s`–`t` cut containing every minimum `s`–`t` cut.

## References

* [FordFulkerson1962]
* [Schrijver2003]
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Cslib.WeightedCut Finset Matrix

variable {V : Type*} [Fintype V] {K : Type*} [Field K]

/-- The net outflow `∑ w, f (v, w) - ∑ u, f (u, v)` of `f` at `v`. At the source `s` this is the
value of the flow. -/
@[expose] def realNetOut (f : V × V → K) (v : V) : K :=
  ∑ w, f (v, w) - ∑ u, f (u, v)

theorem realNetOut_add (f g : V × V → K) (v : V) :
    realNetOut (f + g) v = realNetOut f v + realNetOut g v := by
  sum_ring [realNetOut, Pi.add_apply]

theorem realNetOut_smul (c : K) (f : V × V → K) (v : V) :
    realNetOut (c • f) v = c * realNetOut f v := by
  sum_ring [realNetOut, Pi.smul_apply, smul_eq_mul]

/-- `c` units on the single arc `(a, b)` leave `a` and enter `b`. -/
theorem realNetOut_single [DecidableEq V] (a b : V) (c : K) (v : V) :
    realNetOut (Pi.single (a, b) c) v = (if v = a then c else 0) - (if v = b then c else 0) := by
  simp [realNetOut, Pi.single_apply, ite_and]

variable [LinearOrder K]

/-- A feasible `s`–`t` flow for the capacities `W`: every arc value `f (u, v)` lies between `0`
and `W u v`, and inflow equals outflow at every vertex other than `s` and `t`. -/
@[expose] def IsFeasibleRealFlow (W : V → V → K) (s t : V) (f : V × V → K) : Prop :=
  (∀ u v, 0 ≤ f (u, v)) ∧ (∀ u v, f (u, v) ≤ W u v) ∧
    ∀ v, v ≠ s → v ≠ t → ∑ u, f (u, v) = ∑ w, f (v, w)

/-- `val` is the greatest value of a feasible `s`–`t` flow for the capacities `W`. -/
@[expose] def IsMaxRealFlow (W : V → V → K) (s t : V) (val : K) : Prop :=
  IsGreatest ((realNetOut · s) '' {f | IsFeasibleRealFlow W s t f}) val

/-! ### Flow across a cut -/

variable {W : V → V → K} {s t : V} {f : V × V → K}

theorem IsFeasibleRealFlow.realNetOut_eq_zero (hf : IsFeasibleRealFlow W s t f) {v : V}
    (hs : v ≠ s) (ht : v ≠ t) : realNetOut f v = 0 := by
  rw [realNetOut, hf.2.2 v hs ht, sub_self]

variable [DecidableEq V]

/-- The value of a feasible flow equals its net flow across any `s`–`t` cut `X`: the flow on
arcs leaving `X` minus the flow on arcs entering `X`. -/
theorem IsFeasibleRealFlow.realNetOut_eq_sub (hf : IsFeasibleRealFlow W s t f) {X : Finset V}
    (hs : s ∈ X) (ht : t ∉ X) :
    realNetOut f s =
      ∑ u ∈ X, ∑ v ∈ univ \ X, f (u, v) - ∑ u ∈ X, ∑ v ∈ univ \ X, f (v, u) := by
  have hsplit (x : V) : realNetOut f x =
      (∑ v ∈ univ \ X, f (x, v) - ∑ v ∈ univ \ X, f (v, x)) +
        (∑ v ∈ X, f (x, v) - ∑ v ∈ X, f (v, x)) := by
    rw [realNetOut, ← sum_sdiff (subset_univ X) (f := fun v => f (x, v)),
      ← sum_sdiff (subset_univ X) (f := fun v => f (v, x))]
    ring
  rw [← sum_eq_single_of_mem s hs (fun x hx hxs => hf.realNetOut_eq_zero hxs fun h => ht (h ▸ hx)),
    sum_congr rfl fun x _ => hsplit x, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    sum_comm (s := X) (t := X) (f := fun x v => f (v, x)), sub_self, add_zero]

variable [IsStrictOrderedRing K]

/-- **Weak duality**: the value of a feasible `s`–`t` flow is at most the weight of every `s`–`t`
cut. -/
theorem IsFeasibleRealFlow.realNetOut_le_cutWeight (hf : IsFeasibleRealFlow W s t f)
    {X : Finset V} (hs : s ∈ X) (ht : t ∉ X) : realNetOut f s ≤ cutWeight W X := by
  rw [hf.realNetOut_eq_sub hs ht, cutWeight]
  linarith [sum_le_sum (s := X) fun u _ => sum_le_sum (s := univ \ X) fun v _ => hf.2.1 u v,
    sum_nonneg (s := X) fun u _ => sum_nonneg (s := univ \ X) fun v _ => hf.1 v u]

/-! ### Existence of a maximum flow -/

/-- Signed incidence of the arc `e` at `v`: `1` if `e` enters `v`, `-1` if it leaves `v`, and `0`
otherwise, including for loops. -/
private def inflow (v : V) (e : V × V) : K :=
  (if e.2 = v then 1 else 0) - (if e.1 = v then 1 else 0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem inflow_dotProduct (v : V) (f : V × V → K) :
    inflow v ⬝ᵥ f = ∑ u, f (u, v) - ∑ w, f (v, w) := by
  simp only [dotProduct, inflow, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    Fintype.sum_prod_type]
  congr 1
  · simp
  · rw [sum_eq_single v (fun a _ ha => by simp [ha]) (by simp)]
    simp

/-- Conservation at the vertices other than `s` and `t`, as a matrix. -/
private def conservationMatrix (s t : V) : Matrix V (V × V) K :=
  Matrix.of fun v e => if v = s ∨ v = t then 0 else inflow v e

/-- The constraints of `IsFeasibleRealFlow` as a system `flowMatrix s t *ᵥ f ≤ flowBound W`:
capacities, non-negativity, and conservation as two opposite inequalities. -/
private def flowMatrix (s t : V) : Matrix ((V × V) ⊕ (V × V) ⊕ V ⊕ V) (V × V) K :=
  fromRows 1 (fromRows (-1) (fromRows (conservationMatrix s t) (-conservationMatrix s t)))

private def flowBound (W : V → V → K) : (V × V) ⊕ (V × V) ⊕ V ⊕ V → K :=
  Sum.elim (fun e => W e.1 e.2) (Sum.elim 0 (Sum.elim 0 0))

private theorem flowMatrix_mulVec_le_iff :
    flowMatrix s t *ᵥ f ≤ flowBound W ↔ IsFeasibleRealFlow W s t f := by
  have hC (v : V) : (conservationMatrix s t *ᵥ f) v =
      if v = s ∨ v = t then 0 else ∑ u, f (u, v) - ∑ w, f (v, w) := by
    simp only [conservationMatrix, mulVec, dotProduct, Matrix.of_apply]
    split_ifs with h
    · simp
    · exact inflow_dotProduct v f
  simp only [flowMatrix, flowBound, fromRows_mulVec, one_mulVec, neg_mulVec, Sum.elim_le_elim_iff]
  simp only [Pi.le_def, Pi.zero_apply, neg_nonpos, Prod.forall, hC]
  refine ⟨fun ⟨hcap, hnn, hle, hge⟩ => ⟨hnn, hcap, fun v hs ht => sub_eq_zero.mp ?_⟩,
    fun ⟨hnn, hcap, hcons⟩ => ?_⟩
  · simpa [hs, ht] using le_antisymm (hle v) (hge v)
  · have h0 (v : V) : (if v = s ∨ v = t then (0 : K) else ∑ u, f (u, v) - ∑ w, f (v, w)) = 0 := by
      split_ifs with h
      · rfl
      · rw [hcons v (not_or.1 h).1 (not_or.1 h).2, sub_self]
    exact ⟨hcap, hnn, fun v => (h0 v).le, fun v => (h0 v).ge⟩

/-- The value `realNetOut f s` as a linear objective. -/
private def valueCoeff (s : V) : V × V → K :=
  -inflow s

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem valueCoeff_dotProduct (s : V) (f : V × V → K) :
    valueCoeff s ⬝ᵥ f = realNetOut f s := by
  rw [valueCoeff, neg_dotProduct, inflow_dotProduct, realNetOut]
  ring

omit [DecidableEq V] in
/-- For non-negative capacities a maximum flow exists. Since the capacities need not be integers,
it is obtained from linear-programming duality over `K` rather than from augmenting paths. -/
theorem exists_isMaxRealFlow (hW : ∀ u v, 0 ≤ W u v) (s t : V) :
    ∃ f, IsFeasibleRealFlow W s t f ∧ IsMaxRealFlow W s t (realNetOut f s) := by
  classical
  have himage : (realNetOut · s) '' {f | IsFeasibleRealFlow W s t f} =
      (valueCoeff s ⬝ᵥ ·) '' {x | flowMatrix s t *ᵥ x ≤ flowBound W} :=
    congrArg₂ (· '' ·) (funext fun x => (valueCoeff_dotProduct s x).symm)
      (Set.ext fun _ => flowMatrix_mulVec_le_iff.symm)
  have hbdd : BddAbove ((valueCoeff s ⬝ᵥ ·) '' {x | flowMatrix s t *ᵥ x ≤ flowBound W}) := by
    refine ⟨∑ w, W s w, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hnn, hcap, -⟩ := flowMatrix_mulVec_le_iff.mp hx
    dsimp only
    rw [valueCoeff_dotProduct, realNetOut]
    linarith [sum_le_sum (s := univ) fun w _ => hcap s w,
      sum_nonneg (s := univ) fun u _ => hnn u s]
  obtain ⟨f, hf, hmax⟩ := exists_isGreatest_of_bddAbove (flowMatrix s t) (flowBound W)
    (valueCoeff s) ⟨0, flowMatrix_mulVec_le_iff.mpr ⟨fun _ _ => le_rfl, hW, fun _ _ _ => by simp⟩⟩
    hbdd
  exact ⟨f, flowMatrix_mulVec_le_iff.mp hf,
    by rwa [IsMaxRealFlow, himage, ← valueCoeff_dotProduct]⟩

/-! ### Max-flow min-cut -/

/-- The arc `(u, v)` has positive residual capacity for `f`: unused capacity on `(u, v)` or
cancellable flow on `(v, u)`. -/
@[expose] def Residual (W : V → V → K) (f : V × V → K) (u v : V) : Prop :=
  f (u, v) < W u v ∨ 0 < f (v, u)

/-- A value between `a` and `a + μ * d` stays above a common lower bound. -/
private theorem le_add_mul_of_le {lo a d μ μ' : K} (h₀ : 0 ≤ μ') (h₁ : μ' ≤ μ) (ha : lo ≤ a)
    (had : lo ≤ a + μ * d) : lo ≤ a + μ' * d := by
  rcases le_total 0 d with hd | hd
  · nlinarith [mul_nonneg h₀ hd]
  · nlinarith [mul_le_mul_of_nonpos_right h₁ hd]

/-- A value between `a` and `a + μ * d` stays below a common upper bound. -/
private theorem add_mul_le_of_le {hi a d μ μ' : K} (h₀ : 0 ≤ μ') (h₁ : μ' ≤ μ) (ha : a ≤ hi)
    (had : a + μ * d ≤ hi) : a + μ' * d ≤ hi := by
  rcases le_total 0 d with hd | hd
  · nlinarith [mul_le_mul_of_nonneg_right h₁ hd]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos h₀ hd]

/-- If `v` is reachable from `s` in the residual graph of `f`, some direction `d` sends one unit
from `s` to `v` (net outflow `1` at `s`, `-1` at `v`, `0` elsewhere when `s ≠ v`), and a positive
multiple `μ • d` can be added to `f` within the capacities. -/
private theorem exists_augmentation (hnn : ∀ e, 0 ≤ f e) (hcap : ∀ e, f e ≤ W e.1 e.2) {v : V}
    (hv : Relation.ReflTransGen (Residual W f) s v) :
    ∃ d : V × V → K, ∃ μ : K, 0 < μ ∧
      (∀ x, realNetOut d x = (if x = s then 1 else 0) - (if x = v then 1 else 0)) ∧
      ∀ e, 0 ≤ f e + μ * d e ∧ f e + μ * d e ≤ W e.1 e.2 := by
  induction hv with
  | refl =>
    refine ⟨0, 1, one_pos, fun x => by simp [realNetOut], fun e => ?_⟩
    simpa using ⟨hnn e, hcap e⟩
  | @tail v w _ hvw ih =>
    obtain ⟨d, μ, hμ, hnet, hb⟩ := ih
    -- One more residual step `(v, w)`: either push along `(v, w)` or cancel along `(w, v)`.
    suffices step : ∀ (e₀ : V × V) (σ r : K), 0 < r →
        (∀ x, realNetOut (Pi.single e₀ σ) x =
          (if x = v then 1 else 0) - (if x = w then 1 else 0)) →
        (∀ μ', 0 ≤ μ' → μ' ≤ μ → μ' * (|d e₀| + 1) ≤ r →
          0 ≤ f e₀ + μ' * (d e₀ + σ) ∧ f e₀ + μ' * (d e₀ + σ) ≤ W e₀.1 e₀.2) →
        ∃ d : V × V → K, ∃ μ : K, 0 < μ ∧
          (∀ x, realNetOut d x = (if x = s then 1 else 0) - (if x = w then 1 else 0)) ∧
          ∀ e, 0 ≤ f e + μ * d e ∧ f e + μ * d e ≤ W e.1 e.2 by
      by_cases hfwd : f (v, w) < W v w
      · refine step (v, w) 1 (W v w - f (v, w)) (by linarith) (realNetOut_single v w 1) ?_
        intro μ' h₀ h₁ hr
        have hle : μ' * (d (v, w) + 1) ≤ μ' * (|d (v, w)| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self (d (v, w))]) h₀
        have hlo := le_add_mul_of_le h₀ h₁ (hnn (v, w)) (hb (v, w)).1
        constructor <;> nlinarith
      · have hbwd : 0 < f (w, v) := hvw.resolve_left hfwd
        refine step (w, v) (-1) (f (w, v)) hbwd (fun x => ?_) ?_
        · rw [realNetOut_single]
          split_ifs <;> ring
        · intro μ' h₀ h₁ hr
          have hle : μ' * (-(|d (w, v)|) - 1) ≤ μ' * (d (w, v) - 1) :=
            mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (d (w, v))]) h₀
          have hhi := add_mul_le_of_le h₀ h₁ (hcap (w, v)) (hb (w, v)).2
          constructor <;> nlinarith
    intro e₀ σ r hr hsingle hmove
    have hpos : 0 < |d e₀| + 1 := by positivity
    refine ⟨d + Pi.single e₀ σ, min μ (r / (|d e₀| + 1)), lt_min hμ (div_pos hr hpos),
      fun x => ?_, fun e => ?_⟩
    · rw [realNetOut_add, hnet, hsingle]
      ring
    · have h₀ : 0 ≤ min μ (r / (|d e₀| + 1)) := (lt_min hμ (div_pos hr hpos)).le
      have h₁ : min μ (r / (|d e₀| + 1)) ≤ μ := min_le_left _ _
      by_cases he : e = e₀
      · subst he
        simpa using hmove _ h₀ h₁ ((le_div_iff₀ hpos).mp (min_le_right _ _))
      · simp only [Pi.add_apply, Pi.single_eq_of_ne he, add_zero]
        exact ⟨le_add_mul_of_le h₀ h₁ (hnn e) (hb e).1, add_mul_le_of_le h₀ h₁ (hcap e) (hb e).2⟩

omit [DecidableEq V] in
/-- A maximum `s`–`t` flow admits no residual path from `s` to `t` when `s ≠ t`. -/
theorem not_resReachable_of_isMaxRealFlow (hf : IsFeasibleRealFlow W s t f)
    (hmax : IsMaxRealFlow W s t (realNetOut f s)) (hst : s ≠ t) :
    ¬ Relation.ReflTransGen (Residual W f) s t := by
  classical
  intro hreach
  obtain ⟨d, μ, hμ, hnet, hb⟩ :=
    exists_augmentation (fun e => hf.1 e.1 e.2) (fun e => hf.2.1 e.1 e.2) hreach
  have hfeas : IsFeasibleRealFlow W s t (f + μ • d) := by
    refine ⟨fun u v => (hb (u, v)).1, fun u v => (hb (u, v)).2, fun v hvs hvt => ?_⟩
    rw [eq_comm, ← sub_eq_zero, ← realNetOut]
    simp [realNetOut_add, realNetOut_smul, hnet, hf.realNetOut_eq_zero hvs hvt, hvs, hvt]
  have := hmax.2 ⟨_, hfeas, rfl⟩
  simp only [realNetOut_add, realNetOut_smul, hnet, ↓reduceIte, hst] at this
  linarith

/-- **Max-flow min-cut theorem** over a linearly ordered field ([Schrijver2003], Theorem 10.3,
p. 150, extended from `ℝ` to `K`; [FordFulkerson1962], Chapter I, Sections 4–8): for non-negative
capacities `W` and distinct `s` and `t`, a value `v : K` is the greatest value of a feasible
`s`–`t` flow if and only if `(v : WithTop K)` equals the minimum `s`–`t` cut weight
`minRealCutBetween W s t`. The maximum is attained (`exists_isMaxRealFlow`). -/
theorem isMaxRealFlow_minRealCutBetween (hW : ∀ u v, 0 ≤ W u v) (hst : s ≠ t) {v : K} :
    IsMaxRealFlow W s t v ↔ (v : WithTop K) = minRealCutBetween W s t := by
  classical
  obtain ⟨f, hf, hmax⟩ := exists_isMaxRealFlow hW s t
  have hval : ↑(realNetOut f s) = minRealCutBetween W s t := by
    apply le_antisymm
    · obtain ⟨X, hs, ht, hX⟩ := exists_cutWeight_eq_minRealCutBetween W hst
      exact hX ▸ WithTop.coe_le_coe.mpr (hf.realNetOut_le_cutWeight hs ht)
    -- The vertices reachable from `s` in the residual graph form a cut of weight `realNetOut f s`.
    let X : Finset V := univ.filter (Relation.ReflTransGen (Residual W f) s)
    have hsX : s ∈ X := mem_filter.mpr ⟨mem_univ s, Relation.ReflTransGen.refl⟩
    have htX : t ∉ X := fun htX =>
      not_resReachable_of_isMaxRealFlow hf hmax hst (mem_filter.mp htX).2
    have hsat : ∀ u ∈ X, ∀ v ∈ univ \ X, f (u, v) = W u v ∧ f (v, u) = 0 := by
      intro u hu v hv
      have hres : ¬ Residual W f u v := fun h =>
        (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hu).2.tail h⟩)
      simp only [Residual, not_or, not_lt] at hres
      exact ⟨le_antisymm (hf.2.1 u v) hres.1, le_antisymm hres.2 (hf.1 v u)⟩
    rw [hf.realNetOut_eq_sub hsX htX,
      sum_congr rfl fun u hu => sum_congr rfl fun v hv => (hsat u hu v hv).1,
      sum_eq_zero fun u hu => sum_eq_zero fun v hv => (hsat u hu v hv).2, sub_zero, ← cutWeight]
    exact minRealCutBetween_le_cutWeight W hsX htX
  exact ⟨fun hv => (IsGreatest.unique hv hmax).symm ▸ hval,
    fun hv => WithTop.coe_injective (hv.trans hval.symm) ▸ hmax⟩

/-! ### Maximal minimum `s`–`t` cut from the residual graph -/

omit [DecidableEq V] [IsStrictOrderedRing K] in
/-- The **unique maximal `s`–`t` minimum cut** induced by a maximum flow `f` on `W`: all vertices
that cannot reach `t` in the residual graph of `f` ([FordFulkerson1962]). -/
noncomputable def maxMinCut (W : V → V → K) (f : V × V → K) (t : V) : Finset V :=
  open scoped Classical in
  univ.filter fun v => ¬ Relation.ReflTransGen (Residual W f) v t

omit [DecidableEq V] [IsStrictOrderedRing K] in
theorem mem_maxMinCut {v : V} :
    v ∈ maxMinCut W f t ↔ ¬ Relation.ReflTransGen (Residual W f) v t := by
  classical
  simp [maxMinCut]

omit [DecidableEq V] in
theorem source_mem_maxMinCut (hf : IsFeasibleRealFlow W s t f)
    (hmax : IsMaxRealFlow W s t (realNetOut f s)) (hst : s ≠ t) :
    s ∈ maxMinCut W f t :=
  mem_maxMinCut.2 (not_resReachable_of_isMaxRealFlow hf hmax hst)

omit [DecidableEq V] [IsStrictOrderedRing K] in
theorem sink_notMem_maxMinCut (W : V → V → K) (f : V × V → K) (t : V) :
    t ∉ maxMinCut W f t := by
  rw [mem_maxMinCut]
  exact fun h => h .refl

omit [DecidableEq V] [IsStrictOrderedRing K] in
theorem sat_of_maxMinCut (hf : IsFeasibleRealFlow W s t f) {u v : V}
    (hu : u ∈ maxMinCut W f t) (hv : v ∉ maxMinCut W f t) :
    f (u, v) = W u v ∧ f (v, u) = 0 := by
  rw [mem_maxMinCut] at hu hv
  push Not at hv
  have hnr : ¬ Residual W f u v := fun h => hu (Relation.ReflTransGen.head h hv)
  simp only [Residual, not_or, not_lt] at hnr
  exact ⟨le_antisymm (hf.2.1 u v) hnr.1, le_antisymm hnr.2 (hf.1 v u)⟩

/-- For any maximum `s`–`t` flow `f`, `maxMinCut W f t` is a minimum `s`–`t` cut. -/
theorem cutWeight_maxMinCut (hW : ∀ u v, 0 ≤ W u v) (hst : s ≠ t)
    (hf : IsFeasibleRealFlow W s t f) (hmax : IsMaxRealFlow W s t (realNetOut f s)) :
    ↑(cutWeight W (maxMinCut W f t)) = minRealCutBetween W s t := by
  have hs := source_mem_maxMinCut hf hmax hst
  have ht := sink_notMem_maxMinCut W f t
  have hval : realNetOut f s = cutWeight W (maxMinCut W f t) := by
    rw [hf.realNetOut_eq_sub hs ht,
      sum_congr rfl fun u hu => sum_congr rfl fun v hv =>
        (sat_of_maxMinCut hf hu (mem_sdiff.1 hv).2).1,
      sum_eq_zero fun u hu => sum_eq_zero fun v hv =>
        (sat_of_maxMinCut hf hu (mem_sdiff.1 hv).2).2,
      sub_zero, ← cutWeight]
  rw [← hval]
  exact (isMaxRealFlow_minRealCutBetween hW hst).mp hmax

/-- **Maximality of `maxMinCut`**: for any maximum `s`–`t` flow `f`, every minimum `s`–`t` cut `X`
is contained in `maxMinCut W f t`. -/
theorem subset_maxMinCut_of_minCut (hW : ∀ u v, 0 ≤ W u v) (hst : s ≠ t)
    (hf : IsFeasibleRealFlow W s t f) (hmax : IsMaxRealFlow W s t (realNetOut f s))
    {X : Finset V} (hs : s ∈ X) (ht : t ∉ X)
    (hX : ↑(cutWeight W X) = minRealCutBetween W s t) :
    X ⊆ maxMinCut W f t := by
  have hval_eq : realNetOut f s = cutWeight W X :=
    WithTop.coe_injective (((isMaxRealFlow_minRealCutBetween hW hst).mp hmax).trans hX.symm)
  have hno_cross : ∀ u ∈ X, ∀ v ∉ X, ¬ Residual W f u v := by
    intro u hu v hv hres
    have hv_sd : v ∈ univ \ X := mem_sdiff.2 ⟨mem_univ _, hv⟩
    have hdiff_zero :
        (∑ x ∈ X, ∑ y ∈ univ \ X, (W x y - f (x, y))) +
        (∑ x ∈ X, ∑ y ∈ univ \ X, f (y, x)) = 0 := by
      have hsub := hf.realNetOut_eq_sub hs ht
      rw [hval_eq, cutWeight] at hsub
      simp only [sum_sub_distrib]
      linarith
    have hnn1 : 0 ≤ ∑ x ∈ X, ∑ y ∈ univ \ X, (W x y - f (x, y)) :=
      sum_nonneg fun x _ => sum_nonneg fun y _ => sub_nonneg.2 (hf.2.1 x y)
    have hnn2 : 0 ≤ ∑ x ∈ X, ∑ y ∈ univ \ X, f (y, x) :=
      sum_nonneg fun x _ => sum_nonneg fun y _ => hf.1 y x
    have hz1 : ∑ x ∈ X, ∑ y ∈ univ \ X, (W x y - f (x, y)) = 0 := by linarith
    have hz2 : ∑ x ∈ X, ∑ y ∈ univ \ X, f (y, x) = 0 := by linarith
    have h1 := (sum_eq_zero_iff_of_nonneg fun y _ => sub_nonneg.2 (hf.2.1 u y)).1
      ((sum_eq_zero_iff_of_nonneg fun x _ =>
        sum_nonneg fun y _ => sub_nonneg.2 (hf.2.1 x y)).1 hz1 u hu) v hv_sd
    have h2 := (sum_eq_zero_iff_of_nonneg fun y _ => hf.1 y u).1
      ((sum_eq_zero_iff_of_nonneg fun x _ =>
        sum_nonneg fun y _ => hf.1 y x).1 hz2 u hu) v hv_sd
    rcases hres with hlt | hpos <;> linarith
  intro u hu
  rw [mem_maxMinCut]
  intro hreach
  have hnot : ∀ w, Relation.ReflTransGen (Residual W f) w t → w ∉ X := by
    intro w hw
    induction hw using Relation.ReflTransGen.head_induction_on with
    | refl => exact ht
    | @head a b hab _ ih =>
      intro ha
      exact hno_cross a ha b ih hab
  exact hnot u hreach hu

end Cslib.Algorithms.Lean.MaxFlow
