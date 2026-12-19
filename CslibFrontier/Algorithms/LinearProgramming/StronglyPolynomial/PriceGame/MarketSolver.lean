/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.MarketFlow
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.MarketPotentials
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Executable Bit-Scaling Market Transshipment Solver and Canonical Balanced Prices

This module implements the deterministic, polynomial-step balanced-prices market solver used in
the price-game subroutine of [OpenAI2026StronglyPolynomialLP] (Section 4 and Appendix B):

1. Most-significant-bit doubling and unit-augmentation schedules for arbitrary natural supply
   vectors (`Market.Augment.schedule`, `Market.Augment.run_schedule`).
2. Integral unit augmentation along tight simple residual paths preserving feasibility and
   primal-dual optimality (`Market.Augment.applyPath`, `Market.Augment.one_unit`).
3. Effective decidable residual-arc enumeration, computable Bellman potentials, deterministic
   tie-broken argmax over eligible options, and balanced allocations covering zero-weight experts
   (`Market.Graph.Network.enumEdges`, `Market.Graph.Network.computePotential`, `Market.best`,
   `Market.allocation`, `Market.balanced_allocation`).
4. Deterministic witness-producing Bellman routes on dense indexed residual networks
   (`Market.Augment.vertexIndex`, `Market.Augment.route`, `Market.Augment.route_spec`).
5. Dense-array bit-scaling transshipment state and end-to-end integral solver
   (`Market.Augment.State`, `Market.Augment.Input`, `Market.Augment.Input.solve`,
   `Market.Augment.Input.solve_optimal`).
6. Final canonical zero-terminal price extraction and complete balanced-prices market solver
   (`Market.pricesFromFlow`, `Market.outputFromFlow`, `Market.computeWithDenominator`,
   `Market.compute`, `Market.computeWithDenominator_spec`, `Market.compute_balanced`).

## Main definitions

Inside `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame`:

* `Market.Augment.oddExperts`, `Market.Augment.schedule`, `Market.Augment.operation`,
  `Market.Augment.raiseAt`:
  most-significant-first binary transshipment schedules and state transitions.
* `Market.Augment.combine`, `Market.Augment.start`, `Market.Augment.finish`,
  `Market.Augment.direct`, `Market.Augment.applyPath`:
  residual-graph potentials, directed augmentation endpoints, direct dummy arcs, and signed path
  flow updates.
* `Market.Graph.Network.decideAllowed`, `Market.Graph.Network.enumEdges`,
  `Market.Graph.Network.computePotential`, `Market.options`, `Market.best`, `Market.allocation`:
  computable residual-arc enumeration, Bellman potentials, canonical maximizing option selection,
  and normalized market allocations.
* `Market.Augment.vertexIndex`, `Market.Augment.decideAllowed`, `Market.Augment.edgeAt`,
  `Market.Augment.outgoing`, `Market.Augment.Route`, `Market.Augment.route`:
  explicit vertex numbering, dense outgoing-arc tables, and deterministic witness-reconstructing
  Bellman routes.
* `Market.Augment.State`, `Market.Augment.Input`, `Market.Augment.Input.solveWithWidth`,
  `Market.Augment.Input.bits`, `Market.Augment.Input.solve`:
  dense-array bit-scaling state representation and complete integral market transshipment solver.
* `Market.residualNetwork`, `Market.pricesFromFlow`, `Market.outputFromFlow`,
  `Market.computeWithDenominator`, `Market.compute`:
  canonical dummy-normalized price extraction and full deterministic balanced-prices computation.

## Main results

* `Market.Augment.count_doublings`, `Market.Augment.schedule_cost`, `Market.Augment.run_schedule`:
  doubling count, unit-augmentation budget, and invariant preservation for binary schedules.
* `Market.Augment.feasible_applyPath`, `Market.Augment.residual_applyPath`,
  `Market.Augment.one_unit`:
  feasibility and dual-certificate preservation under tight simple unit augmentations.
* `Market.Graph.Network.computePotential_spec`, `Market.allocation_mass`,
  `Market.balanced_allocation`:
  correctness of computable Bellman potentials and balanced allocations with zero-weight rows.
* `Market.Augment.route_length`, `Market.Augment.route_dual`, `Market.Augment.route_spec`:
  length bound, Bellman-value agreement, simplicity, and tightness of deterministic routes.
* `Market.Augment.Input.solve_spec`, `Market.Augment.Input.solve_optimal`:
  primal-dual invariant and integral optimality of the bit-scaling solver.
* `Market.pricesFromFlow_eq_potential`, `Market.outputFromFlow_spec`,
  `Market.computeWithDenominator_spec`, `Market.compute_balanced`:
  exactness, mass discretization, denominator preservation, and magnitude bounds for the
  deterministic balanced-prices algorithm.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Section 4 and Appendix B
* Adapted from openai/math at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.PriceGame.MarketAugmentBits`,
  `OAI.Optimization.LinearProgramming.PriceGame.MarketAugmentUnit`,
  `OAI.Optimization.LinearProgramming.PriceGame.MarketExecutablePrices`,
  `OAI.Optimization.LinearProgramming.PriceGame.MarketAugmentRoutes`,
  `OAI.Optimization.LinearProgramming.PriceGame.MarketAugmentSolver`, and
  `OAI.Optimization.LinearProgramming.PriceGame.MarketCompute`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame

namespace Market

open scoped BigOperators

/-! ## Most-Significant-Bit Transshipment Schedules -/

namespace Augment

section Schedule

variable {m : ℕ}

/-- The expert vertices whose next digit contributes one unit, in fixed index order. -/
@[expose] def oddExperts (qty : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).filter fun i => qty i % 2 == 1

/-- Each expert appears in `oddExperts qty` once if `qty i` is odd and zero times if even. -/
theorem count_oddExperts (qty : Fin m → ℕ) (i : Fin m) :
    (oddExperts qty).count i = qty i % 2 := by
  by_cases h : qty i % 2 = 1
  · simp [oddExperts, h, List.count_filter]
  · have h0 : qty i % 2 = 0 := by
      have := Nat.mod_lt (qty i) (by decide : 0 < 2)
      omega
    have hn : i ∉ oddExperts qty := by simp [oddExperts, h]
    simp [List.count_eq_zero_of_not_mem hn, h0]

/-- `none` requests a doubling; `some i` augments the supply or demand of expert `i`. -/
@[expose] def schedule : ℕ → (Fin m → ℕ) → List (Option (Fin m))
  | 0, _ => []
  | k + 1, qty => schedule k (fun i => qty i / 2) ++ none :: (oddExperts qty).map some

/-- Exactly one doubling per binary place. -/
theorem count_doublings (k : ℕ) (qty : Fin m → ℕ) : (schedule k qty).count none = k := by
  induction k generalizing qty with
  | zero => rfl
  | succ k ih => simp [schedule, ih, List.count_eq_zero_of_not_mem]

/-- Bounds the total number of unit path augmentations separately from the doublings. -/
theorem schedule_cost (k : ℕ) (qty : Fin m → ℕ) :
    ((schedule k qty).filterMap id).length ≤ m * k := by
  induction k generalizing qty with
  | zero => simp [schedule]
  | succ k ih =>
    have hn : (oddExperts qty).length ≤ m :=
      (List.length_filter_le _ _).trans_eq List.length_finRange
    simp only [schedule, List.filterMap_append, List.filterMap_cons, id_eq, List.length_append,
      List.filterMap_map, Function.comp_def, List.filterMap_some, Nat.mul_succ]
    exact Nat.add_le_add (ih _) hn

variable {S : Type*}

/-- Interpret an explicit schedule on any state representation. -/
@[expose] def operation (double : S → S) (unit : S → Fin m → S) (s : S) : Option (Fin m) → S
  | none => double s
  | some i => unit s i

/-- Increment the supply count of expert `i` by one while leaving all other experts unchanged. -/
@[expose] def raiseAt (q : Fin m → ℕ) (i j : Fin m) : ℕ := q j + if j = i then 1 else 0

private theorem fold_units (double : S → S) (unit : S → Fin m → S) (P : S → (Fin m → ℕ) → Prop)
    (hu : ∀ s q, P s q → ∀ i, P (unit s i) (raiseAt q i))
    (s : S) (q : Fin m → ℕ) (hs : P s q) (l : List (Fin m)) :
    P ((l.map some).foldl (operation double unit) s) (fun j => q j + l.count j) := by
  induction l generalizing q s with
  | nil => simpa using hs
  | cons i l ih =>
    have h := ih _ _ (hu s q hs i)
    suffices (fun j => raiseAt q i j + l.count j) = (fun j => q j + (i :: l).count j) by
      simpa [List.foldl_cons, operation, ← this] using h
    funext j
    by_cases hij : j = i
    · subst hij
      rw [raiseAt, ite_eq_left rfl, List.count_cons_self]
      omega
    · rw [raiseAt, ite_eq_right hij, Nat.add_zero, List.count_cons_of_ne (Ne.symm hij)]

/-- Applying the schedule reaches the exact encoded balances. This statement applies in particular
when the state invariant includes integral feasibility and a residual optimality certificate. -/
theorem run_schedule (double : S → S) (unit : S → Fin m → S) (P : S → (Fin m → ℕ) → Prop)
    (initial : S) (h0 : P initial (fun _ => 0))
    (hd : ∀ s q, P s q → P (double s) (fun j => 2 * q j))
    (hu : ∀ s q, P s q → ∀ i, P (unit s i) (raiseAt q i))
    (k : ℕ) (qty : Fin m → ℕ) (hk : ∀ i, qty i < 2 ^ k) :
    P ((schedule k qty).foldl (operation double unit) initial) qty := by
  induction k generalizing qty with
  | zero =>
    have hz : qty = fun _ => 0 := funext fun i => by simpa using hk i
    simpa [schedule, hz] using h0
  | succ k ih =>
    let half (i : Fin m) := qty i / 2
    have hhalf (i : Fin m) : half i < 2 ^ k := by
      have := hk i
      rw [pow_succ] at this
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr this
    have h := hd _ _ (ih half hhalf)
    have h' := fold_units double unit P hu _ _ h (oddExperts qty)
    have recover : (fun j => 2 * half j + (oddExperts qty).count j) = qty := by
      funext j
      rw [count_oddExperts]
      dsimp [half]
      omega
    rw [recover] at h'
    simpa [schedule, List.foldl_append, operation, half] using h'

end Schedule

/-! ## Unit Augmentation Along Simple Residual Paths -/

section UnitAugmentation

open Quiver Graph Optimum

variable {E G : Type*} (n : Network E G)

/-- The two types of vertex potential in a market form one potential on the residual graph. -/
@[expose] def combine (p : E → ℚ) (q : Option G → ℚ) : Vertex n → ℚ
  | .expert e => p e
  | .opt o => q o

/-- Every residual arc obeys the dual inequality. Reverse arcs use tightness of old positive
flow. -/
theorem residual_arc {p : E → ℚ} {q : Option G → ℚ}
    (hpot : ResidualPotentials n.pos n.accepts n.c n.f p q)
    {u v : Vertex n} (a : u ⟶ v) : n.weight a ≤ combine n p q u - combine n p q v := by
  cases u <;> cases v
  · exact a.down.elim
  · rename_i e o
    obtain ⟨ok, h⟩ := a.down
    cases he : n.pos e with
    | false =>
      have hb := hpot.backward e o (h.resolve_left (by simp [he]))
      have hs : side n.pos e = -1 := by simp [side, he]
      simp only [Network.weight, combine, hs] at hb ⊢
      linarith
    | true => simpa [combine, Network.weight, side, he] using hpot.forward e o ok
  · rename_i o e
    obtain ⟨ok, h⟩ := a.down
    cases he : n.pos e with
    | false =>
      have hb := hpot.forward e o ok
      have hs : side n.pos e = -1 := by simp [side, he]
      simp only [Network.weight, combine, hs] at hb ⊢
      linarith
    | true =>
      have hb := hpot.backward e o (h.resolve_left (by simp [he]))
      have hs : side n.pos e = 1 := by simp [side, he]
      simp only [Network.weight, combine, hs] at hb ⊢
      linarith
  · exact a.down.elim

/-- An additional unit travels from a positive expert to the dummy, or from the dummy to a
negative expert. Both cases increase the expert's unsigned row total. -/
@[expose] def start (i : E) : Vertex n := if n.pos i then .expert i else .opt none

/-- The sink vertex paired with `start n i` for a unit augmentation of expert `i`. -/
@[expose] def finish (i : E) : Vertex n := if n.pos i then .opt none else .expert i

/-- The direct dummy arc between `start n i` and `finish n i` is always allowed in the residual
network. -/
theorem direct_allowed (i : E) : n.Allowed (start n i) (finish n i) := by
  cases h : n.pos i with
  | false =>
    have hne : ¬ (n.pos i = true) := by simp [h]
    simp only [start, finish, ite_eq_right hne]
    exact ⟨True.intro, Or.inl h⟩
  | true =>
    simp only [start, finish, ite_eq_left h]
    exact ⟨True.intro, Or.inl h⟩

/-- The direct residual arc from `start n i` to `finish n i` via the dummy option. -/
@[expose] def direct (i : E) : start n i ⟶ finish n i :=
  ⟨direct_allowed n i⟩

section Decidable

variable [DecidableEq E] [DecidableEq G]

private theorem tight_changed_arc {u v : Vertex n} (a : u ⟶ v) (q : Vertex n → ℚ)
    (tight : n.weight a = q u - q v) (e : E) (o : Option G) (h : 0 < n.edgeUnits a e o) :
    side n.pos e * (q (.expert e) - q (.opt o)) = bid n.c e o := by
  cases u <;> cases v
  · exact a.down.elim
  · rename_i j i
    by_cases heq : e = j ∧ o = i
    · rcases heq with ⟨rfl, rfl⟩
      cases he : n.pos e <;>
        simp_all [Network.weight, Network.edgeUnits, Network.signedUnit, side]
    · simp [Network.edgeUnits, heq] at h
  · rename_i i j
    by_cases heq : e = j ∧ o = i
    · rcases heq with ⟨rfl, rfl⟩
      cases he : n.pos e <;>
        simp_all [Network.weight, Network.edgeUnits, Network.signedUnit, side]
    · simp [Network.edgeUnits, heq] at h
  · exact a.down.elim

private theorem tight_changed_path (q : Vertex n → ℚ)
    (hq : ∀ {u v : Vertex n} (a : u ⟶ v), n.weight a ≤ q u - q v)
    {s t : Vertex n} (path : Path s t) (tight : path.addWeight n.weight = q s - q t)
    (e : E) (o : Option G) (hg : 0 < n.change path e o) :
    side n.pos e * (q (.expert e) - q (.opt o)) = bid n.c e o := by
  induction path with
  | nil => simp at hg
  | @cons v z p a ih =>
    have hp := path_le_drop n.weight hq p
    have ha := hq a
    rw [Path.addWeight_cons] at tight
    have eqp : p.addWeight n.weight = q s - q v := by linarith
    have eqa : n.weight a = q v - q z := by linarith
    by_cases hprev : 0 < n.change p e o
    · exact ih eqp hprev
    · rw [Network.change_cons] at hg
      exact tight_changed_arc n a q eqa e o (by omega)

/-- Natural-number flow after adding a path's signed integer increments. -/
@[expose] def applyPath {s t : Vertex n} (p : Path s t) (e : E) (o : Option G) : ℕ :=
  ((n.f e o : ℤ) + n.change p e o).toNat

/-- Casting `applyPath n p e o` to `ℤ` recovers `n.f e o + n.change p e o` for a simple path. -/
theorem applyPath_cast {s t : Vertex n} (p : Path s t) (simple : p.vertices.Nodup)
    (e : E) (o : Option G) : (applyPath n p e o : ℤ) = n.f e o + n.change p e o :=
  Int.toNat_of_nonneg (n.capacity_of_nodup p (simple.sublist p.vertices.dropLast_sublist) e o)

/-- Positive flow after a tight unit augmentation is tight for the new residual dual. -/
theorem residual_applyPath [Fintype E] [Fintype G] {qty : E → ℕ}
    (f : Optimum.Feasible n.pos qty n.accepts n.f) (q : Vertex n → ℚ)
    (hq : ∀ {u v : Vertex n} (a : u ⟶ v), n.weight a ≤ q u - q v)
    {s t : Vertex n} (p : Path s t) (simple : p.vertices.Nodup)
    (tight : p.addWeight n.weight = q s - q t) :
    ResidualPotentials n.pos n.accepts n.c (applyPath n p)
      (fun e => q (.expert e)) (fun o => q (.opt o)) := by
  have orig := n.residual_of_inequalities q (n.supports_of_feasible f) hq
  refine ⟨orig.forward, fun e o hp => ?_⟩
  by_cases h : 0 < n.f e o
  · exact orig.backward e o h
  · have hx := applyPath_cast n p simple e o
    exact (tight_changed_path n q hq p tight e o (by omega)).le

omit [DecidableEq G] in
private theorem expert_endpoints (i e : E) :
    n.eMark e (start n i) - n.eMark e (finish n i) = if e = i then 1 else 0 := by
  by_cases h : e = i
  · subst e
    cases hi : n.pos i <;> simp [start, finish, hi, Network.eMark, Network.signedUnit]
  · cases hi : n.pos i <;> simp [start, finish, hi, Network.eMark, h, Ne.symm h]

omit [DecidableEq E] in
private theorem option_endpoints (i : E) (j : G) :
    n.oMark (some j) (finish n i) - n.oMark (some j) (start n i) = 0 := by
  cases hi : n.pos i <;> simp [start, finish, hi, Network.oMark]

/-- Exact balances of a simple unit augmentation, including preservation of all real-good
columns and of every unavailable arc. -/
theorem feasible_applyPath [Fintype E] [Fintype G] {qty : E → ℕ}
    (f : Optimum.Feasible n.pos qty n.accepts n.f) (i : E)
    (p : Path (start n i) (finish n i)) (simple : p.vertices.Nodup) :
    Optimum.Feasible n.pos (fun e => qty e + if e = i then 1 else 0) n.accepts (applyPath n p) := by
  constructor
  · intro e
    have hrow : ∑ o, (n.f e o : ℤ) = (qty e : ℤ) := by exact_mod_cast f.row e
    have h : ∑ o, (applyPath n p e o : ℤ) = (qty e : ℤ) + if e = i then 1 else 0 := by
      simp_rw [applyPath_cast n p simple]
      rw [Finset.sum_add_distrib, hrow, n.row_change, expert_endpoints]
    by_cases hi : e = i
    · simp only [ite_eq_left hi] at h ⊢
      exact_mod_cast h
    · simp only [ite_eq_right hi, add_zero] at h ⊢
      exact_mod_cast h
  · intro e j hj
    have h := applyPath_cast n p simple e (some j)
    rw [f.unavailable e j hj, n.change_forbidden p e (some j) hj] at h
    omega
  · intro j
    have ec (e : E) : (applyPath n p e (some j) : ℚ) = (n.f e (some j) : ℚ) +
        (n.change p e (some j) : ℚ) := by exact_mod_cast applyPath_cast n p simple e (some j)
    change ∑ e, side n.pos e * (applyPath n p e (some j) : ℚ) = 0
    simp_rw [ec, mul_add]
    rw [Finset.sum_add_distrib,
      show ∑ e, side n.pos e * (n.f e (some j) : ℚ) = 0 from f.good j,
      zero_add, n.option_change, option_endpoints]

/-- For each next binary unit in a particular row, a maximum-weight simple residual path
preserves integral feasibility and carries its own certificate of optimality. -/
theorem one_unit [Fintype E] [Fintype G] {qty : E → ℕ} (i : E)
    (f : Optimum.Feasible n.pos qty n.accepts n.f) (qE : E → ℚ) (qO : Option G → ℚ)
    (dual : ResidualPotentials n.pos n.accepts n.c n.f qE qO) :
    ∃ (p : Path (start n i) (finish n i)) (q : Vertex n → ℚ),
      p.vertices.Nodup ∧
      (∀ z : Path (start n i) (finish n i), z.addWeight n.weight ≤ p.addWeight n.weight) ∧
      Optimum.Feasible n.pos (fun e => qty e + if e = i then 1 else 0) n.accepts
        (applyPath n p) ∧
      ResidualPotentials n.pos n.accepts n.c (applyPath n p)
        (fun e => q (.expert e)) (fun o => q (.opt o)) := by
  classical
  let ref := (direct n i).toPath
  let π := combine n qE qO
  let q := targetedPotential n.weight π ref
  obtain ⟨hq, p, simple, tight⟩ := targeted_path n.weight π (residual_arc n dual) ref
  exact ⟨p, q, simple, optimal_of_tight n.weight hq p tight,
    feasible_applyPath n f i p simple, residual_applyPath n f q hq p simple tight⟩

end Decidable

end UnitAugmentation

end Augment

/-! ## Computable Bellman Potentials and Zero-Weight-Safe Allocations -/

section ExecutablePrices

open Quiver Graph

section NetworkPotentials

variable {E G : Type*}

/-- Decidability of residual-arc membership when real-good acceptance is decidable. -/
@[expose, instance_reducible] def Graph.Network.decideAllowed (n : Network E G)
    (dec : ∀ e i, Decidable (n.accepts e i)) : (a b : Vertex n) → Decidable (n.Allowed a b)
  | .expert e, .opt none =>
      @instDecidableAnd _ _ (isTrue True.intro)
        (@instDecidableOr _ _ (inferInstanceAs (Decidable (n.pos e = true)))
          (inferInstanceAs (Decidable (0 < n.f e none))))
  | .expert e, .opt (some i) =>
      @instDecidableAnd _ _ (dec e i)
        (@instDecidableOr _ _ (inferInstanceAs (Decidable (n.pos e = true)))
          (inferInstanceAs (Decidable (0 < n.f e (some i)))))
  | .opt none, .expert e =>
      @instDecidableAnd _ _ (isTrue True.intro)
        (@instDecidableOr _ _ (inferInstanceAs (Decidable (n.pos e = false)))
          (inferInstanceAs (Decidable (0 < n.f e none))))
  | .opt (some i), .expert e =>
      @instDecidableAnd _ _ (dec e i)
        (@instDecidableOr _ _ (inferInstanceAs (Decidable (n.pos e = false)))
          (inferInstanceAs (Decidable (0 < n.f e (some i)))))
  | .expert _, .expert _ => isFalse id
  | .opt _, .opt _ => isFalse id

/-- Effective enumeration of residual arcs when availability is decidable. -/
@[expose, instance_reducible] def Graph.Network.enumEdges (n : Network E G)
    (dec : ∀ e i, Decidable (n.accepts e i)) (a b : Vertex n) : Fintype (a ⟶ b) :=
  @PLift.fintypeProp (n.Allowed a b) (n.decideAllowed dec a b)

/-- Computable Bellman potentials on the market's residual graph. -/
@[expose] def Graph.Network.computePotential [Fintype E] [Fintype G] (n : Network E G)
    (dec : ∀ e i, Decidable (n.accepts e i)) : Vertex n → ℚ :=
  @Potentials.potential (Vertex n) _ n.weight _ (n.enumEdges dec) 0

/-- Computable Bellman potentials satisfy the residual potential inequalities for an optimal
integral market flow. -/
theorem Graph.Network.computePotential_spec [Fintype E] [Fintype G] (n : Network E G)
    (dec : ∀ e i, Decidable (n.accepts e i))
    {qty : E → ℕ} (hf : Optimum.Feasible n.pos qty n.accepts n.f)
    (hmax : ∀ f', Optimum.Feasible n.pos qty n.accepts f' →
      Optimum.value n.c f' ≤ Optimum.value n.c n.f) :
    ResidualPotentials n.pos n.accepts n.c n.f (fun e => n.computePotential dec (.expert e))
      (fun o => n.computePotential dec (.opt o)) := by
  let _ : ∀ a b : Vertex n, Fintype (a ⟶ b) := n.enumEdges dec
  exact n.residual_of_inequalities _ (n.supports_of_feasible hf) fun t =>
    Potentials.arc_le_potential_sub n.weight 0 (n.simple_circuits_of_optimal hf hmax) t

end NetworkPotentials

/-- Enumerate the outside option followed by the eligible goods. -/
@[expose] def options {g : ℕ} (available : Fin g → Bool) : List (Option (Fin g)) :=
  none :: ((List.finRange g).filter available).map some

/-- An option belongs to `options available` iff it is `none` or an available real good. -/
theorem mem_options {g : ℕ} (available : Fin g → Bool) (o : Option (Fin g)) :
    o ∈ options available ↔ o.elim True (fun i => available i = true) := by
  cases o <;> simp [options, List.mem_finRange]

/-- First maximizing option in the canonical enumeration; also works for an empty good set. -/
@[expose] def best {g : ℕ} (available : Fin g → Bool) (u : Option (Fin g) → ℚ) : Option (Fin g) :=
  ((options available).argmax u).getD none

/-- `best available u` belongs to `(options available).argmax u`. -/
theorem best_mem_argmax {g : ℕ} (available : Fin g → Bool) (u : Option (Fin g) → ℚ) :
    best available u ∈ (options available).argmax u := by
  cases h : (options available).argmax u with
  | none =>
    have he := List.argmax_eq_none.mp h
    simp [options] at he
  | some i => simp [best, h]

/-- `best available u` is always eligible (either the dummy option or an available good). -/
theorem best_eligible {g : ℕ} (available : Fin g → Bool) (u : Option (Fin g) → ℚ) :
    (best available u).elim True (fun i => available i = true) :=
  (mem_options _ _).mp (List.argmax_mem (best_mem_argmax _ _))

/-- `best available u` achieves the maximum of `u` over all eligible options. -/
theorem best_maximizes {g : ℕ} (available : Fin g → Bool) (u : Option (Fin g) → ℚ)
    (o : Option (Fin g)) (ha : o.elim True (fun i => available i = true)) :
    u o ≤ u (best available u) :=
  List.le_of_mem_argmax ((mem_options _ _).mpr ha) (best_mem_argmax _ _)

/-- Zero-weight rows still choose a maximizing option and thus have unit total.
Positive rows divide the integral flow by their common scaled supply. -/
@[expose] def allocation {e g : ℕ} (pos : Fin e → Bool) (available : Fin e → Fin g → Bool)
    (c : Fin e → Fin g → ℚ) (y : Fin g → ℚ) (qty : Fin e → ℕ)
    (flow : Fin e → Option (Fin g) → ℕ) (k : Fin e) (o : Option (Fin g)) : ℚ :=
  if qty k = 0 then
    if o = best (available k) (score pos c y k) then 1 else 0
  else fraction flow qty k o

/-- Every entry of `allocation` is nonnegative. -/
theorem allocation_nonnegative {e g : ℕ} (pos : Fin e → Bool)
    (available : Fin e → Fin g → Bool) (c : Fin e → Fin g → ℚ) (y : Fin g → ℚ)
    (qty : Fin e → ℕ) (flow : Fin e → Option (Fin g) → ℕ) (k : Fin e) (o : Option (Fin g)) :
    0 ≤ allocation pos available c y qty flow k o := by
  unfold allocation
  split
  · split <;> norm_num
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Multiplying `allocation` by an expert's weight `L k` recovers the scaled integral flow
`(flow k o : ℚ) / Q`, including for zero-weight experts. -/
theorem allocation_mass {e g : ℕ} (pos : Fin e → Bool)
    (available : Fin e → Fin g → Bool) (c : Fin e → Fin g → ℚ) (y : Fin g → ℚ)
    {qty : Fin e → ℕ} {flow : Fin e → Option (Fin g) → ℕ}
    (hf : Optimum.Feasible pos qty (fun k i => available k i = true) flow)
    (L : Fin e → ℚ) {Q : ℕ} (hQ : 0 < Q) (hsize : ∀ k, (qty k : ℚ) = (Q : ℚ) * L k)
    (k : Fin e) (o : Option (Fin g)) :
    L k * allocation pos available c y qty flow k o = (flow k o : ℚ) / (Q : ℚ) := by
  by_cases hzero : qty k = 0
  · have hrow : flow k o = 0 := Nat.le_zero.mp (hzero ▸ hf.entry_le k o)
    have hn : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    have hL : L k = 0 := by
      have he := hsize k
      rw [hzero, Nat.cast_zero, eq_comm, mul_eq_zero] at he
      exact he.resolve_left hn
    simp [hL, hrow]
  · simp only [allocation, ite_eq_right hzero, fraction]
    have hr : (qty k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hzero
    have hq : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    field_simp
    rw [hsize]
    ring

/-- Extracting prices from residual potentials and normalizing integral flows via `allocation`
produces a `Balanced` market outcome, including for zero-weight experts. -/
theorem balanced_allocation {e g : ℕ} (pos : Fin e → Bool) (L : Fin e → ℚ)
    (available : Fin e → Fin g → Bool) (c : Fin e → Fin g → ℚ)
    {qty : Fin e → ℕ} {flow : Fin e → Option (Fin g) → ℕ} (P : Fin e → ℚ)
    (π : Option (Fin g) → ℚ) {Q : ℕ} (hQ : 0 < Q)
    (hs : ∀ k, (qty k : ℚ) = (Q : ℚ) * L k)
    (hf : Optimum.Feasible pos qty (fun k i => available k i = true) flow)
    (hp : ResidualPotentials pos (fun k i => available k i = true) c flow P π) :
    Balanced pos L (fun k i => available k i = true) c (price π)
      (allocation pos available c (price π) qty flow) := by
  have hu (k : Fin e) (o : Option (Fin g)) (hpos : 0 < fraction flow qty k o) :
      0 < flow k o := by
    by_contra hz
    have hzero : flow k o = 0 := by omega
    simp [fraction, hzero] at hpos
  have hvalid (k : Fin e) (o : Option (Fin g)) (hh : 0 < flow k o) :
      eligible (fun k i => available k i = true) k o := by
    cases o with
    | none => exact True.intro
    | some i =>
      by_contra he
      exact hh.ne' (hf.unavailable _ _ he)
  have cond (k : Fin e) (o : Option (Fin g)) :
      eligible (fun k i => available k i = true) k o ↔
        o.elim True (fun i => available k i = true) := by
    cases o <;> rfl
  have hzero_eq (k : Fin e) (o : Option (Fin g)) (hz : qty k = 0)
      (ho : 0 < allocation pos available c (price π) qty flow k o) :
      o = best (available k) (score pos c (price π) k) := by
    by_contra hne
    simp [allocation, hz, hne] at ho
  refine ⟨fun k o => allocation_nonnegative pos available c (price π) qty flow k o,
    ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hz : qty k = 0
    · simp [allocation, hz]
    · simp only [allocation, ite_eq_right hz, fraction, ← Finset.sum_div, ← Nat.cast_sum, hf.row]
      exact div_self (Nat.cast_ne_zero.mpr hz)
  · intro k o ho
    by_cases hz : qty k = 0
    · rw [hzero_eq k o hz ho]
      exact (cond _ _).mpr (best_eligible ..)
    · simp only [allocation, ite_eq_right hz] at ho
      exact hvalid _ _ (hu _ _ ho)
  · intro k o ho o' ha ha'
    by_cases hz : qty k = 0
    · rw [hzero_eq k o hz ho]
      exact best_maximizes _ _ _ ((cond _ _).mp ha')
    · simp only [allocation, ite_eq_right hz] at ho
      rw [score_eq_of_used hp k o ha (hu _ _ ho)]
      exact score_le_of_residual hp k o' ha'
  · intro i
    calc
      _ = ∑ k, (side pos k * (flow k (some i) : ℚ)) / (Q : ℚ) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_right_comm, allocation_mass pos available c (price π) hf L hQ hs]
        ring
      _ = 0 := by
        rw [← Finset.sum_div,
          show ∑ k, side pos k * (flow k (some i) : ℚ) = 0 from hf.good i, zero_div]

end ExecutablePrices

/-! ## Deterministic Shortest Maximizing Routes -/

namespace Augment

section DeterministicRoutes

open Quiver Graph Potentials

variable {m g : ℕ} (n : Network (Fin m) (Fin g))

/-- Experts come first, then the dummy option and the real goods. -/
@[expose] def vertexIndex : Vertex n ≃ Fin (m + (g + 1)) :=
  let sum : Vertex n ≃ Fin m ⊕ Option (Fin g) :=
    { toFun := fun v => match v with | .expert e => .inl e | .opt o => .inr o
      invFun := fun v => match v with | .inl e => .expert e | .inr o => .opt o
      left_inv := fun v => match v with | .expert _ => rfl | .opt _ => rfl
      right_inv := fun v => match v with | .inl _ => rfl | .inr _ => rfl }
  sum.trans ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv g).symm).trans finSumFinEquiv)

/-- Decidability of residual-arc membership on an indexed market network. -/
@[expose, instance_reducible] def decideAllowed (dec : ∀ e i, Decidable (n.accepts e i))
    (a b : Vertex n) : Decidable (n.Allowed a b) :=
  n.decideAllowed dec a b

/-- The optional arc in the residual network's dense adjacency representation. -/
@[expose] def edgeAt (dec : ∀ e i, Decidable (n.accepts e i)) (u v : Vertex n) :
    Option (u ⟶ v) :=
  @dite _ (n.Allowed u v) (decideAllowed n dec u v) (fun h => some ⟨h⟩) (fun _ => none)

/-- When a residual arc exists from `u` to `v`, `edgeAt` returns `some h`. -/
theorem edgeAt_eq (dec : ∀ e i, Decidable (n.accepts e i)) {u v : Vertex n} (h : u ⟶ v) :
    edgeAt n dec u v = some h := by
  rcases h with ⟨h⟩
  rw [edgeAt, dite_eq_left h]

/-- Materialize the outgoing lists once, in the fixed vertex order. -/
@[expose] def outgoing (dec : ∀ e i, Decidable (n.accepts e i)) :
    (u : Vertex n) → List (Σ v, u ⟶ v) :=
  let rows := Cost.prepareDense (vertexIndex n) (edgeAt n dec)
  Cost.outgoing (vertexIndex n) rows

/-- Every residual arc from `u` to `v` appears in `outgoing n dec u`. -/
theorem mem_outgoing (dec : ∀ e i, Decidable (n.accepts e i)) {u v : Vertex n} (h : u ⟶ v) :
    (⟨v, h⟩ : Σ z, u ⟶ z) ∈ outgoing n dec u :=
  Cost.dense_complete (vertexIndex n) (edgeAt n dec) h (edgeAt_eq n dec h)

/-- Each vertex's materialized outgoing-arc list has length at most `m + (g + 1)`. -/
theorem outgoing_length (dec : ∀ e i, Decidable (n.accepts e i)) (u : Vertex n) :
    (outgoing n dec u).length ≤ m + (g + 1) := by
  simpa [outgoing, Cost.prepareDense] using
    Cost.denseRow_length_le (vertexIndex n) (edgeAt n dec) u

/-- Output of one Bellman table with witness and all potential coordinates. -/
structure Route (i : Fin m) where
  /-- Terminal vertex reached by the witness path. -/
  last : Vertex n
  /-- Witness walk from `start n i` to `last`. -/
  path : Path (start n i) last
  /-- Tabulated Bellman potential at every vertex. -/
  dual : Vertex n → ℚ

/-- Compute one Bellman table, sharing it between witness reconstruction and dual lookup. -/
@[expose] def route (dec : ∀ e i, Decidable (n.accepts e i)) (π : Vertex n → ℚ) (i : Fin m) :
    Route n i :=
  let r := targetReward n.weight π (direct n i).toPath
  let rows := Cost.prepareDense (vertexIndex n) (edgeAt n dec)
  let layer := plans (vertexIndex n) n.weight r (Cost.outgoing (vertexIndex n) rows)
    (m + (g + 1) - 1)
  let read (v : Vertex n) : Plan n.weight r v := Layer.lookup (vertexIndex n) layer v
  let p := read (start n i)
  ⟨p.finish, p.path, fun v => (read v).total⟩

/-- The witness path returned by `route` has at most `m + (g + 1) - 1` arcs. -/
theorem route_length (dec : ∀ e i, Decidable (n.accepts e i)) (π : Vertex n → ℚ) (i : Fin m) :
    (route n dec π i).path.length ≤ m + (g + 1) - 1 := by
  let r := targetReward n.weight π (direct n i).toPath
  let K := m + (g + 1) - 1
  let L := plans (vertexIndex n) n.weight r (outgoing n dec) K
  let z : Plan n.weight r (start n i) := Layer.lookup (vertexIndex n) L (start n i)
  change z.path.length ≤ K
  rw [← z.steps_spec]
  exact plans_steps_le _ _ _ _ _ _

/-- The tabulated dual value at every vertex agrees with the Bellman potential used in the
proof. -/
theorem route_dual (dec : ∀ e i, Decidable (n.accepts e i)) (π : Vertex n → ℚ)
    (i : Fin m) (v : Vertex n) :
    (route n dec π i).dual v = targetedPotential n.weight π (direct n i).toPath v := by
  have hcard : Fintype.card (Vertex n) = m + (g + 1) := by
    simpa using Fintype.card_congr (vertexIndex n)
  simpa [route, targetedPotential, potential, hcard, outgoing] using
    plans_total_eq_value (vertexIndex n) n.weight (targetReward n.weight π (direct n i).toPath)
      (outgoing n dec) (mem_outgoing n dec) (m + (g + 1) - 1) v

/-- For any feasible starting potential `π`, `route` returns a simple tight augmenting path
from `start n i` to `finish n i` together with a feasible updated potential. -/
theorem route_spec (dec : ∀ e i, Decidable (n.accepts e i)) (π : Vertex n → ℚ)
    (hπ : ∀ {u v : Vertex n} (a : u ⟶ v), n.weight a ≤ π u - π v) (i : Fin m) :
    let z := route n dec π i
    z.last = finish n i ∧ z.path.vertices.Nodup ∧
      (∀ {u v : Vertex n} (a : u ⟶ v), n.weight a ≤ z.dual u - z.dual v) ∧
      z.path.addWeight n.weight = z.dual (start n i) - z.dual (finish n i) := by
  let ref := (direct n i).toPath
  let r := targetReward n.weight π ref
  let L := plans (vertexIndex n) n.weight r (outgoing n dec) (m + (g + 1) - 1)
  let read (v : Vertex n) : Plan n.weight r v := Layer.lookup (vertexIndex n) L v
  let plan := read (start n i)
  change plan.finish = finish n i ∧ plan.path.vertices.Nodup ∧ _ ∧ _
  have hc : NonpositiveSimpleCircuits n.weight := nonpositive_of_potential n.weight hπ
  have htotal (v : Vertex n) : (read v).total = targetedPotential n.weight π ref v :=
    route_dual n dec π i v
  have hp : targetedPotential n.weight π ref (start n i) =
      plan.path.addWeight n.weight + r plan.finish :=
    (htotal (start n i)).symm.trans plan.total_spec
  obtain ⟨ended, tight⟩ := target_attainment n.weight π hπ ref plan.path hp
  refine ⟨ended, plans_simple _ _ _ _ (mem_outgoing n dec) hc _ _, ?_, ?_⟩
  · intro u v a
    change n.weight a ≤ (read u).total - (read v).total
    rw [htotal, htotal]
    exact arc_le_potential_sub n.weight r hc a
  · change plan.path.addWeight n.weight = (read (start n i)).total - (read (finish n i)).total
    rw [htotal, htotal]
    exact tight

end DeterministicRoutes

/-! ## Executable Bit-Scaling Integral Transshipment Solver -/

section BitScalingSolver

open Quiver Graph

/-- The implementation stores every row and both potential vectors in dense arrays. -/
structure State (m g : ℕ) where
  /-- Dense matrix of integral flows for each expert and option (dummy first, then goods). -/
  mass : Vector (Vector ℕ (g + 1)) m
  /-- Dual potentials at expert vertices. -/
  expert : Vector ℚ m
  /-- Dual potentials at option vertices (dummy first, then goods). -/
  option : Vector ℚ (g + 1)

variable {m g : ℕ}

namespace State

/-- Read the integral flow on expert `i` and option `o` from a dense `State`. -/
@[expose] def flow (s : State m g) (i : Fin m) (o : Option (Fin g)) : ℕ :=
  s.mass[i.val][((finSuccEquiv g).symm o).val]

/-- Read the dual potential of expert `i` from a dense `State`. -/
@[expose] def pe (s : State m g) (i : Fin m) : ℚ := s.expert[i.val]

/-- Read the dual potential of option `o` from a dense `State`. -/
@[expose] def po (s : State m g) (o : Option (Fin g)) : ℚ :=
  s.option[((finSuccEquiv g).symm o).val]

/-- Pack flow and dual-potential functions into a dense `State`. -/
@[expose] def pack (f : Fin m → Option (Fin g) → ℕ) (p : Fin m → ℚ)
    (q : Option (Fin g) → ℚ) : State m g :=
  ⟨Vector.ofFn fun e => Vector.ofFn fun o => f e (finSuccEquiv g o),
    Vector.ofFn p, Vector.ofFn fun o => q (finSuccEquiv g o)⟩

/-- Reading flows from a packed state recovers the input flow function. -/
@[simp, scoped grind =]
theorem flow_pack (f : Fin m → Option (Fin g) → ℕ) (p : Fin m → ℚ)
    (q : Option (Fin g) → ℚ) : (pack f p q).flow = f := by
  funext e o
  simp [pack, flow]

/-- Reading expert potentials from a packed state recovers the input expert potential function. -/
@[simp, scoped grind =]
theorem pe_pack (f : Fin m → Option (Fin g) → ℕ) (p : Fin m → ℚ)
    (q : Option (Fin g) → ℚ) : (pack f p q).pe = p := by
  funext e
  simp [pack, pe]

/-- Reading option potentials from a packed state recovers the input option potential function. -/
@[simp, scoped grind =]
theorem po_pack (f : Fin m → Option (Fin g) → ℕ) (p : Fin m → ℚ)
    (q : Option (Fin g) → ℚ) : (pack f p q).po = q := by
  funext o
  simp [pack, po]

end State

/-- Finite indexed expert markets carry a decidable good list and rational arc weights. -/
structure Input (m g : ℕ) where
  /-- Sign orientation of each expert (`true` for `+1`, `false` for `-1`). -/
  positive : Fin m → Bool
  /-- Boolean availability matrix of real expert–good arcs. -/
  available : Fin m → Fin g → Bool
  /-- Rational bids of each expert on each real good. -/
  intercept : Fin m → Fin g → ℚ

namespace Input

variable (I : Input m g)

/-- Propositional availability predicate induced by `I.available`. -/
@[expose] def accepts (e : Fin m) (i : Fin g) : Prop := I.available e i = true

/-- `I.accepts e i` is decidable from the Boolean matrix `I.available`. -/
instance (e : Fin m) (i : Fin g) : Decidable (I.accepts e i) :=
  inferInstanceAs (Decidable (I.available e i = true))

/-- Residual market network induced by `I` and the current flow in `s`. -/
@[expose] def network (s : State m g) : Network (Fin m) (Fin g) :=
  ⟨I.positive, I.accepts, I.intercept, s.flow⟩

/-- Decidability of real-good acceptance on `I.network s`. -/
@[expose, instance_reducible] def decideAcceptance (s : State m g) (e : Fin m) (j : Fin g) :
    Decidable ((I.network s).accepts e j) :=
  inferInstanceAs (Decidable (I.accepts e j))

/-- Initial zero-flow state paired with a feasible dual potential from `OptimumDual.costBound`. -/
@[expose] def initial : State m g :=
  let M := OptimumDual.costBound I.intercept
  State.pack (fun _ _ => 0) (fun e => side I.positive e * M) (fun _ => 0)

/-- Double every integral flow entry while keeping the dual potentials unchanged. -/
@[expose] def double (s : State m g) : State m g :=
  State.pack (fun e o => 2 * s.flow e o) s.pe s.po

/-- Use the selected simple path to update the integer flow and retain all the Bellman
potentials. -/
@[expose] def unit (s : State m g) (i : Fin m) : State m g :=
  let n := I.network s
  let z := route n (I.decideAcceptance s) (combine n s.pe s.po) i
  State.pack (applyPath n z.path) (fun e => z.dual (.expert e)) (fun o => z.dual (.opt o))

/-- Primal-dual solver invariant: the stored flow is integrally feasible for `qty` and the stored
potentials satisfy all residual-arc inequalities. -/
structure Invariant (s : State m g) (qty : Fin m → ℕ) : Prop where
  /-- The stored flow is integrally feasible for supplies `qty`. -/
  feasible : Optimum.Feasible I.positive qty I.accepts s.flow
  /-- The stored potentials form a valid residual dual certificate for `s.flow`. -/
  residual : ResidualPotentials I.positive I.accepts I.intercept s.flow s.pe s.po

/-- The initial zero-flow state satisfies the primal-dual invariant at zero supplies. -/
theorem initial_spec : I.Invariant I.initial (fun _ => 0) := by
  constructor <;> simp only [initial, State.flow_pack, State.pe_pack, State.po_pack]
  · exact OptimumDual.zero_feasible _ _
  · exact OptimumDual.zero_residual _ _ _

/-- Doubling all flows preserves the primal-dual invariant while doubling every supply. -/
theorem double_spec {s : State m g} {qty : Fin m → ℕ} (hs : I.Invariant s qty) :
    I.Invariant (double s) (fun e => 2 * qty e) := by
  constructor <;> simp only [double, State.flow_pack, State.pe_pack, State.po_pack]
  · exact OptimumDual.double_feasible hs.feasible
  · exact OptimumDual.double_residual hs.residual

/-- A single unit augmentation preserves the primal-dual invariant while incrementing expert
`i`'s supply by one. -/
theorem unit_spec {s : State m g} {qty : Fin m → ℕ} (hs : I.Invariant s qty) (i : Fin m) :
    I.Invariant (I.unit s i) (raiseAt qty i) := by
  let n := I.network s
  let dec := I.decideAcceptance s
  let π := combine n s.pe s.po
  let z := route n dec π i
  have hpot : ResidualPotentials n.pos n.accepts n.c n.f s.pe s.po := hs.residual
  have hf : Optimum.Feasible n.pos qty n.accepts n.f := hs.feasible
  obtain ⟨ended, simple, bounds, tight⟩ := route_spec n dec π (residual_arc n hpot) i
  change z.last = finish n i at ended
  change z.path.vertices.Nodup at simple
  have fnew : Optimum.Feasible n.pos (raiseAt qty i) n.accepts (applyPath n z.path) := by
    have step {u : Vertex n} (p : Path (start n i) u) (endpt : u = finish n i)
        (hp : p.vertices.Nodup) :
        Optimum.Feasible n.pos (raiseAt qty i) n.accepts (applyPath n p) := by
      subst u
      exact feasible_applyPath n hf i p hp
    exact step z.path ended simple
  have eqLast : z.path.addWeight n.weight = z.dual (start n i) - z.dual z.last := by
    rw [congrArg z.dual ended]
    exact tight
  have dnew := residual_applyPath n hf z.dual bounds z.path simple eqLast
  constructor
  · simpa only [unit, State.flow_pack, z, π, dec, n, network] using fnew
  · simpa only [unit, State.flow_pack, State.pe_pack, State.po_pack, z, π, dec, n, network]
      using dnew

/-- Most-significant-first bit scaling, with one Bellman pass per nonzero expert digit. -/
@[expose] def solveWithWidth (k : ℕ) (qty : Fin m → ℕ) : State m g :=
  (schedule k qty).foldl (operation double I.unit) I.initial

/-- Running `solveWithWidth k qty` satisfies the primal-dual invariant whenever every supply is
strictly less than `2 ^ k`. -/
theorem solveWithWidth_spec (k : ℕ) (qty : Fin m → ℕ) (hb : ∀ i, qty i < 2 ^ k) :
    I.Invariant (I.solveWithWidth k qty) qty :=
  run_schedule double I.unit I.Invariant I.initial I.initial_spec
    (fun _ _ h => I.double_spec h) (fun _ _ h => I.unit_spec h) k qty hb

/-- Maximum binary bit-width across all expert supplies. -/
@[expose] def bits (qty : Fin m → ℕ) : ℕ := Finset.univ.sup fun e => (qty e).size

/-- Bit-scaling integral transshipment solver using the exact supply bit-width `bits qty`. -/
@[expose] def solve (qty : Fin m → ℕ) : State m g := I.solveWithWidth (bits qty) qty

/-- The state returned by `I.solve qty` satisfies the primal-dual invariant for `qty`. -/
theorem solve_spec (qty : Fin m → ℕ) : I.Invariant (I.solve qty) qty := by
  apply I.solveWithWidth_spec
  intro e
  apply Nat.size_le.mp
  exact Finset.le_sup (s := Finset.univ) (f := fun j : Fin m => (qty j).size) (Finset.mem_univ e)

/-- The flow returned by `I.solve qty` achieves maximum total weight among all integrally
feasible flows for `qty`. -/
theorem solve_optimal (qty : Fin m → ℕ) (f : Fin m → Option (Fin g) → ℕ)
    (hf : Optimum.Feasible I.positive qty I.accepts f) :
    Optimum.value I.intercept f ≤ Optimum.value I.intercept (I.solve qty).flow :=
  OptimumDual.optimal_of_residual (I.solve_spec qty).feasible (I.solve_spec qty).residual f hf

end Input

end BitScalingSolver

end Augment

/-! ## Deterministic Balanced Prices by Binary-Scaled Transshipment -/

section Compute

open Quiver Graph

/-- Public residual network of the final canonical price computation. -/
abbrev residualNetwork {e g : ℕ} (pos : Fin e → Bool) (available : Fin e → Fin g → Bool)
    (c : Fin e → Fin g → ℚ) (flow : Fin e → Option (Fin g) → ℕ) : Network (Fin e) (Fin g) :=
  ⟨pos, fun k i => available k i = true, c, flow⟩

/-- Build each residual adjacency row and every Bellman value once, then use the materialized
vector to normalize the terminal-zero Bellman potentials by the dummy option. -/
@[expose] def pricesFromFlow {e g : ℕ} (pos : Fin e → Bool) (available : Fin e → Fin g → Bool)
    (c : Fin e → Fin g → ℚ) (flow : Fin e → Option (Fin g) → ℕ) : Fin g → ℚ :=
  let n := residualNetwork pos available c flow
  let dec (k : Fin e) (i : Fin g) : Decidable (n.accepts k i) :=
    inferInstanceAs (Decidable (available k i = true))
  let idx := Augment.vertexIndex n
  let rows := Potentials.Cost.prepare idx (Augment.outgoing n dec)
  let values := Potentials.Cost.computedPotential idx n.weight 0 rows
  price fun o => Potentials.Cost.read idx values (.opt o)

/-- Normalize the terminal-zero Bellman potential by the dummy option. -/
theorem pricesFromFlow_eq_potential {e g : ℕ} (pos : Fin e → Bool)
    (available : Fin e → Fin g → Bool) (c : Fin e → Fin g → ℚ)
    (flow : Fin e → Option (Fin g) → ℕ) (i : Fin g) :
    let n := residualNetwork pos available c flow
    let d (k : Fin e) (j : Fin g) : Decidable (n.accepts k j) :=
      inferInstanceAs (Decidable (available k j = true))
    pricesFromFlow pos available c flow i =
      n.computePotential d (.opt none) - n.computePotential d (.opt (some i)) := by
  let n := residualNetwork pos available c flow
  let d (k : Fin e) (j : Fin g) : Decidable (n.accepts k j) :=
    inferInstanceAs (Decidable (available k j = true))
  let _ : ∀ a b : Vertex n, Fintype (a ⟶ b) := n.enumEdges d
  let idx := Augment.vertexIndex n
  let rows := Potentials.Cost.prepare idx (Augment.outgoing n d)
  have full : ∀ {a b : Vertex n} (h : a ⟶ b),
      (⟨b, h⟩ : Σ j, a ⟶ j) ∈ Potentials.Cost.outgoing idx rows a := by
    intro a b h
    simpa [rows] using Augment.mem_outgoing n d h
  have hread (v : Vertex n) :
      Potentials.Cost.read idx (Potentials.Cost.computedPotential idx n.weight 0 rows) v =
        n.computePotential d v :=
    Potentials.Cost.computedPotential_correct idx n.weight 0 rows full v
  change Potentials.Cost.read idx (Potentials.Cost.computedPotential idx n.weight 0 rows)
      (.opt none) -
    Potentials.Cost.read idx (Potentials.Cost.computedPotential idx n.weight 0 rows)
      (.opt (some i)) =
    n.computePotential d (.opt none) - n.computePotential d (.opt (some i))
  rw [hread (.opt none), hread (.opt (some i))]

/-- Compute canonical balanced prices and normalized allocations from a feasible integral flow. -/
@[expose] def outputFromFlow {e g : ℕ} (pos : Fin e → Bool) (qty : Fin e → ℕ)
    (available : Fin e → Fin g → Bool) (c : Fin e → Fin g → ℚ)
    (flow : Fin e → Option (Fin g) → ℕ) :
    (Fin g → ℚ) × (Fin e → Option (Fin g) → ℚ) :=
  let y := pricesFromFlow pos available c flow
  (y, allocation pos available c y qty flow)

/-- The scorer and allocations are correct for any computed maximizing integral
flow. Unit allocations for zero-mass experts are selected by actual finite argmax. -/
theorem outputFromFlow_spec {e g : ℕ} (pos : Fin e → Bool) (L : Fin e → ℚ)
    (qty : Fin e → ℕ) (available : Fin e → Fin g → Bool) (c : Fin e → Fin g → ℚ)
    (flow : Fin e → Option (Fin g) → ℕ) (Q : ℕ) (hQ : 0 < Q)
    (hs : ∀ k, (qty k : ℚ) = (Q : ℚ) * L k)
    (hf : Optimum.Feasible pos qty (fun k i => available k i = true) flow)
    (hopt : ∀ f, Optimum.Feasible pos qty (fun k i => available k i = true) f →
        Optimum.value c f ≤ Optimum.value c flow) :
    let out := outputFromFlow pos qty available c flow
    Balanced pos L (fun k i => available k i = true) c out.1 out.2 ∧
      (∀ k o, L k * out.2 k o = (flow k o : ℚ) / (Q : ℚ)) ∧
      (∀ D : ℕ, (∀ k i, available k i = true → ∃ z : ℤ, (D : ℚ) * c k i = z) →
        ∀ i, ∃ z : ℤ, (D : ℚ) * out.1 i = z) ∧
      (∀ C : ℚ, 0 ≤ C → (∀ k i, available k i = true → |c k i| ≤ C) →
        ∀ i, |out.1 i| ≤ 2 * ((e + g + 1 : ℕ) : ℚ) * C) := by
  let n := residualNetwork pos available c flow
  let d (k : Fin e) (i : Fin g) : Decidable (n.accepts k i) :=
    inferInstanceAs (Decidable (available k i = true))
  let _ : ∀ a b : Vertex n, Fintype (a ⟶ b) := n.enumEdges d
  have hp := n.computePotential_spec d (qty := qty) hf hopt
  let P := n.computePotential d
  let π (o : Option (Fin g)) := P (.opt o)
  have hY : pricesFromFlow pos available c flow = price π := by
    funext i
    exact pricesFromFlow_eq_potential pos available c flow i
  simp only [outputFromFlow, hY]
  constructor
  · exact balanced_allocation pos L available c _ π hQ hs hf hp
  refine ⟨allocation_mass pos available c (price π) hf L hQ hs, ?_, ?_⟩
  · intro D hd i
    apply price_denominator π D _ i
    intro o
    exact Potentials.potential_denominator n.weight D (n.weight_integral D hd) (.opt o)
  · intro C hC hb i
    have hh := Potentials.normalized_abs_le n.weight C hC (n.weight_abs_le hC hb)
      (Vertex.opt (some i)) (Vertex.opt none)
    change |price π i| ≤ _
    simpa [price, π, P, Graph.Network.computePotential, Potentials.normalized, n.card_vertices]
      using hh

/-- Deterministic market computation using the prescribed integral unit. -/
@[expose] def computeWithDenominator {e g : ℕ} (pos : Fin e → Bool) (L : Fin e → ℚ)
    (available : Fin e → Fin g → Bool) (c : Fin e → Fin g → ℚ) (Q : ℕ) :
    (Fin g → ℚ) × (Fin e → Option (Fin g) → ℚ) :=
  let qty k := Denominator.qty Q (L k)
  let I : Augment.Input e g := ⟨pos, available, c⟩
  outputFromFlow pos qty available c (I.solve qty).flow

/-- Deterministic market computation choosing the product of reduced denominators. -/
@[expose] def compute {e g : ℕ} (pos : Fin e → Bool) (L : Fin e → ℚ)
    (available : Fin e → Fin g → Bool) (c : Fin e → Fin g → ℚ) :
    (Fin g → ℚ) × (Fin e → Option (Fin g) → ℚ) :=
  computeWithDenominator pos L available c (Denominator.denominator L)

/-- Full correctness, mass-discretization, denominator-preservation, and magnitude-bound
specification for `computeWithDenominator`. -/
theorem computeWithDenominator_spec {e g : ℕ} (pos : Fin e → Bool) (L : Fin e → ℚ)
    (available : Fin e → Fin g → Bool) (c : Fin e → Fin g → ℚ) (Q : ℕ) (hQ : 0 < Q)
    (hL : ∀ k, 0 ≤ L k) (hden : ∀ k, (L k).den ∣ Q) :
    let out := computeWithDenominator pos L available c Q
    Balanced pos L (fun k i => available k i = true) c out.1 out.2 ∧
      (∀ k o, ∃ amount : ℕ, L k * out.2 k o = (amount : ℚ) / (Q : ℚ)) ∧
      (∀ D : ℕ, (∀ k i, available k i = true → ∃ z : ℤ, (D : ℚ) * c k i = z) →
        ∀ i, ∃ z : ℤ, (D : ℚ) * out.1 i = z) ∧
      (∀ C : ℚ, 0 ≤ C → (∀ k i, available k i = true → |c k i| ≤ C) →
        ∀ i, |out.1 i| ≤ 2 * ((e + g + 1 : ℕ) : ℚ) * C) := by
  let qty (k : Fin e) := Denominator.qty Q (L k)
  let I : Augment.Input e g := ⟨pos, available, c⟩
  let f := (I.solve qty).flow
  have hf := (I.solve_spec qty).feasible
  have ho := I.solve_optimal qty
  obtain ⟨hb, ham, hd, hc⟩ := outputFromFlow_spec pos L qty available c f Q hQ
    (fun k => Denominator.cast_qty (hL k) (hden k)) hf ho
  exact ⟨hb, fun k o => ⟨f k o, ham k o⟩, hd, hc⟩

/-- The deterministic market solver `compute` produces a balanced price vector and allocation
for any nonnegative rational expert weights. -/
theorem compute_balanced {e g : ℕ} (pos : Fin e → Bool) (L : Fin e → ℚ)
    (available : Fin e → Fin g → Bool) (c : Fin e → Fin g → ℚ) (hL : ∀ k, 0 ≤ L k) :
    Balanced pos L (fun k i => available k i = true) c
      (compute pos L available c).1 (compute pos L available c).2 :=
  (computeWithDenominator_spec pos L available c (Denominator.denominator L)
    (Denominator.denominator_pos L) hL (Denominator.den_dvd_denominator L)).1

end Compute

end Market

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame
