/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.MarketPotentials
public import CslibFrontier.Init

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Balanced Market Transshipments, Residual Networks, and Rational Price Existence

This module develops the primal-dual market transshipment framework used in the balanced-prices
subroutine of [OpenAI2026StronglyPolynomialLP] (Section 4):

1. Expert bids (`Market.bid`), signed scores, normalized good prices, residual potential
   inequalities (`Market.ResidualPotentials`), and balanced allocations (`Market.Balanced`).
2. The bipartite expert–option residual quiver (`Market.Graph.Network`, `Market.Graph.Vertex`),
   signed walk flow increments (`Market.Graph.Network.change`), conservation identities, and
   reverse-capacity bounds for simple walks (`Market.Graph.Network.capacity_of_nodup`).
3. Feasible integral flows (`Market.Optimum.Feasible`), maximum-weight existence
   (`Market.Optimum.exists_maximum`), integral residual circulations
   (`Market.Optimum.Circulation`), and the residual variational optimality characterization
   (`Market.Optimum.optimal_iff_residual`).
4. Dual optimality certificates via residual potentials (`Market.OptimumDual.optimal_of_residual`),
   zero-flow initialization (`Market.OptimumDual.zero_residual`), and supply-doubling
   invariants (`Market.OptimumDual.double_feasible`, `Market.OptimumDual.double_residual`).
5. Existence of rational balanced prices and allocations respecting arbitrary supply denominators,
   bid denominators, and bid magnitude bounds (`Market.exists_balanced_of_scaled`,
   `Market.exists_balanced`).

## Main definitions

Inside `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame`:

* `Market.bid`, `Market.side`, `Market.eligible`, `Market.score`, `Market.price`,
  `Market.fraction`:
  bids, signed orientations, eligibility, option scores, normalized prices, and normalized
  allocations for the price-game market.
* `Market.ResidualPotentials`, `Market.Balanced`:
  residual-network dual feasibility/tightness and complete balanced-price market allocations.
* `Market.Graph.Network`, `Market.Graph.Vertex`, `Market.Graph.Network.Allowed`,
  `Market.Graph.Network.edgeUnits`, `Market.Graph.Network.weight`, `Market.Graph.Network.change`:
  bipartite residual quiver, signed arc weights, and cumulative walk flow changes.
* `Market.Optimum.Feasible`, `Market.Optimum.value`, `Market.Optimum.dummyFlow`,
  `Market.Optimum.Circulation`, `Market.Optimum.perturb`:
  integral transshipments, objective value, residual circulations, and perturbation.
* `Market.OptimumDual.costBound`:
  uniform upper bound on absolute arc bids including the zero-cost dummy arcs.

## Main results

* `Market.balanced_of_residual`, `Market.feedback_cancels`:
  extraction of a balanced allocation and prices from a primal-dual solution, and cancellation of
  arbitrary good feedback.
* `Market.Graph.Network.row_change`, `Market.Graph.Network.option_change`,
  `Market.Graph.Network.weight_change`, `Market.Graph.Network.capacity_of_nodup`:
  flow-balance, weight, and capacity invariants along walks in the residual network.
* `Market.Optimum.exists_maximum`, `Market.Optimum.optimal_iff_residual`:
  existence of a maximum-weight integral transshipment and its equivalence to nonpositive
  residual circulations.
* `Market.OptimumDual.optimal_of_residual`, `Market.OptimumDual.zero_residual`,
  `Market.OptimumDual.double_feasible`, `Market.OptimumDual.double_residual`:
  primal-dual optimality certification and scaling invariants for bit-scaling augmentation.
* `Market.Graph.Network.simple_circuits_of_optimal`, `Market.exists_balanced_of_scaled`,
  `Market.exists_balanced`:
  absence of positive simple residual circuits at an optimum and existence of bounded rational
  balanced prices with prescribed denominators.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Section 4
* Adapted from openai/math at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.PriceGame.MarketBid`,
  `OAI.Optimization.LinearProgramming.PriceGame.Market`,
  `OAI.Optimization.LinearProgramming.PriceGame.MarketGraph`,
  `OAI.Optimization.LinearProgramming.PriceGame.MarketOptimum`,
  `OAI.Optimization.LinearProgramming.PriceGame.MarketOptimumDual`, and
  `OAI.Optimization.LinearProgramming.PriceGame.MarketExistence`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame

namespace Market

open scoped BigOperators

/-! ## Expert Bids and Balanced Market Allocations -/

section BalancedPrices

variable {E G : Type*}

/-- An expert's bid on a real arc, or zero for its dummy arc. -/
@[expose] def bid (c : E → G → ℚ) (e : E) : Option G → ℚ
  | none => 0
  | some i => c e i

/-- The coefficient with which a good's price enters the expert's score. -/
@[expose] def side (pos : E → Bool) (e : E) : ℚ := if pos e then 1 else -1

/-- The dummy is available to every expert. -/
@[expose] def eligible (accepts : E → G → Prop) (e : E) : Option G → Prop
  | none => True
  | some i => accepts e i

/-- Scores, including the outside option. -/
@[expose] def score (pos : E → Bool) (c : E → G → ℚ) (y : G → ℚ) (e : E) : Option G → ℚ
  | none => 0
  | some i => c e i - side pos e * y i

/-- The normalized good price, independent of an overall potential shift. -/
@[expose] def price (π : Option G → ℚ) (i : G) : ℚ := π none - π (some i)

/-- Divide the integer mass assigned to an option by this expert's supply. -/
@[expose] def fraction (f : E → Option G → ℕ) (qty : E → ℕ) (e : E) (o : Option G) : ℚ :=
  (f e o : ℚ) / (qty e : ℚ)

/-- Residual-arc inequalities, in the two possible orientations. Equality on a
positive-flow arc follows by applying the reverse residual-arc inequality. -/
structure ResidualPotentials (pos : E → Bool) (accepts : E → G → Prop)
    (c : E → G → ℚ) (f : E → Option G → ℕ) (expert : E → ℚ) (opt : Option G → ℚ) : Prop where
  /-- Forward residual-arc inequality on every eligible option. -/
  forward : ∀ e o, eligible accepts e o → bid c e o ≤ side pos e * (expert e - opt o)
  /-- Backward residual-arc inequality on every option carrying positive flow. -/
  backward : ∀ e o, 0 < f e o → side pos e * (expert e - opt o) ≤ bid c e o

/-- The substantive conclusions for all maximizing choices and the signed balances
at individual goods in the balanced-prices lemma. -/
structure Balanced [Fintype E] [Fintype G] (pos : E → Bool) (L : E → ℚ)
    (accepts : E → G → Prop) (c : E → G → ℚ) (y : G → ℚ) (f : E → Option G → ℚ) : Prop where
  /-- Every allocated fraction is nonnegative. -/
  nonneg : ∀ e o, 0 ≤ f e o
  /-- Each expert's allocated fractions sum to `1`. -/
  unit : ∀ e, ∑ o, f e o = 1
  /-- Positive allocations occur only on eligible options. -/
  allowed : ∀ e o, 0 < f e o → eligible accepts e o
  /-- Every positively allocated option maximizes the expert's score over all eligible options. -/
  maximizes : ∀ e o, 0 < f e o → ∀ o', eligible accepts e o →
    eligible accepts e o' → score pos c y e o' ≤ score pos c y e o
  /-- Signed weighted allocations clear every real good. -/
  clears : ∀ i, ∑ e, L e * side pos e * f e (some i) = 0

/-- Residual potential feasibility bounds every eligible option's score by the expert's
normalized potential gap. -/
theorem score_le_of_residual {pos : E → Bool} {c : E → G → ℚ} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} {p : E → ℚ} {π : Option G → ℚ}
    (h : ResidualPotentials pos accepts c f p π)
    (e : E) (o : Option G) (ha : eligible accepts e o) :
    score pos c (price π) e o ≤ side pos e * (p e - π none) := by
  have hf := h.forward e o ha
  cases o with
  | none => exact hf
  | some i =>
    change c e i ≤ _ at hf
    change c e i - side pos e * (π none - π (some i)) ≤ _
    linarith only [hf]

/-- Every positively allocated eligible option attains the residual potential upper bound. -/
theorem score_eq_of_used {pos : E → Bool} {c : E → G → ℚ} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} {p : E → ℚ} {π : Option G → ℚ}
    (h : ResidualPotentials pos accepts c f p π)
    (e : E) (o : Option G) (ha : eligible accepts e o) (hp : 0 < f e o) :
    score pos c (price π) e o = side pos e * (p e - π none) := by
  apply le_antisymm (score_le_of_residual h e o ha)
  have hb := h.backward e o hp
  cases o with
  | none => exact hb
  | some i =>
    change _ ≤ c e i at hb
    change _ ≤ c e i - side pos e * (π none - π (some i))
    linarith only [hb]

/-- Normalization of an integer allocation gives a multiple of the prescribed
unit, even if that denominator has redundant factors. -/
theorem scaled_fraction {L : E → ℚ} (f : E → Option G → ℕ) (qty : E → ℕ)
    {Q : ℕ} (hQ : 0 < Q) (hqty : ∀ e, 0 < qty e)
    (hscale : ∀ e, (qty e : ℚ) = (Q : ℚ) * L e) (e : E) (o : Option G) :
    L e * fraction f qty e o = (f e o : ℚ) / (Q : ℚ) := by
  have hden : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have he : (qty e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hqty e).ne'
  unfold fraction
  field_simp
  rw [hscale]
  ring

/-- Extract a complete balanced allocation and prices from a primal and residual
dual network solution. All comparisons include the dummy option. -/
theorem balanced_of_residual [Fintype E] [Fintype G]
    {pos : E → Bool} {L : E → ℚ} {accepts : E → G → Prop}
    {c : E → G → ℚ} {qty : E → ℕ} {f : E → Option G → ℕ} {p : E → ℚ} {π : Option G → ℚ}
    {Q : ℕ} (hQ : 0 < Q) (hq : ∀ e, 0 < qty e) (hs : ∀ e, (qty e : ℚ) = (Q : ℚ) * L e)
    (hrow : ∀ e, ∑ o, f e o = qty e)
    (hvalid : ∀ e o, 0 < f e o → eligible accepts e o)
    (hflow : ∀ i, ∑ e, side pos e * (f e (some i) : ℚ) = 0)
    (hpot : ResidualPotentials pos accepts c f p π) :
    Balanced pos L accepts c (price π) (fraction f qty) := by
  have hpos (e : E) (o : Option G) (h : 0 < fraction f qty e o) : 0 < f e o := by
    by_contra hz
    have hzero : f e o = 0 := by omega
    simp [fraction, hzero] at h
  refine ⟨fun e o => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_, ?_, ?_, ?_⟩
  · intro e
    simp only [fraction, ← Finset.sum_div, ← Nat.cast_sum, hrow]
    exact div_self (Nat.cast_ne_zero.mpr (hq e).ne')
  · exact fun e o h => hvalid e o (hpos e o h)
  · intro e o ho o' ha ha'
    rw [score_eq_of_used hpot e o ha (hpos e o ho)]
    exact score_le_of_residual hpot e o' ha'
  · intro i
    calc
      _ = ∑ e, (side pos e * (f e (some i) : ℚ)) / (Q : ℚ) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [mul_right_comm, scaled_fraction f qty hQ hq hs]
        ring
      _ = 0 := by rw [← Finset.sum_div, hflow, zero_div]

/-- Normalizing path-length potentials preserves every common denominator of
the arc lengths, including a nonminimal common denominator. -/
theorem price_denominator (π : Option G → ℚ) (D : ℕ)
    (h : ∀ o, ∃ z : ℤ, (D : ℚ) * π o = z) (i : G) :
    ∃ z : ℤ, (D : ℚ) * price π i = z := by
  obtain ⟨u, hu⟩ := h none
  obtain ⟨v, hv⟩ := h (some i)
  refine ⟨u - v, ?_⟩
  simp [price, mul_sub, hu, hv]

/-- The absolute price bound after fixing the dummy potential to zero. -/
theorem abs_price_le (π : Option G → ℚ) {B : ℚ}
    (h : ∀ o, |π o| ≤ B) (i : G) : |price π i| ≤ 2 * B := by
  calc
    _ ≤ |π none| + |π (some i)| := abs_sub _ _
    _ ≤ 2 * B := by linarith [h none, h (some i)]

/-- Goods balance separately, so arbitrary signed feedback on the goods
cancels after weighting by the real allocations. -/
theorem feedback_cancels [Fintype E] [Fintype G] {pos : E → Bool}
    {L : E → ℚ} {accepts : E → G → Prop} {c : E → G → ℚ} {y : G → ℚ}
    {f : E → Option G → ℚ} (h : Balanced pos L accepts c y f) (z : G → ℚ) :
    ∑ e, L e * (∑ i, side pos e * f e (some i) * z i) = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  calc
    _ = (∑ e, L e * side pos e * f e (some i)) * z i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = 0 := by rw [h.clears, zero_mul]

end BalancedPrices

/-! ## Residual Walks in the Expert–Good Network -/

namespace Graph

open Quiver

variable {E G : Type*}

/-- Input data of the market residual network: expert signs, arc eligibility, bids, and
current integral flow. -/
structure Network (E G : Type*) where
  /-- Sign orientation of each expert (`true` for `+1`, `false` for `-1`). -/
  pos : E → Bool
  /-- Availability predicate for real expert–good arcs. -/
  accepts : E → G → Prop
  /-- Expert bids on real goods. -/
  c : E → G → ℚ
  /-- Current integral flow on each expert's options (including the dummy `none`). -/
  f : E → Option G → ℕ

/-- Vertices of the bipartite market residual network: experts on one side and options
(the dummy `none` and real goods `some i`) on the other. -/
inductive Vertex (n : Network E G)
  /-- An expert vertex. -/
  | expert (e : E)
  /-- An option vertex (the dummy `none` or a real good `some i`). -/
  | opt (o : Option G)
  deriving DecidableEq

/-- Finite enumeration of residual network vertices via `E ⊕ Option G`. -/
instance [Fintype E] [Fintype G] {n : Network E G} : Fintype (Vertex n) :=
  Fintype.ofEquiv (E ⊕ Option G)
    { toFun := fun | .inl e => .expert e | .inr o => .opt o
      invFun := fun | .expert e => .inl e | .opt o => .inr o
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }

variable (n : Network E G)

namespace Network

/-- Directed residual arcs of the bipartite market network. -/
@[expose] def Allowed : Vertex n → Vertex n → Prop
  | .expert e, .opt o => eligible n.accepts e o ∧ (n.pos e = true ∨ 0 < n.f e o)
  | .opt o, .expert e => eligible n.accepts e o ∧ (n.pos e = false ∨ 0 < n.f e o)
  | _, _ => False

/-- Quiver structure on `Vertex n` given by `PLift`-lifted residual arcs `Allowed n`. -/
instance : Quiver (Vertex n) where
  Hom v w := PLift (Allowed n v w)

open Classical in
/-- Every hom type in the market residual quiver is finite. -/
noncomputable instance (a b : Vertex n) : Fintype (a ⟶ b) :=
  PLift.fintypeProp (Allowed n a b)

/-- Signed unit orientation of expert `e`: `1` if `n.pos e` is `true`, and `-1` otherwise. -/
@[expose] def signedUnit (e : E) : ℤ := if n.pos e then 1 else -1

/-- Casting `n.signedUnit e` to `ℚ` recovers `side n.pos e`. -/
@[simp, scoped grind =]
theorem signedUnit_cast (e : E) : (n.signedUnit e : ℚ) = side n.pos e := by
  cases h : n.pos e <;> simp [signedUnit, side, h]

/-- Squaring an expert's sign coefficient yields `1`. -/
@[simp]
theorem side_sq (e : E) : side n.pos e * side n.pos e = 1 := by
  cases h : n.pos e <;> simp [side, h]

/-- One unit of the forward orientation, negative for a reverse residual arc. -/
@[expose] def edgeUnits [DecidableEq E] [DecidableEq G] :
    ∀ {a b : Vertex n}, (a ⟶ b) → E → Option G → ℤ
  | .expert e, .opt o, _, k, j => if k = e ∧ j = o then n.signedUnit e else 0
  | .opt o, .expert e, _, k, j => if k = e ∧ j = o then -n.signedUnit e else 0
  | _, _, _, _, _ => 0

/-- Signed weight of a residual arc in the market network. -/
@[expose] def weight : ∀ {a b : Vertex n}, (a ⟶ b) → ℚ
  | .expert e, .opt o, _ => side n.pos e * bid n.c e o
  | .opt o, .expert e, _ => -(side n.pos e * bid n.c e o)
  | _, _, _ => 0

/-- Cumulative integer flow increment induced on `(e, o)` by a walk `p`. -/
@[expose] def change [DecidableEq E] [DecidableEq G] {a b : Vertex n} (p : Quiver.Path a b)
    (e : E) (o : Option G) : ℤ :=
  p.addWeight fun h => n.edgeUnits h e o

/-- The empty walk induces zero flow change on every pair `(e, o)`. -/
@[simp, scoped grind =]
theorem change_nil [DecidableEq E] [DecidableEq G] (a : Vertex n) (e : E)
    (o : Option G) : n.change (Quiver.Path.nil : Quiver.Path a a) e o = 0 := by
  simp [change]

/-- Appending a residual arc adds its signed unit increment to `change`. -/
@[simp, scoped grind =]
theorem change_cons [DecidableEq E] [DecidableEq G] {a b c : Vertex n}
    (p : Quiver.Path a b) (h : b ⟶ c) (e : E) (o : Option G) :
    n.change (p.cons h) e o = n.change p e o + n.edgeUnits h e o := by
  simp [change]

/-- Vertex incidence at an expert, in the sign convention of the market. -/
@[expose] def eMark [DecidableEq E] (e : E) : Vertex n → ℤ
  | .expert k => if k = e then n.signedUnit e else 0
  | .opt _ => 0

/-- Vertex incidence at an option, including the dummy. -/
@[expose] def oMark [DecidableEq G] (o : Option G) : Vertex n → ℚ
  | .expert _ => 0
  | .opt j => if j = o then 1 else 0

/-- Summing a residual arc's flow change over all options of expert `e` gives the expert
incidence difference. -/
theorem edge_row [Fintype G] [DecidableEq E] [DecidableEq G] {a b : Vertex n}
    (h : a ⟶ b) (e : E) : ∑ o, n.edgeUnits h e o = n.eMark e a - n.eMark e b := by
  cases a <;> cases b
  · exact h.down.elim
  · rename_i k o
    by_cases hke : k = e
    · subst k
      simp [edgeUnits, eMark]
    · simp [edgeUnits, eMark, hke, Ne.symm hke]
  · rename_i o k
    by_cases hke : k = e
    · subst k
      simp [edgeUnits, eMark]
    · simp [edgeUnits, eMark, hke, Ne.symm hke]
  · exact h.down.elim

/-- Summing a residual arc's signed flow change over all experts at option `o` gives the option
incidence difference. -/
theorem edge_option [Fintype E] [DecidableEq E] [DecidableEq G] {a b : Vertex n}
    (h : a ⟶ b) (o : Option G) :
    ∑ e, side n.pos e * (n.edgeUnits h e o : ℚ) = n.oMark o b - n.oMark o a := by
  cases a <;> cases b
  · exact h.down.elim
  · rename_i e j
    by_cases heq : j = o
    · subst j
      simp [edgeUnits, oMark, mul_ite]
    · simp [edgeUnits, oMark, heq, Ne.symm heq]
  · rename_i j e
    by_cases heq : j = o
    · subst j
      simp [edgeUnits, oMark, mul_ite]
    · simp [edgeUnits, oMark, heq, Ne.symm heq]
  · exact h.down.elim

/-- The bid-weighted sum of a residual arc's flow changes equals its signed quiver weight. -/
theorem edge_weight [Fintype E] [Fintype G] [DecidableEq E] [DecidableEq G]
    {a b : Vertex n} (h : a ⟶ b) :
    ∑ e, ∑ o, bid n.c e o * (n.edgeUnits h e o : ℚ) = n.weight h := by
  cases a <;> cases b
  · exact h.down.elim
  · rename_i k j
    simp only [edgeUnits, ite_and]
    simp [mul_ite, weight, mul_comm]
  · rename_i j k
    simp only [edgeUnits, ite_and]
    simp [mul_ite, weight, mul_comm]
  · exact h.down.elim

/-- Telescoping expert-row flow balance along a walk `p`. -/
theorem row_change [Fintype G] [DecidableEq E] [DecidableEq G] {a b : Vertex n}
    (p : Quiver.Path a b) (e : E) : ∑ o, n.change p e o = n.eMark e a - n.eMark e b := by
  induction p with
  | nil => simp
  | cons p h ih =>
    simp only [change_cons, Finset.sum_add_distrib, ih, edge_row]
    abel

/-- Telescoping option flow balance along a walk `p`. -/
theorem option_change [Fintype E] [DecidableEq E] [DecidableEq G] {a b : Vertex n}
    (p : Quiver.Path a b) (o : Option G) :
    ∑ e, side n.pos e * (n.change p e o : ℚ) = n.oMark o b - n.oMark o a := by
  induction p with
  | nil => simp
  | cons p h ih =>
    simp only [change_cons, Int.cast_add, mul_add, Finset.sum_add_distrib, ih, edge_option]
    abel

/-- The bid-weighted flow change induced by a walk `p` equals its total quiver weight. -/
theorem weight_change [Fintype E] [Fintype G] [DecidableEq E] [DecidableEq G]
    {a b : Vertex n} (p : Quiver.Path a b) :
    ∑ e, ∑ o, bid n.c e o * (n.change p e o : ℚ) = p.addWeight n.weight := by
  induction p with
  | nil => simp
  | cons p h ih =>
    simp only [change_cons, Int.cast_add, mul_add, Finset.sum_add_distrib, ih, edge_weight,
      Quiver.Path.addWeight_cons]

/-- No residual arc modifies an ineligible expert–option pair. -/
theorem edge_forbidden [DecidableEq E] [DecidableEq G] {a b : Vertex n}
    (h : a ⟶ b) (e : E) (o : Option G) (notAvailable : ¬ eligible n.accepts e o) :
    n.edgeUnits h e o = 0 := by
  cases a <;> cases b
  · rfl
  · rename_i k j
    simp only [edgeUnits]
    split_ifs with eqs
    · rcases eqs with ⟨rfl, rfl⟩
      exact (notAvailable h.down.1).elim
    · rfl
  · rename_i j k
    simp only [edgeUnits]
    split_ifs with eqs
    · rcases eqs with ⟨rfl, rfl⟩
      exact (notAvailable h.down.1).elim
    · rfl
  · rfl

/-- No residual walk modifies an ineligible expert–option pair. -/
theorem change_forbidden [DecidableEq E] [DecidableEq G] {a b : Vertex n}
    (p : Quiver.Path a b) (e : E) (o : Option G) (h : ¬ eligible n.accepts e o) :
    n.change p e o = 0 := by
  induction p with
  | nil => simp
  | cons p t ih => simp [ih, edge_forbidden n t e o h]

/-- A reverse traversal of an expert's option can only leave this vertex. -/
@[expose] def reverseTail (e : E) (o : Option G) : Vertex n :=
  if n.pos e then .opt o else .expert e

/-- Any residual arc decreases `(e, o)` by at most `1`, and only when leaving `reverseTail e o`. -/
theorem edge_lower [DecidableEq E] [DecidableEq G] {a b : Vertex n}
    (t : a ⟶ b) (e : E) (o : Option G) :
    -(if a = n.reverseTail e o then 1 else 0 : ℤ) ≤ n.edgeUnits t e o := by
  cases a <;> cases b
  · exact t.down.elim
  · rename_i k j
    by_cases eqs : e = k ∧ o = j
    · rcases eqs with ⟨rfl, rfl⟩
      cases hp : n.pos e <;> simp [edgeUnits, reverseTail, signedUnit, hp]
    · simp only [edgeUnits, ite_eq_right eqs]
      split <;> decide
  · rename_i j k
    by_cases eqs : e = k ∧ o = j
    · rcases eqs with ⟨rfl, rfl⟩
      cases hp : n.pos e <;> simp [edgeUnits, reverseTail, signedUnit, hp]
    · simp only [edgeUnits, ite_eq_right eqs]
      split <;> decide
  · exact t.down.elim

/-- Every residual arc has nonnegative increment on any pair `(e, o)` carrying zero flow. -/
theorem edge_nonneg_of_zero [DecidableEq E] [DecidableEq G] {a b : Vertex n}
    (t : a ⟶ b) (e : E) (o : Option G) (hz : n.f e o = 0) :
    0 ≤ n.edgeUnits t e o := by
  cases a <;> cases b
  · exact t.down.elim
  · rename_i k j
    by_cases eqs : e = k ∧ o = j
    · rcases eqs with ⟨rfl, rfl⟩
      have := t.down.2.resolve_right (by omega)
      simp [edgeUnits, signedUnit, this]
    · simp [edgeUnits, eqs]
  · rename_i j k
    by_cases eqs : e = k ∧ o = j
    · rcases eqs with ⟨rfl, rfl⟩
      have := t.down.2.resolve_right (by omega)
      simp [edgeUnits, signedUnit, this]
    · simp [edgeUnits, eqs]
  · exact t.down.elim

/-- Every residual walk has nonnegative total increment on any pair `(e, o)` carrying zero
flow. -/
theorem change_nonneg_of_zero [DecidableEq E] [DecidableEq G] {a b : Vertex n}
    (p : Quiver.Path a b) (e : E) (o : Option G) (hz : n.f e o = 0) :
    0 ≤ n.change p e o := by
  induction p with
  | nil => simp
  | cons p t ih =>
    rw [change_cons]
    exact add_nonneg ih (edge_nonneg_of_zero n t e o hz)

/-- Each non-terminal visit to `reverseTail e o` can reduce `(e, o)` by at most `1`. -/
theorem change_lower [DecidableEq E] [DecidableEq G] {a b : Vertex n}
    (p : Quiver.Path a b) (e : E) (o : Option G) :
    -((p.vertices.dropLast.count (n.reverseTail e o) : ℕ) : ℤ) ≤ n.change p e o := by
  induction p with
  | nil => simp
  | @cons b c p t ih =>
    rw [change_cons, Quiver.Path.vertices_cons]
    simp only [List.concat_eq_append, List.dropLast_concat]
    rw [← p.dropLast_append_end_eq, List.count_append]
    have hs := edge_lower n t e o
    have hcount : ([b].count (n.reverseTail e o) : ℤ) =
        (if b = n.reverseTail e o then 1 else 0 : ℤ) := by
      by_cases hb : b = n.reverseTail e o <;> simp [hb]
    rw [Nat.cast_add, hcount]
    omega

/-- A walk whose non-terminal vertices are distinct never drives any flow entry negative. -/
theorem capacity_of_nodup [DecidableEq E] [DecidableEq G] {a b : Vertex n}
    (p : Quiver.Path a b) (hs : p.vertices.dropLast.Nodup) (e : E) (o : Option G) :
    0 ≤ (n.f e o : ℤ) + n.change p e o := by
  by_cases hz : n.f e o = 0
  · simpa [hz] using n.change_nonneg_of_zero p e o hz
  · have hc := (List.nodup_iff_count_le_one.mp hs) (n.reverseTail e o)
    have := n.change_lower p e o
    omega

end Network

end Graph

/-! ## Maximum-Weight Integral Transshipments and Circulations -/

namespace Optimum

variable {E G : Type*} [Fintype E] [Fintype G]

/-- Conservation at experts and real goods, with zero flow on unavailable arcs. -/
structure Feasible (positive : E → Bool) (units : E → ℕ) (accepts : E → G → Prop)
    (f : E → Option G → ℕ) : Prop where
  /-- Each expert's outgoing flow across all options equals its supply `units e`. -/
  row : ∀ e, ∑ o, f e o = units e
  /-- Unavailable expert–good arcs carry zero flow. -/
  unavailable : ∀ e i, ¬ accepts e i → f e (some i) = 0
  /-- Signed flow across experts cancels at every real good. -/
  good : ∀ i, ∑ e, side positive e * (f e (some i) : ℚ) = 0

/-- The total weight of the integral flow. -/
@[expose] def value (c : E → G → ℚ) (f : E → Option G → ℕ) : ℚ :=
  ∑ e, ∑ o, bid c e o * (f e o : ℚ)

/-- Send each entire expert row to its outside-option arc. -/
@[expose] def dummyFlow (units : E → ℕ) (e : E) : Option G → ℕ
  | none => units e
  | some _ => 0

/-- Sending every expert's supply to its outside option is always a feasible integral flow. -/
theorem feasible_dummyFlow (positive : E → Bool) (units : E → ℕ) (accepts : E → G → Prop) :
    Feasible positive units accepts (dummyFlow units) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    simp [Fintype.sum_option, dummyFlow]
  · intro e i _
    rfl
  · intro i
    simp [dummyFlow]

/-- Every entry of a feasible integral flow is bounded above by the expert's supply. -/
theorem Feasible.entry_le {positive : E → Bool} {units : E → ℕ} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} (hf : Feasible positive units accepts f) (e : E) (o : Option G) :
    f e o ≤ units e := by
  rw [← hf.row e]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (f e i)) (Finset.mem_univ o)

/-- A finite maximum exists, including with empty index sets or zero supplies. -/
theorem exists_maximum (positive : E → Bool) (units : E → ℕ) (accepts : E → G → Prop)
    (c : E → G → ℚ) : ∃ f : E → Option G → ℕ, Feasible positive units accepts f ∧
      ∀ f', Feasible positive units accepts f' → value c f' ≤ value c f := by
  classical
  let B := (e : E) → Option G → Fin (units e + 1)
  let _ : Fintype B := inferInstanceAs (Fintype ((e : E) → Option G → Fin (units e + 1)))
  let decode (a : B) (e : E) (o : Option G) : ℕ := (a e o).val
  let encode (f : E → Option G → ℕ) (hf : Feasible positive units accepts f) : B :=
    fun e o => ⟨f e o, Nat.lt_succ_of_le (hf.entry_le e o)⟩
  let options : Finset B := Finset.univ.filter fun a => Feasible positive units accepts (decode a)
  have mem_encode (f : E → Option G → ℕ) (hf : Feasible positive units accepts f) :
      encode f hf ∈ options := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
  obtain ⟨a, ha, hmax⟩ := options.exists_max_image (fun a => value c (decode a))
    ⟨_, mem_encode _ (feasible_dummyFlow positive units accepts)⟩
  have ha' : Feasible positive units accepts (decode a) :=
    (Finset.mem_filter.mp
      (show a ∈ Finset.univ.filter (fun b : B => Feasible positive units accepts (decode b))
        from ha)).2
  refine ⟨decode a, ha', ?_⟩
  intro f hf
  exact hmax (encode f hf) (mem_encode f hf)

/-- An integral residual change obeys reverse capacities and preserves all balances. -/
structure Circulation (positive : E → Bool) (accepts : E → G → Prop)
    (f : E → Option G → ℕ) (z : E → Option G → ℤ) : Prop where
  /-- Adding `z` never drives any flow entry below zero. -/
  capacity : ∀ e o, 0 ≤ (f e o : ℤ) + z e o
  /-- Unavailable expert–good arcs receive zero change. -/
  unavailable : ∀ e i, ¬ accepts e i → z e (some i) = 0
  /-- Each expert's net flow change across all options is zero. -/
  row : ∀ e, ∑ o, z e o = 0
  /-- Signed flow changes cancel at every real good. -/
  good : ∀ i, ∑ e, side positive e * (z e (some i) : ℚ) = 0

/-- Push an integral change through the residual network. -/
@[expose] def perturb (f : E → Option G → ℕ) (z : E → Option G → ℤ) (e : E) (o : Option G) : ℕ :=
  ((f e o : ℤ) + z e o).toNat

/-- Casting `perturb f z e o` to `ℤ` recovers `(f e o : ℤ) + z e o`. -/
theorem Circulation.cast_perturb {positive : E → Bool} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} {z : E → Option G → ℤ} (hz : Circulation positive accepts f z)
    (e : E) (o : Option G) : (perturb f z e o : ℤ) = (f e o : ℤ) + z e o :=
  Int.toNat_of_nonneg (hz.capacity e o)

/-- Casting `perturb f z e o` to `ℚ` recovers `(f e o : ℚ) + (z e o : ℚ)`. -/
theorem Circulation.ratCast_perturb {positive : E → Bool} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} {z : E → Option G → ℤ} (hz : Circulation positive accepts f z)
    (e : E) (o : Option G) : (perturb f z e o : ℚ) = (f e o : ℚ) + (z e o : ℚ) := by
  exact_mod_cast congrArg (fun t : ℤ => (t : ℚ)) (hz.cast_perturb e o)

/-- Perturbing a feasible flow by a residual circulation yields another feasible flow. -/
theorem Circulation.feasible_perturb {positive : E → Bool} {units : E → ℕ}
    {accepts : E → G → Prop} {f : E → Option G → ℕ} {z : E → Option G → ℤ}
    (hz : Circulation positive accepts f z) (hf : Feasible positive units accepts f) :
    Feasible positive units accepts (perturb f z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    have heq : ∑ o, (perturb f z e o : ℤ) = (units e : ℤ) := by
      simp only [hz.cast_perturb]
      rw [Finset.sum_add_distrib, hz.row e, add_zero]
      exact_mod_cast hf.row e
    exact_mod_cast heq
  · intro e i hi
    simp [perturb, hf.unavailable e i hi, hz.unavailable e i hi]
  · intro i
    simp only [hz.ratCast_perturb, mul_add]
    rw [Finset.sum_add_distrib, hf.good i, hz.good i, add_zero]

/-- Perturbing a flow by a residual circulation adds the circulation's arc-weighted sum to
`value`. -/
theorem Circulation.value_perturb {positive : E → Bool} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} {z : E → Option G → ℤ} (hz : Circulation positive accepts f z)
    (c : E → G → ℚ) :
    value c (perturb f z) = value c f + ∑ e, ∑ o, bid c e o * (z e o : ℚ) := by
  simp only [value, hz.ratCast_perturb, mul_add, Finset.sum_add_distrib]

/-- An optimum admits no positive-weight capacity-respecting residual circulation. -/
theorem residual_nonpositive {positive : E → Bool} {units : E → ℕ} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} (hf : Feasible positive units accepts f) (c : E → G → ℚ)
    (hmax : ∀ f', Feasible positive units accepts f' → value c f' ≤ value c f)
    {z : E → Option G → ℤ} (hz : Circulation positive accepts f z) :
    ∑ e, ∑ o, bid c e o * (z e o : ℚ) ≤ 0 := by
  have h := hmax _ (hz.feasible_perturb hf)
  rwa [hz.value_perturb, add_le_iff_nonpos_right] at h

/-- The difference of two feasible market flows is an integral residual circulation. -/
theorem Feasible.circulation_sub {positive : E → Bool} {units : E → ℕ}
    {accepts : E → G → Prop} {f f' : E → Option G → ℕ}
    (hf' : Feasible positive units accepts f') (hf : Feasible positive units accepts f) :
    Circulation positive accepts f (fun e o => (f' e o : ℤ) - f e o) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e o
    omega
  · intro e i hi
    rw [hf'.unavailable e i hi, hf.unavailable e i hi, sub_self]
  · intro e
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (by exact_mod_cast (hf'.row e).trans (hf.row e).symm)
  · intro i
    simp only [Int.cast_sub, Int.cast_natCast, mul_sub]
    rw [Finset.sum_sub_distrib, hf'.good, hf.good, sub_self]

/-- Integral optimality is equivalent to the residual variational inequality. -/
theorem optimal_iff_residual {positive : E → Bool} {units : E → ℕ} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} (hf : Feasible positive units accepts f) (c : E → G → ℚ) :
    (∀ f', Feasible positive units accepts f' → value c f' ≤ value c f) ↔
      ∀ z, Circulation positive accepts f z →
        ∑ e, ∑ o, bid c e o * (z e o : ℚ) ≤ 0 := by
  refine ⟨fun hmax _ hz => residual_nonpositive hf c hmax hz, ?_⟩
  intro h f' hf'
  have hz := hf'.circulation_sub hf
  have hgain := h _ hz
  simp only [Int.cast_sub, Int.cast_natCast, mul_sub] at hgain
  simpa only [value, Finset.sum_sub_distrib, sub_nonpos] using hgain

end Optimum

/-! ## Dual Optimality Certificates and Scaling Operations -/

namespace OptimumDual

variable {E G : Type*} [Fintype E] [Fintype G]

/-- The total potential drop depends only on supplies. The dummy's contribution vanishes
after subtracting its potential, and all real goods cancel by conservation. -/
theorem total_drop {pos : E → Bool} {qty : E → ℕ} {accepts : E → G → Prop}
    {g : E → Option G → ℕ} (hg : Optimum.Feasible pos qty accepts g)
    (p : E → ℚ) (π : Option G → ℚ) :
    ∑ e, ∑ o, side pos e * (p e - π o) * (g e o : ℚ) =
      ∑ e, side pos e * (p e - π none) * (qty e : ℚ) := by
  have cancel : ∑ e, ∑ o, (side pos e * (g e o : ℚ)) * (π o - π none) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro o _
    cases o with
    | none => simp
    | some i =>
      rw [← Finset.sum_mul]
      have hi : ∑ e, side pos e * (g e (some i) : ℚ) = 0 := hg.good i
      rw [hi, zero_mul]
  calc
    _ = ∑ e, ∑ o, (side pos e * (p e - π none) * (g e o : ℚ) -
        (side pos e * (g e o : ℚ)) * (π o - π none)) := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro o _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, cancel, sub_zero]
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.mul_sum, ← Nat.cast_sum, hg.row]

/-- A feasible integral flow with residual potentials is a maximum-weight flow. -/
theorem optimal_of_residual {pos : E → Bool} {qty : E → ℕ} {accepts : E → G → Prop}
    {c : E → G → ℚ} {f : E → Option G → ℕ} {p : E → ℚ} {π : Option G → ℚ}
    (hf : Optimum.Feasible pos qty accepts f) (hp : ResidualPotentials pos accepts c f p π)
    (g : E → Option G → ℕ) (hg : Optimum.Feasible pos qty accepts g) :
    Optimum.value c g ≤ Optimum.value c f := by
  calc
    _ ≤ ∑ e, ∑ o, side pos e * (p e - π o) * (g e o : ℚ) := by
      apply Finset.sum_le_sum
      intro e _
      apply Finset.sum_le_sum
      intro o _
      by_cases hz : g e o = 0
      · simp [hz]
      · have ha : eligible accepts e o := by
          cases o with
          | none => exact True.intro
          | some i => exact Classical.byContradiction fun h => hz (hg.unavailable e i h)
        exact mul_le_mul_of_nonneg_right (hp.forward e o ha) (Nat.cast_nonneg _)
    _ = ∑ e, ∑ o, side pos e * (p e - π o) * (f e o : ℚ) :=
      (total_drop hg p π).trans (total_drop hf p π).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro e _
      apply Finset.sum_le_sum
      intro o _
      by_cases hz : f e o = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_right (hp.backward e o (Nat.pos_of_ne_zero hz))
          (Nat.cast_nonneg _)

/-- Initial feasible flow at zero supplies. -/
theorem zero_feasible (pos : E → Bool) (accepts : E → G → Prop) :
    Optimum.Feasible pos (fun _ => 0) accepts (fun _ _ => 0) :=
  ⟨fun _ => by simp, fun _ _ _ => rfl, fun _ => by simp⟩

/-- The largest absolute cost of an arc, including the zero-cost dummy arcs. -/
@[expose] def costBound (c : E → G → ℚ) : ℚ :=
  (insert 0 (Finset.univ.image (fun ei : E × G => |c ei.1 ei.2|))).max' (by simp)

/-- `costBound c` is nonnegative because the zero-cost dummy arc is included. -/
theorem costBound_nonneg (c : E → G → ℚ) : 0 ≤ costBound c :=
  Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

/-- Every real arc bid has absolute value bounded above by `costBound c`. -/
theorem abs_le_costBound (c : E → G → ℚ) (e : E) (i : G) : |c e i| ≤ costBound c := by
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(e, i), Finset.mem_univ _, rfl⟩)

/-- Zero-flow potentials can be computed without finding any paths. -/
theorem zero_residual (pos : E → Bool) (accepts : E → G → Prop) (c : E → G → ℚ) :
    ResidualPotentials pos accepts c (fun _ _ => 0) (fun e => side pos e * costBound c)
      (fun _ => 0) := by
  refine ⟨?_, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  intro e o _
  have hsign : side pos e * (side pos e * costBound c - 0) = costBound c := by
    cases he : pos e <;> simp [side, he]
  rw [hsign]
  cases o with
  | none => exact costBound_nonneg c
  | some i => exact (le_abs_self (c e i)).trans (abs_le_costBound c e i)

/-- Doubling every flow implements the doubling of the supplies. -/
theorem double_feasible {pos : E → Bool} {qty : E → ℕ} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} (hf : Optimum.Feasible pos qty accepts f) :
    Optimum.Feasible pos (fun e => 2 * qty e) accepts (fun e o => 2 * f e o) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    rw [← Finset.mul_sum, hf.row]
  · intro e i hi
    rw [hf.unavailable e i hi, mul_zero]
  · intro i
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = (2 : ℚ) * ∑ e, side pos e * (f e (some i) : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = 0 := by rw [hf.good i, mul_zero]

omit [Fintype E] [Fintype G] in
/-- Doubling preserves residual edges and their potential inequalities. -/
theorem double_residual {pos : E → Bool} {accepts : E → G → Prop} {c : E → G → ℚ}
    {f : E → Option G → ℕ} {p : E → ℚ} {π : Option G → ℚ}
    (hp : ResidualPotentials pos accepts c f p π) :
    ResidualPotentials pos accepts c (fun e o => 2 * f e o) p π := by
  refine ⟨hp.forward, ?_⟩
  intro e o h
  apply hp.backward
  omega

end OptimumDual

/-! ## Existence of Rational Balanced Prices -/

section Existence

open Quiver Graph

variable {E G : Type*}

namespace Graph.Network

variable (n : Network E G)

/-- A maximum-weight integral market flow admits no positive-weight simple residual circuit. -/
theorem simple_circuits_of_optimal [Fintype E] [Fintype G] {qty : E → ℕ}
    (hf : Optimum.Feasible n.pos qty n.accepts n.f)
    (hmax : ∀ f', Optimum.Feasible n.pos qty n.accepts f' →
      Optimum.value n.c f' ≤ Optimum.value n.c n.f) :
    Potentials.NonpositiveSimpleCircuits n.weight := by
  classical
  intro a b p t hn
  let q := p.cons t
  have hc : Optimum.Circulation n.pos n.accepts n.f (n.change q) := by
    refine ⟨n.capacity_of_nodup q ?_, ?_, ?_, ?_⟩
    · simpa [q, List.concat_eq_append] using hn
    · intro e i hi
      exact n.change_forbidden q e (some i) hi
    · intro e
      simpa using n.row_change q e
    · intro i
      simpa [side] using n.option_change q (some i)
  rw [← n.weight_change q]
  exact Optimum.residual_nonpositive hf n.c hmax hc

/-- Every positively allocated option in a feasible integral flow is eligible. -/
theorem supports_of_feasible {qty : E → ℕ} [Fintype E] [Fintype G]
    (hf : Optimum.Feasible n.pos qty n.accepts n.f) (e : E) (o : Option G)
    (hu : 0 < n.f e o) : eligible n.accepts e o := by
  cases o with
  | none => exact True.intro
  | some i =>
    by_contra bad
    exact (Nat.ne_of_gt hu) (hf.unavailable e i bad)

/-- Residual-quiver potential inequalities yield market `ResidualPotentials`. -/
theorem residual_of_inequalities (P : Vertex n → ℚ)
    (used : ∀ e o, 0 < n.f e o → eligible n.accepts e o)
    (bounds : ∀ {a b : Vertex n} (t : a ⟶ b), n.weight t ≤ P a - P b) :
    ResidualPotentials n.pos n.accepts n.c n.f (fun e => P (.expert e)) (fun o => P (.opt o)) := by
  constructor
  · intro e o ha
    cases hp : n.pos e with
    | true =>
      let t : Vertex.expert e ⟶ Vertex.opt o := ⟨ha, Or.inl hp⟩
      simpa [weight, side, hp] using bounds t
    | false =>
      let t : Vertex.opt o ⟶ Vertex.expert e := ⟨ha, Or.inl hp⟩
      have ht := bounds t
      have hs : side n.pos e = -1 := by simp [side, hp]
      simp only [weight, hs] at ht ⊢
      linarith
  · intro e o hu
    have ha := used e o hu
    cases hp : n.pos e with
    | true =>
      let t : Vertex.opt o ⟶ Vertex.expert e := ⟨ha, Or.inr hu⟩
      have ht := bounds t
      have hs : side n.pos e = 1 := by simp [side, hp]
      simp only [weight, hs] at ht ⊢
      linarith
    | false =>
      let t : Vertex.expert e ⟶ Vertex.opt o := ⟨ha, Or.inr hu⟩
      have ht := bounds t
      have hs : side n.pos e = -1 := by simp [side, hp]
      simp only [weight, hs] at ht ⊢
      linarith

/-- Every residual arc has absolute weight bounded by any uniform bound `C ≥ 0` on accepted
bids. -/
theorem weight_abs_le {C : ℚ} (hC : 0 ≤ C)
    (hb : ∀ e i, n.accepts e i → |n.c e i| ≤ C) {a b : Vertex n} (t : a ⟶ b) :
    |n.weight t| ≤ C := by
  have hbid (e : E) (o : Option G) (ha : eligible n.accepts e o) : |bid n.c e o| ≤ C := by
    cases o with
    | none => simpa [bid] using hC
    | some i => exact hb e i ha
  cases a <;> cases b
  · exact t.down.elim
  · rename_i e o
    cases hp : n.pos e <;> simpa [weight, side, hp] using hbid e o t.down.1
  · rename_i o e
    cases hp : n.pos e <;> simpa [weight, side, hp] using hbid e o t.down.1
  · exact t.down.elim

/-- Every residual arc weight lies on the `(1 / D)` grid whenever all accepted bids do. -/
theorem weight_integral (D : ℕ) (hd : ∀ e i, n.accepts e i → ∃ z : ℤ, (D : ℚ) * n.c e i = z)
    {a b : Vertex n} (t : a ⟶ b) : ∃ z : ℤ, (D : ℚ) * n.weight t = z := by
  have hbid (e : E) (o : Option G) (ha : eligible n.accepts e o) :
      ∃ z : ℤ, (D : ℚ) * bid n.c e o = z := by
    cases o with
    | none => exact ⟨0, by simp [bid]⟩
    | some i => exact hd e i ha
  cases a <;> cases b
  · exact t.down.elim
  · rename_i e o
    obtain ⟨z, hz⟩ := hbid e o t.down.1
    cases hp : n.pos e
    · exact ⟨-z, by simp [weight, side, hp, hz]⟩
    · exact ⟨z, by simp [weight, side, hp, hz]⟩
  · rename_i o e
    obtain ⟨z, hz⟩ := hbid e o t.down.1
    cases hp : n.pos e
    · exact ⟨z, by simp [weight, side, hp, hz]⟩
    · exact ⟨-z, by simp [weight, side, hp, hz]⟩
  · exact t.down.elim

/-- The market residual network has `|E| + |G| + 1` vertices (experts, real goods, and the
dummy option). -/
theorem card_vertices [Fintype E] [Fintype G] :
    Fintype.card (Vertex n) = Fintype.card E + Fintype.card G + 1 := by
  let f : Vertex n ≃ E ⊕ Option G :=
    { toFun := fun | .expert e => .inl e | .opt o => .inr o
      invFun := fun | .inl e => .expert e | .inr o => .opt o
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  simpa [Nat.add_assoc] using Fintype.card_congr f

end Graph.Network

/-- The mathematical output of the balanced-prices algorithm. Under a prescribed
supply denominator, all masses are integral multiples of its reciprocal. The
same output respects every common denominator and every upper bound of the bids. -/
theorem exists_balanced_of_scaled [Fintype E] [Fintype G]
    (pos : E → Bool) (L : E → ℚ) (accepts : E → G → Prop) (c : E → G → ℚ)
    (qty : E → ℕ) (Q : ℕ) (hQ : 0 < Q) (hq : ∀ e, 0 < qty e)
    (hs : ∀ e, (qty e : ℚ) = (Q : ℚ) * L e) :
    ∃ y f, Balanced pos L accepts c y f ∧
      (∀ e o, ∃ k : ℕ, L e * f e o = (k : ℚ) / (Q : ℚ)) ∧
      (∀ D : ℕ, (∀ e i, accepts e i → ∃ z : ℤ, (D : ℚ) * c e i = z) →
        ∀ i, ∃ z : ℤ, (D : ℚ) * y i = z) ∧
      (∀ C : ℚ, 0 ≤ C → (∀ e i, accepts e i → |c e i| ≤ C) →
        ∀ i, |y i| ≤ 2 * ((Fintype.card E + Fintype.card G + 1 : ℕ) : ℚ) * C) := by
  classical
  obtain ⟨counts, hf, hmax⟩ := Optimum.exists_maximum pos qty accepts c
  let n : Graph.Network E G := ⟨pos, accepts, c, counts⟩
  have hc : Potentials.NonpositiveSimpleCircuits n.weight :=
    n.simple_circuits_of_optimal (qty := qty) hf hmax
  let P : Vertex n → ℚ := Potentials.potential n.weight 0
  have harr : ∀ {a b : Vertex n} (t : a ⟶ b), n.weight t ≤ P a - P b :=
    fun t => Potentials.arc_le_potential_sub n.weight 0 hc t
  let π : Option G → ℚ := fun o => P (.opt o)
  have hr := n.residual_of_inequalities P (n.supports_of_feasible hf) harr
  refine ⟨price π, fraction counts qty, ?_, ?_, ?_, ?_⟩
  · exact balanced_of_residual hQ hq hs hf.row (n.supports_of_feasible hf) hf.good hr
  · intro e o
    exact ⟨counts e o, scaled_fraction counts qty hQ hq hs e o⟩
  · intro D hd i
    apply price_denominator π D _ i
    intro o
    exact Potentials.potential_denominator n.weight D (n.weight_integral D hd) (.opt o)
  · intro C hC hb i
    have hh := Potentials.normalized_abs_le n.weight C hC (n.weight_abs_le hC hb)
      (Vertex.opt (some i)) (Vertex.opt none)
    simpa [price, π, P, Potentials.normalized, n.card_vertices] using hh

/-- Balanced maximizing allocations exist for every finite rational market. -/
theorem exists_balanced [Fintype E] [Fintype G] (pos : E → Bool) (L : E → ℚ)
    (hL : ∀ e, 0 < L e) (accepts : E → G → Prop) (c : E → G → ℚ) :
    ∃ y f, Balanced pos L accepts c y f := by
  let Q := Denominator.denominator L
  have hD (e : E) : (L e).den ∣ Q := Denominator.den_dvd_denominator L e
  have hQ : 0 < Q := Denominator.denominator_pos L
  let units (e : E) := Denominator.qty Q (L e)
  have hq (e : E) : 0 < units e := Denominator.qty_pos (hL e) hQ (hD e)
  have hs (e : E) : (units e : ℚ) = (Q : ℚ) * L e :=
    Denominator.cast_qty (hL e).le (hD e)
  obtain ⟨y, f, h, _⟩ := exists_balanced_of_scaled pos L accepts c units Q hQ hq hs
  exact ⟨y, f, h⟩

end Existence

end Market

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame
