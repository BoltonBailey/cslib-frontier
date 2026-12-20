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
    simp only [bid, score, price] at hf ⊢
    linarith only [hf]

/-- Every positively allocated eligible option attains the residual potential upper bound. -/
theorem score_eq_of_used {pos : E → Bool} {c : E → G → ℚ} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} {p : E → ℚ} {π : Option G → ℚ}
    (h : ResidualPotentials pos accepts c f p π)
    (e : E) (o : Option G) (ha : eligible accepts e o) (hp : 0 < f e o) :
    score pos c (price π) e o = side pos e * (p e - π none) := by
  refine le_antisymm (score_le_of_residual h e o ha) ?_
  have hb := h.backward e o hp
  cases o with
  | none => exact hb
  | some i =>
    simp only [bid, score, price] at hb ⊢
    linarith only [hb]

/-- Normalization of an integer allocation gives a multiple of the prescribed
unit, even if that denominator has redundant factors. -/
theorem scaled_fraction {L : E → ℚ} (f : E → Option G → ℕ) (qty : E → ℕ)
    {Q : ℕ} (hQ : 0 < Q) (hqty : ∀ e, 0 < qty e)
    (hscale : ∀ e, (qty e : ℚ) = (Q : ℚ) * L e) (e : E) (o : Option G) :
    L e * fraction f qty e o = (f e o : ℚ) / (Q : ℚ) := by
  have hQ' : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hq' : (qty e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hqty e).ne'
  rw [fraction, mul_div_assoc', div_eq_div_iff hq' hQ', hscale]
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
  have hpos (e : E) (o : Option G) (h : 0 < fraction f qty e o) : 0 < f e o :=
    Nat.pos_of_ne_zero fun hz => by simp [fraction, hz] at h
  refine ⟨fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun e => ?_,
    fun e o h => hvalid e o (hpos e o h), fun e o ho o' ha ha' => ?_, fun i => ?_⟩
  · simp only [fraction, ← Finset.sum_div, ← Nat.cast_sum, hrow]
    exact div_self (Nat.cast_ne_zero.mpr (hq e).ne')
  · rw [score_eq_of_used hpot e o ha (hpos e o ho)]
    exact score_le_of_residual hpot e o' ha'
  · simp_rw [mul_right_comm (L _), scaled_fraction f qty hQ hq hs, div_mul_eq_mul_div,
      mul_comm _ (side pos _), ← Finset.sum_div, hflow, zero_div]

/-- Normalizing path-length potentials preserves every common denominator of
the arc lengths, including a nonminimal common denominator. -/
theorem price_denominator (π : Option G → ℚ) (D : ℕ)
    (h : ∀ o, ∃ z : ℤ, (D : ℚ) * π o = z) (i : G) :
    ∃ z : ℤ, (D : ℚ) * price π i = z := by
  obtain ⟨u, hu⟩ := h none
  obtain ⟨v, hv⟩ := h (some i)
  exact ⟨u - v, by simp [price, mul_sub, hu, hv]⟩

/-- The absolute price bound after fixing the dummy potential to zero. -/
theorem abs_price_le (π : Option G → ℚ) {B : ℚ}
    (h : ∀ o, |π o| ≤ B) (i : G) : |price π i| ≤ 2 * B := by
  unfold price
  linarith [abs_sub (π none) (π (some i)), h none, h (some i)]

/-- Goods balance separately, so arbitrary signed feedback on the goods
cancels after weighting by the real allocations. -/
theorem feedback_cancels [Fintype E] [Fintype G] {pos : E → Bool}
    {L : E → ℚ} {accepts : E → G → Prop} {c : E → G → ℚ} {y : G → ℚ}
    {f : E → Option G → ℚ} (h : Balanced pos L accepts c y f) (z : G → ℚ) :
    ∑ e, L e * (∑ i, side pos e * f e (some i) * z i) = 0 := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h.clears, zero_mul, Finset.sum_const_zero]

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
  rcases a with k | o <;> rcases b with k' | o' <;> try exact h.down.elim
  · by_cases hke : e = k <;> simp [edgeUnits, eMark, hke, eq_comm]
  · by_cases hke : e = k' <;> simp [edgeUnits, eMark, hke, eq_comm]

/-- Summing a residual arc's signed flow change over all experts at option `o` gives the option
incidence difference. -/
theorem edge_option [Fintype E] [DecidableEq E] [DecidableEq G] {a b : Vertex n}
    (h : a ⟶ b) (o : Option G) :
    ∑ e, side n.pos e * (n.edgeUnits h e o : ℚ) = n.oMark o b - n.oMark o a := by
  rcases a with k | j <;> rcases b with k' | j' <;> try exact h.down.elim
  · by_cases heq : o = j' <;> simp [edgeUnits, oMark, mul_ite, heq, eq_comm]
  · by_cases heq : o = j <;> simp [edgeUnits, oMark, mul_ite, heq, eq_comm]

/-- The bid-weighted sum of a residual arc's flow changes equals its signed quiver weight. -/
theorem edge_weight [Fintype E] [Fintype G] [DecidableEq E] [DecidableEq G]
    {a b : Vertex n} (h : a ⟶ b) :
    ∑ e, ∑ o, bid n.c e o * (n.edgeUnits h e o : ℚ) = n.weight h := by
  rcases a with k | j <;> rcases b with k' | j' <;> try exact h.down.elim
  all_goals simp [edgeUnits, ite_and, mul_ite, weight, mul_comm]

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
  rcases a with k | j <;> rcases b with k' | j' <;> try rfl
  · exact ite_eq_right fun ⟨hk, hj⟩ => notAvailable (hk ▸ hj ▸ h.down.1)
  · exact ite_eq_right fun ⟨hk, hj⟩ => notAvailable (hk ▸ hj ▸ h.down.1)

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
  rcases a with k | j <;> rcases b with k' | j' <;> try exact t.down.elim
  all_goals
    simp only [edgeUnits]
    split_ifs with h1 h2 h2
    · rcases h2 with ⟨rfl, rfl⟩
      cases hp : n.pos e <;> simp [signedUnit, hp]
    · decide
    · rcases h2 with ⟨rfl, rfl⟩
      cases hp : n.pos e <;> simp_all [reverseTail, signedUnit]
    · decide

/-- Every residual arc has nonnegative increment on any pair `(e, o)` carrying zero flow. -/
theorem edge_nonneg_of_zero [DecidableEq E] [DecidableEq G] {a b : Vertex n}
    (t : a ⟶ b) (e : E) (o : Option G) (hz : n.f e o = 0) :
    0 ≤ n.edgeUnits t e o := by
  rcases a with k | j <;> rcases b with k' | j' <;> try exact t.down.elim
  all_goals
    simp only [edgeUnits]
    split_ifs with eqs
    · rcases eqs with ⟨rfl, rfl⟩
      simp [signedUnit, t.down.2.resolve_right (by omega)]
    · exact le_rfl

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
    rw [change_cons, Quiver.Path.vertices_cons, List.concat_eq_append, List.dropLast_concat,
      ← p.dropLast_append_end_eq, List.count_append]
    have hs := edge_lower n t e o
    by_cases hb : b = n.reverseTail e o <;> simp [hb] at hs ⊢ <;> omega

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
    Feasible positive units accepts (dummyFlow units) :=
  ⟨fun _ => by simp [Fintype.sum_option, dummyFlow], fun _ _ _ => rfl,
    fun _ => by simp [dummyFlow]⟩

/-- Every entry of a feasible integral flow is bounded above by the expert's supply. -/
theorem Feasible.entry_le {positive : E → Bool} {units : E → ℕ} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} (hf : Feasible positive units accepts f) (e : E) (o : Option G) :
    f e o ≤ units e :=
  hf.row e ▸ Finset.single_le_sum (fun i _ => Nat.zero_le (f e i)) (Finset.mem_univ o)

/-- A finite maximum exists, including with empty index sets or zero supplies. -/
theorem exists_maximum (positive : E → Bool) (units : E → ℕ) (accepts : E → G → Prop)
    (c : E → G → ℚ) : ∃ f : E → Option G → ℕ, Feasible positive units accepts f ∧
      ∀ f', Feasible positive units accepts f' → value c f' ≤ value c f := by
  classical
  let B := (e : E) → Option G → Fin (units e + 1)
  let decode (a : B) (e : E) (o : Option G) : ℕ := (a e o).val
  let encode (f : E → Option G → ℕ) (hf : Feasible positive units accepts f) : B :=
    fun e o => ⟨f e o, Nat.lt_succ_of_le (hf.entry_le e o)⟩
  let options : Finset B := Finset.univ.filter fun a => Feasible positive units accepts (decode a)
  obtain ⟨a, ha, hmax⟩ := options.exists_max_image (fun a => value c (decode a))
    ⟨encode _ (feasible_dummyFlow positive units accepts),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, feasible_dummyFlow positive units accepts⟩⟩
  exact ⟨decode a, (Finset.mem_filter.mp ha).2,
    fun f hf => hmax (encode f hf) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)⟩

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
  refine ⟨fun e => ?_,
    fun e i hi => by simp [perturb, hf.unavailable e i hi, hz.unavailable e i hi],
    fun i => by simp [hz.ratCast_perturb, mul_add, Finset.sum_add_distrib, hf.good, hz.good]⟩
  exact_mod_cast (by
    simp only [hz.cast_perturb, Finset.sum_add_distrib, hz.row e, add_zero]
    exact_mod_cast hf.row e : ∑ o, (perturb f z e o : ℤ) = (units e : ℤ))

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
    Circulation positive accepts f (fun e o => (f' e o : ℤ) - f e o) :=
  ⟨fun _ _ => by omega,
   fun e i hi => by simp [hf'.unavailable e i hi, hf.unavailable e i hi],
   fun e => by
     rw [Finset.sum_sub_distrib, sub_eq_zero]
     exact_mod_cast (hf'.row e).trans (hf.row e).symm,
   fun i => by simp [mul_sub, Finset.sum_sub_distrib, hf'.good, hf.good]⟩

/-- Integral optimality is equivalent to the residual variational inequality. -/
theorem optimal_iff_residual {positive : E → Bool} {units : E → ℕ} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} (hf : Feasible positive units accepts f) (c : E → G → ℚ) :
    (∀ f', Feasible positive units accepts f' → value c f' ≤ value c f) ↔
      ∀ z, Circulation positive accepts f z →
        ∑ e, ∑ o, bid c e o * (z e o : ℚ) ≤ 0 :=
  ⟨fun hmax _ hz => residual_nonpositive hf c hmax hz, fun h f' hf' => by
    simpa only [value, Int.cast_sub, Int.cast_natCast, mul_sub, Finset.sum_sub_distrib,
      sub_nonpos] using h _ (hf'.circulation_sub hf)⟩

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
  have cancel : ∑ e, ∑ o, side pos e * (g e o : ℚ) * (π none - π o) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun o _ => ?_
    cases o with
    | none => simp
    | some i => rw [← Finset.sum_mul, hg.good i, zero_mul]
  have hsplit (e : E) (o : Option G) : side pos e * (p e - π o) * (g e o : ℚ) =
      side pos e * (p e - π none) * (g e o : ℚ) + side pos e * (g e o : ℚ) * (π none - π o) := by
    ring
  simp only [hsplit, Finset.sum_add_distrib, cancel, add_zero]
  exact Finset.sum_congr rfl fun e _ => by rw [← Finset.mul_sum, ← Nat.cast_sum, hg.row]

/-- A feasible integral flow with residual potentials is a maximum-weight flow. -/
theorem optimal_of_residual {pos : E → Bool} {qty : E → ℕ} {accepts : E → G → Prop}
    {c : E → G → ℚ} {f : E → Option G → ℕ} {p : E → ℚ} {π : Option G → ℚ}
    (hf : Optimum.Feasible pos qty accepts f) (hp : ResidualPotentials pos accepts c f p π)
    (g : E → Option G → ℕ) (hg : Optimum.Feasible pos qty accepts g) :
    Optimum.value c g ≤ Optimum.value c f := by
  calc
    Optimum.value c g ≤ ∑ e, ∑ o, side pos e * (p e - π o) * (g e o : ℚ) :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun o _ => by
        by_cases hz : g e o = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_right
            (hp.forward e o (by cases o with
              | none => trivial
              | some i => exact Classical.byContradiction fun h => hz (hg.unavailable e i h)))
            (Nat.cast_nonneg _)
    _ = ∑ e, ∑ o, side pos e * (p e - π o) * (f e o : ℚ) :=
      (total_drop hg p π).trans (total_drop hf p π).symm
    _ ≤ Optimum.value c f :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun o _ => by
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
  refine ⟨fun e o _ => ?_, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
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
  refine ⟨fun e => by rw [← Finset.mul_sum, hf.row],
    fun e i hi => by rw [hf.unavailable e i hi, mul_zero], fun i => ?_⟩
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  simpa [Finset.mul_sum, mul_left_comm] using congrArg ((2 : ℚ) * ·) (hf.good i)

omit [Fintype E] [Fintype G] in
/-- Doubling preserves residual edges and their potential inequalities. -/
theorem double_residual {pos : E → Bool} {accepts : E → G → Prop} {c : E → G → ℚ}
    {f : E → Option G → ℕ} {p : E → ℚ} {π : Option G → ℚ}
    (hp : ResidualPotentials pos accepts c f p π) :
    ResidualPotentials pos accepts c (fun e o => 2 * f e o) p π :=
  ⟨hp.forward, fun e o h => hp.backward e o (by omega)⟩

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
  rw [← n.weight_change q]
  exact Optimum.residual_nonpositive hf n.c hmax
    ⟨n.capacity_of_nodup q (by simpa [q, List.concat_eq_append] using hn),
     fun e i hi => n.change_forbidden q e (some i) hi,
     fun e => by simpa using n.row_change q e,
     fun i => by simpa [side] using n.option_change q (some i)⟩

/-- Every positively allocated option in a feasible integral flow is eligible. -/
theorem supports_of_feasible {qty : E → ℕ} [Fintype E] [Fintype G]
    (hf : Optimum.Feasible n.pos qty n.accepts n.f) (e : E) (o : Option G)
    (hu : 0 < n.f e o) : eligible n.accepts e o := by
  cases o with
  | none => trivial
  | some i => exact Classical.byContradiction fun bad => hu.ne' (hf.unavailable e i bad)

/-- Residual-quiver potential inequalities yield market `ResidualPotentials`. -/
theorem residual_of_inequalities (P : Vertex n → ℚ)
    (used : ∀ e o, 0 < n.f e o → eligible n.accepts e o)
    (bounds : ∀ {a b : Vertex n} (t : a ⟶ b), n.weight t ≤ P a - P b) :
    ResidualPotentials n.pos n.accepts n.c n.f (fun e => P (.expert e)) (fun o => P (.opt o)) := by
  constructor
  · intro e o ha
    cases hp : n.pos e
    · have ht := bounds (⟨ha, Or.inl hp⟩ : Vertex.opt o ⟶ Vertex.expert e)
      simp only [weight, side, hp, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      linarith
    · simpa [weight, side, hp] using bounds (⟨ha, Or.inl hp⟩ : Vertex.expert e ⟶ Vertex.opt o)
  · intro e o hu
    cases hp : n.pos e
    · have ht := bounds (⟨used e o hu, Or.inr hu⟩ : Vertex.expert e ⟶ Vertex.opt o)
      simp only [weight, side, hp, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      linarith
    · have ht := bounds (⟨used e o hu, Or.inr hu⟩ : Vertex.opt o ⟶ Vertex.expert e)
      simp only [weight, side, hp, ↓reduceIte] at ht ⊢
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
  rcases a with e | o <;> rcases b with e' | o' <;> try exact t.down.elim
  · cases hp : n.pos e <;> simpa [weight, side, hp] using hbid e o' t.down.1
  · cases hp : n.pos e' <;> simpa [weight, side, hp] using hbid e' o t.down.1

/-- Every residual arc weight lies on the `(1 / D)` grid whenever all accepted bids do. -/
theorem weight_integral (D : ℕ) (hd : ∀ e i, n.accepts e i → ∃ z : ℤ, (D : ℚ) * n.c e i = z)
    {a b : Vertex n} (t : a ⟶ b) : ∃ z : ℤ, (D : ℚ) * n.weight t = z := by
  have hbid (e : E) (o : Option G) (ha : eligible n.accepts e o) :
      ∃ z : ℤ, (D : ℚ) * bid n.c e o = z := by
    cases o with
    | none => exact ⟨0, by simp [bid]⟩
    | some i => exact hd e i ha
  rcases a with e | o <;> rcases b with e' | o' <;> try exact t.down.elim
  · obtain ⟨z, hz⟩ := hbid e o' t.down.1
    exact ⟨n.signedUnit e * z, by rw [weight, ← signedUnit_cast, mul_left_comm, hz, Int.cast_mul]⟩
  · obtain ⟨z, hz⟩ := hbid e' o t.down.1
    exact ⟨-(n.signedUnit e' * z), by
      rw [weight, mul_neg, ← signedUnit_cast, mul_left_comm, hz, Int.cast_neg, Int.cast_mul]⟩

/-- The market residual network has `|E| + |G| + 1` vertices (experts, real goods, and the
dummy option). -/
theorem card_vertices [Fintype E] [Fintype G] :
    Fintype.card (Vertex n) = Fintype.card E + Fintype.card G + 1 := by
  simpa [Nat.add_assoc] using Fintype.card_congr
    ({ toFun := fun | .expert e => .inl e | .opt o => .inr o
       invFun := fun | .inl e => .expert e | .inr o => .opt o
       left_inv := by rintro (_ | _) <;> rfl
       right_inv := by rintro (_ | _) <;> rfl } : Vertex n ≃ E ⊕ Option G)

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
  let P : Vertex n → ℚ := Potentials.potential n.weight 0
  have hr := n.residual_of_inequalities P (n.supports_of_feasible hf)
    fun t => Potentials.arc_le_potential_sub n.weight 0 (n.simple_circuits_of_optimal hf hmax) t
  refine ⟨price (fun o => P (.opt o)), fraction counts qty,
    balanced_of_residual hQ hq hs hf.row (n.supports_of_feasible hf) hf.good hr,
    fun e o => ⟨counts e o, scaled_fraction counts qty hQ hq hs e o⟩,
    fun D hd i => price_denominator _ D
      (fun o => Potentials.potential_denominator n.weight D (n.weight_integral D hd) (.opt o)) i,
    fun C hC hb i => ?_⟩
  simpa [price, P, Potentials.normalized, n.card_vertices] using
    Potentials.normalized_abs_le n.weight C hC (n.weight_abs_le hC hb)
      (Vertex.opt (some i)) (Vertex.opt none)

/-- Balanced maximizing allocations exist for every finite rational market. -/
theorem exists_balanced [Fintype E] [Fintype G] (pos : E → Bool) (L : E → ℚ)
    (hL : ∀ e, 0 < L e) (accepts : E → G → Prop) (c : E → G → ℚ) :
    ∃ y f, Balanced pos L accepts c y f := by
  let Q := Denominator.denominator L
  obtain ⟨y, f, h, _⟩ := exists_balanced_of_scaled pos L accepts c
    (fun e => Denominator.qty Q (L e)) Q (Denominator.denominator_pos L)
    (fun e => Denominator.qty_pos (hL e) (Denominator.denominator_pos L)
      (Denominator.den_dvd_denominator L e))
    (fun e => Denominator.cast_qty (hL e).le (Denominator.den_dvd_denominator L e))
  exact ⟨y, f, h⟩

end Existence

end Market

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame
