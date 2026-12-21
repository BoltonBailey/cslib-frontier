/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.RAM
public import CslibFrontier.Init
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Size
public import Mathlib.Order.Prod.Lex.Basic

import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residual-Network Market Potentials, Denominators, and Bellman Cost Bounds

This module collects the foundational combinatorial and numerical lemmas for the balanced-price
market residual network used in the price-game subroutine of [OpenAI2026StronglyPolynomialLP]:

1. Common-denominator clearing and integral supply bounds for rational expert weights
   (`Market.Denominator`).
2. Finite-horizon Bellman longest-walk potentials, simple-path extraction, and witness-producing
   Bellman dynamic programming (`Market.Potentials`).
3. Targeted Bellman potentials that force maximizing augmenting paths between prescribed source
   and sink vertices (`Market.Augment`).
4. Fixed-grid rational denominator and magnitude bounds controlling `RAM.ratBits` across
   successive augmentations (`Market.NumberBounds`).
5. Instrumented operation counts, path-node copy counts, and intermediate rational bit-length
   bounds for dense and adjacency-list Bellman tables (`Market.Potentials.Cost`).

## Main definitions

Inside `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame`:

* `Market.Denominator.denominator`, `Market.Denominator.qty`:
  common denominator and scaled integral supply of rational weights.
* `Market.Potentials.value`, `Market.Potentials.potential`, `Market.Potentials.normalized`,
  `Market.Potentials.plans`:
  bounded-horizon Bellman values, longest-walk potentials, normalized potentials, and
  witness-reconstructing dynamic programming layers.
* `Market.Augment.targetReward`, `Market.Augment.targetedPotential`:
  terminal reward and induced Bellman potential forcing attainment at a prescribed sink.
* `Market.NumberBounds.OnGrid`:
  rational membership in the `(1 / D)` integer grid.
* `Market.Potentials.Cost.execute`, `Market.Potentials.Cost.computedPotential`:
  instrumented Bellman table evaluation with edge-visit and table-write counters.

## Main results

* `Market.Denominator.cast_qty`, `Market.Denominator.qty_denominator_size_le`:
  exactness and bit-size bounds for cleared-denominator supplies.
* `Market.Potentials.arc_le_potential_sub`, `Market.Potentials.exists_tight_path`,
  `Market.Potentials.plans_simple`, `Market.Potentials.plans_total_eq_value`:
  feasibility, tightness, simplicity, and optimality of Bellman potentials and witness tables.
* `Market.Augment.targeted_path`:
  existence of a simple zero-slack augmenting path under `targetedPotential`.
* `Market.NumberBounds.ratBits_grid`, `Market.NumberBounds.intermediate_abs`,
  `Market.NumberBounds.intermediate_grid`:
  reduced-fraction bit-length and grid preservation across Bellman rounds.
* `Market.Potentials.Cost.full_horizon_work`, `Market.Potentials.Cost.stored_ratBits`,
  `Market.Potentials.Cost.candidate_ratBits`:
  polynomial step counts and intermediate `RAM.ratBits` bounds for the Bellman table.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Section 4
* Adapted from openai/math at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.PriceGame.MarketDenominator`,
  `OAI.Optimization.LinearProgramming.PriceGame.MarketPotentials`,
  `OAI.Optimization.LinearProgramming.PriceGame.MarketAugmentPath`,
  `OAI.Optimization.LinearProgramming.PriceGame.MarketNumberBounds`, and
  `OAI.Optimization.LinearProgramming.PriceGame.MarketPotentialsCost`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame

namespace Market

/-! ## Clearing Denominators of Expert Weights -/

namespace Denominator

open scoped BigOperators

variable {E : Type*} [Fintype E]

/-- A common denominator that is computable directly from the input rational weights. -/
@[expose] def denominator (weight : E → ℚ) : ℕ := ∏ e, (weight e).den

/-- The product common denominator of rational weights is strictly positive. -/
theorem denominator_pos (weight : E → ℚ) : 0 < denominator weight :=
  Finset.prod_pos fun e _ => (weight e).den_pos

/-- Each individual weight's denominator divides the product common denominator. -/
theorem den_dvd_denominator (weight : E → ℚ) (e : E) : (weight e).den ∣ denominator weight :=
  Finset.dvd_prod_of_mem (fun i => (weight i).den) (Finset.mem_univ e)

/-- When a nonnegative rational weight has denominator dividing `Q`, this is its integral
supply in units of `1 / Q`. -/
@[expose] def qty (Q : ℕ) (weight : ℚ) : ℕ := weight.num.natAbs * (Q / weight.den)

/-- Casting `qty Q weight` to `ℚ` recovers `Q * weight` whenever `weight ≥ 0` and
`weight.den ∣ Q`. -/
theorem cast_qty {Q : ℕ} {weight : ℚ} (hw : 0 ≤ weight) (hd : weight.den ∣ Q) :
    (qty Q weight : ℚ) = Q * weight := by
  have hnum : (weight.num.natAbs : ℚ) = weight * weight.den := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hw)]
    exact (div_eq_iff (by exact_mod_cast weight.den_ne_zero)).mp weight.num_div_den
  have hfactor : ((Q / weight.den : ℕ) : ℚ) * weight.den = Q := by
    exact_mod_cast Nat.div_mul_cancel hd
  rw [qty, Nat.cast_mul, hnum, ← hfactor]
  ring

/-- A strictly positive weight with denominator dividing a positive `Q` has positive integral
supply `qty Q weight`. -/
theorem qty_pos {Q : ℕ} {weight : ℚ} (hw : 0 < weight) (hQ : 0 < Q)
    (hd : weight.den ∣ Q) : 0 < qty Q weight := by
  have h : (0 : ℚ) < (qty Q weight : ℚ) :=
    (cast_qty hw.le hd).symm ▸ mul_pos (by exact_mod_cast hQ) hw
  exact_mod_cast h

omit [Fintype E] in
/-- The number of bits of every partial product is bounded by the input sizes of its factors.
The extra bit covers the empty product. -/
theorem product_size_le (weight : E → ℚ) (s : Finset E) :
    (∏ e ∈ s, (weight e).den).size ≤ (∑ e ∈ s, (weight e).den.size) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ he ih =>
    rw [Finset.prod_insert he, Finset.sum_insert he]
    exact (Nat.size_mul_le _ _).trans (by omega)

/-- The binary bit-size of `denominator weight` is bounded by the sum of denominator bit-sizes
plus one. -/
theorem denominator_size_le (weight : E → ℚ) :
    (denominator weight).size ≤ (∑ e, (weight e).den.size) + 1 :=
  product_size_le weight Finset.univ

/-- The binary bit-size of `qty Q weight` is bounded by the numerator bit-size plus the bit-size
of `Q`. -/
theorem qty_size_le (Q : ℕ) (weight : ℚ) :
    (qty Q weight).size ≤ weight.num.natAbs.size + Q.size :=
  (Nat.size_mul_le _ _).trans (Nat.add_le_add_left (Nat.size_le_size (Nat.div_le_self _ _)) _)

/-- The binary bit-size of `qty (denominator weight) (weight e)` is bounded by the input
numerator and denominator bit-sizes. -/
theorem qty_denominator_size_le (weight : E → ℚ) (e : E) :
    (qty (denominator weight) (weight e)).size ≤
      (weight e).num.natAbs.size + ((∑ i, (weight i).den.size) + 1) :=
  (qty_size_le _ _).trans (Nat.add_le_add_left (denominator_size_le weight) _)

end Denominator

/-! ## Longest-Walk Potentials and Bellman Witness Reconstruction -/

namespace Potentials

open Quiver

variable {V : Type*} [Quiver V]
variable (w : ∀ {i j : V}, (i ⟶ j) → ℚ)

/-- On a simple circuit every vertex preceding the final return occurs once. -/
@[expose] def NonpositiveSimpleCircuits : Prop :=
  ∀ {a b : V} (p : Path a b) (e : b ⟶ a), p.vertices.Nodup → (p.cons e).addWeight w ≤ 0

@[local simp]
private theorem addWeight_toPath {a b : V} (e : a ⟶ b) : e.toPath.addWeight w = w e := by
  simp [Quiver.Hom.toPath]

private theorem vertices_prefix {a b c : V} (p : Path a b) (q : Path b c) :
    p.vertices <+: (p.comp q).vertices := by
  induction q with
  | nil => exact ⟨[], by simp⟩
  | @cons _ d q e ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s ++ [d], by simp [Path.comp, ← hs, List.concat_eq_append]⟩

/-- Erasing a closed part never decreases the weight, and preserves both endpoints. -/
theorem exists_simple_ge (hc : NonpositiveSimpleCircuits w) {a b : V} (p : Path a b) :
    ∃ q : Path a b, q.vertices.Nodup ∧ p.addWeight w ≤ q.addWeight w := by
  classical
  induction p with
  | nil => exact ⟨.nil, by simp, le_rfl⟩
  | @cons b c p e ih =>
    obtain ⟨q, hq, hp⟩ := ih
    by_cases hv : c ∈ q.vertices
    · obtain ⟨q₁, q₂, rfl⟩ := q.exists_eq_comp_of_mem_vertices hv
      have h₂ := (List.nodup_append.mp (Path.vertices_comp q₁ q₂ ▸ hq)).2.1
      have hcycle := hc q₂ e h₂
      simp only [Path.addWeight_comp, Path.addWeight_cons] at hp hcycle ⊢
      exact ⟨q₁, hq.sublist (vertices_prefix q₁ q₂).sublist, by linarith⟩
    · exact ⟨q.cons e, List.Nodup.concat hv hq, by simpa using add_le_add_right hp (w e)⟩

/-- The simple-circuit hypothesis suffices for arbitrary closed walks. -/
theorem closed_nonpositive (hc : NonpositiveSimpleCircuits w) {a : V} (p : Path a a) :
    p.addWeight w ≤ 0 := by
  obtain ⟨q, hn, hle⟩ := exists_simple_ge w hc p
  cases q with
  | nil => simpa using hle
  | cons q e =>
    exact ((List.nodup_append.mp (by simpa [List.concat_eq_append] using hn)).2.2
      _ q.start_mem_vertices _ (List.mem_singleton_self _) rfl).elim

section Finite

variable [Fintype V] [∀ i j : V, Fintype (i ⟶ j)]

/-- A candidate next step either terminates or takes an outgoing arc. -/
abbrev Choice (i : V) := Option (Σ j : V, i ⟶ j)

/-- Score of a single Bellman choice from vertex `i` given terminal rewards and previous
values. -/
@[expose] def score (terminal previous : V → ℚ) (i : V) : Choice i → ℚ
  | none => terminal i
  | some ⟨j, e⟩ => w e + previous j

/-- One Bellman relaxation, including the immediate stopping option. -/
@[expose] def relax (terminal previous : V → ℚ) (i : V) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (score w terminal previous i)

/-- Maximum of path weight plus terminal reward, allowing at most `k` arcs. -/
@[expose] def value (terminal : V → ℚ) : ℕ → V → ℚ
  | 0 => terminal
  | k + 1 => relax w terminal (value terminal k)

/-- Every choice score is bounded above by the Bellman relaxation `relax`. -/
theorem score_le_relax (r z : V → ℚ) (i : V) (o : Choice i) :
    score w r z i o ≤ relax w r z i :=
  Finset.le_sup' _ (Finset.mem_univ o)

/-- Some choice attains the Bellman relaxation `relax`. -/
theorem exists_score_eq_relax (r z : V → ℚ) (i : V) :
    ∃ o : Choice i, relax w r z i = score w r z i o :=
  let ⟨o, _, ho⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (score w r z i)
  ⟨o, ho⟩

/-- Stopping immediately gives a lower bound of `r i` on every horizon value. -/
theorem terminal_le_value (r : V → ℚ) (k : ℕ) (i : V) : r i ≤ value w r k i := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact score_le_relax w r (value w r k) i none

/-- Every bounded-horizon value is attained by an actual walk. -/
theorem value_attained (r : V → ℚ) (k : ℕ) (i : V) :
    ∃ (j : V) (p : Path i j), p.length ≤ k ∧ value w r k i = p.addWeight w + r j := by
  induction k generalizing i with
  | zero => exact ⟨i, .nil, le_rfl, by simp [value]⟩
  | succ k ih =>
    obtain ⟨o, ho⟩ := exists_score_eq_relax w r (value w r k) i
    cases o with
    | none => exact ⟨i, .nil, Nat.zero_le _, by simpa [value, score] using ho⟩
    | some o =>
      obtain ⟨v, p, hp, hv⟩ := ih o.1
      exact ⟨v, o.2.toPath.comp p, by simpa [Nat.add_comm] using Nat.succ_le_succ hp,
        by simp [value, ho, score, hv, add_assoc]⟩

/-- Every walk of length at most `k` has total score bounded by `value w r k`. -/
theorem walk_score_le_value (r : V → ℚ) (k : ℕ) {a b : V} (p : Path a b)
    (hk : p.length ≤ k) : p.addWeight w + r b ≤ value w r k a := by
  induction k generalizing a b with
  | zero =>
    cases p with
    | nil => simp [value]
    | cons _ _ => simp at hk
  | succ k ih =>
    cases hh : p.length with
    | zero =>
      obtain rfl := p.eq_of_length_zero hh
      obtain rfl := (Path.length_eq_zero_iff p).mp hh
      simpa using terminal_le_value w r (k + 1) a
    | succ n =>
      obtain ⟨c, e, q, hq, rfl⟩ := p.eq_toPath_comp_of_length_eq_succ hh
      have he : w e + value w r k c ≤ value w r (k + 1) a :=
        score_le_relax w r (value w r k) a (some ⟨c, e⟩)
      simp only [Path.addWeight_comp, addWeight_toPath, add_assoc]
      linarith [ih q (by omega)]

/-- The terminal reward can be used to distinguish possible endpoints. -/
@[expose] def potential (terminal : V → ℚ) (i : V) : ℚ :=
  value w terminal (Fintype.card V - 1) i

/-- Under nonpositive simple circuits, every walk score is bounded by `potential`. -/
theorem walk_score_le_potential (r : V → ℚ) (hc : NonpositiveSimpleCircuits w)
    {a b : V} (p : Path a b) : p.addWeight w + r b ≤ potential w r a := by
  obtain ⟨q, hn, hq⟩ := exists_simple_ge w hc p
  have hcard := Path.vertices_length q ▸ hn.length_le_card
  exact (add_le_add hq le_rfl).trans
    (walk_score_le_value w r (Fintype.card V - 1) q (by omega))

/-- Under nonpositive simple circuits, `potential` satisfies the reduced-cost arc inequality. -/
theorem arc_le_potential_sub (r : V → ℚ) (hc : NonpositiveSimpleCircuits w)
    {a b : V} (e : a ⟶ b) : w e ≤ potential w r a - potential w r b := by
  obtain ⟨c, p, _, hval⟩ := value_attained w r (Fintype.card V - 1) b
  have hh := walk_score_le_potential w r hc (e.toPath.comp p)
  simp only [Path.addWeight_comp, addWeight_toPath, potential] at hh ⊢
  linarith

/-- Under nonpositive simple circuits, `potential` is attained by a simple path. -/
theorem potential_attained (r : V → ℚ) (hc : NonpositiveSimpleCircuits w) (a : V) :
    ∃ (b : V) (p : Path a b), p.vertices.Nodup ∧ potential w r a = p.addWeight w + r b := by
  obtain ⟨b, q, _, hq⟩ := value_attained w r (Fintype.card V - 1) a
  obtain ⟨p, hn, hp⟩ := exists_simple_ge w hc q
  exact ⟨b, p, hn, le_antisymm (hq.trans_le (add_le_add hp le_rfl))
    (walk_score_le_potential w r hc p)⟩

omit [Fintype V] [∀ i j : V, Fintype (i ⟶ j)] in
/-- Integer multiples of a common unit remain so after adding arc weights. -/
theorem weight_denominator (D : ℕ) (hd : ∀ {a b : V} (e : a ⟶ b),
    ∃ z : ℤ, (D : ℚ) * w e = z) {a b : V} (p : Path a b) :
    ∃ z : ℤ, (D : ℚ) * p.addWeight w = z := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | cons p e ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨n, he⟩ := hd e
    exact ⟨z + n, by simp [mul_add, hz, he]⟩

omit [Fintype V] [∀ i j : V, Fintype (i ⟶ j)] in
/-- The absolute weight of a walk is bounded by its length times a uniform arc-weight bound. -/
theorem abs_weight_le (C : ℚ) (hb : ∀ {a b : V} (e : a ⟶ b), |w e| ≤ C)
    {a b : V} (p : Path a b) : |p.addWeight w| ≤ (p.length : ℚ) * C := by
  induction p with
  | nil => simp
  | cons p e ih =>
    simp only [Path.addWeight_cons, Path.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (hb e))

/-- Zero-terminal potentials are bounded in magnitude by `(|V| - 1) * C`. -/
theorem potential_abs_le (C : ℚ) (hC : 0 ≤ C)
    (hb : ∀ {a b : V} (e : a ⟶ b), |w e| ≤ C) (a : V) :
    |potential w 0 a| ≤ ((Fintype.card V - 1 : ℕ) : ℚ) * C := by
  obtain ⟨b, p, hp, h⟩ := value_attained w 0 (Fintype.card V - 1) a
  rw [potential, h, Pi.zero_apply, add_zero]
  exact (abs_weight_le w C hb p).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hC)

/-- Zero-terminal potentials inherit any common denominator `D` of the arc weights. -/
theorem potential_denominator (D : ℕ) (hd : ∀ {a b : V} (e : a ⟶ b),
    ∃ z : ℤ, (D : ℚ) * w e = z) (a : V) : ∃ z : ℤ, (D : ℚ) * potential w 0 a = z := by
  obtain ⟨b, p, _, h⟩ := value_attained w 0 (Fintype.card V - 1) a
  simpa [potential, h] using weight_denominator w D hd p

/-- The dummy vertex fixes the additive constant in the prices. -/
@[expose] def normalized (dummy v : V) : ℚ := potential w 0 v - potential w 0 dummy

/-- Normalized potentials satisfy the arc reduced-cost inequality. -/
theorem normalized_arc (hc : NonpositiveSimpleCircuits w) (dummy : V)
    {a b : V} (e : a ⟶ b) : w e ≤ normalized w dummy a - normalized w dummy b := by
  simpa [normalized] using arc_le_potential_sub w 0 hc e

/-- Opposite arcs of negated weight are tight under normalized potentials. -/
theorem normalized_tight (hc : NonpositiveSimpleCircuits w) (dummy : V)
    {a b : V} (e : a ⟶ b) (back : b ⟶ a) (hback : w back = -w e) :
    w e = normalized w dummy a - normalized w dummy b := by
  linarith [normalized_arc w hc dummy e, normalized_arc w hc dummy back]

/-- Normalized potentials inherit any common denominator `D` of the arc weights. -/
theorem normalized_denominator (D : ℕ) (hd : ∀ {a b : V} (e : a ⟶ b),
    ∃ z : ℤ, (D : ℚ) * w e = z) (dummy a : V) :
    ∃ z : ℤ, (D : ℚ) * normalized w dummy a = z := by
  obtain ⟨z, hz⟩ := potential_denominator w D hd a
  obtain ⟨n, hn⟩ := potential_denominator w D hd dummy
  exact ⟨z - n, by simp [normalized, mul_sub, hz, hn]⟩

/-- Normalized potentials are bounded in magnitude by `2 * |V| * C`. -/
theorem normalized_abs_le (C : ℚ) (hC : 0 ≤ C)
    (hb : ∀ {a b : V} (e : a ⟶ b), |w e| ≤ C) (dummy a : V) :
    |normalized w dummy a| ≤ 2 * (Fintype.card V : ℚ) * C := by
  have hs : ((Fintype.card V - 1 : ℕ) : ℚ) * C ≤ (Fintype.card V : ℚ) * C :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (Fintype.card V) 1) hC
  unfold normalized
  linarith [potential_abs_le w C hC hb a, potential_abs_le w C hC hb dummy,
    abs_sub (potential w 0 a) (potential w 0 dummy)]

omit [Fintype V] [∀ i j : V, Fintype (i ⟶ j)] in
/-- A feasible potential is sharp on a maximizing simple path to every reachable target.
A large reward on the target ensures that stopping elsewhere cannot win. -/
theorem exists_tight_path [Finite V] [∀ i j : V, Finite (i ⟶ j)]
    (hc : NonpositiveSimpleCircuits w) (C : ℚ) (hC : 0 ≤ C)
    (hb : ∀ {a b : V} (e : a ⟶ b), |w e| ≤ C) {s t : V} (route : Path s t) :
    ∃ (π : V → ℚ) (q : Path s t), q.vertices.Nodup ∧
      (∀ {a b : V} (e : a ⟶ b), w e ≤ π a - π b) ∧ q.addWeight w = π s - π t ∧
      ∀ p : Path s t, p.addWeight w ≤ q.addWeight w := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : ∀ i j : V, Fintype (i ⟶ j) := fun i j => Fintype.ofFinite (i ⟶ j)
  let B : ℚ := (Fintype.card V : ℚ) * C
  let r (v : V) : ℚ := if v = t then 2 * B + 1 else 0
  have hl {a b : V} (p : Path a b) (hp : p.vertices.Nodup) : |p.addWeight w| ≤ B := by
    have := Path.vertices_length p ▸ hp.length_le_card
    exact (abs_weight_le w C hb p).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : p.length ≤ Fintype.card V)) hC)
  have rootMax {a : V} (fromA : Path a t) : ∃ p : Path a t,
      p.vertices.Nodup ∧ potential w r a = p.addWeight w + (2 * B + 1) := by
    obtain ⟨q, hq, _⟩ := exists_simple_ge w hc fromA
    obtain ⟨b, p, hp, heq⟩ := potential_attained w r hc a
    have hq' := walk_score_le_potential w r hc q
    have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hC
    by_cases hbt : b = t
    · subst b
      exact ⟨p, hp, by simpa [r] using heq⟩
    · simp only [r, ite_true, ite_eq_right hbt, add_zero] at hq' heq
      linarith [(abs_le.mp (hl q hq)).1, (abs_le.mp (hl p hp)).2]
  obtain ⟨ps, hs, hps⟩ := rootMax route
  obtain ⟨pt, _, hpt⟩ := rootMax (Path.nil : Path t t)
  have hbonus : 2 * B + 1 ≤ potential w r t := by
    simpa [potential, r] using terminal_le_value w r (Fintype.card V - 1) t
  refine ⟨potential w r, ps, hs, fun e => arc_le_potential_sub w r hc e,
    by linarith [closed_nonpositive w hc pt], fun p => ?_⟩
  have hh := walk_score_le_potential w r hc p
  simp only [r, ite_true] at hh
  linarith

/-- Tabulating the Bellman layers shares each previous entry across outgoing arcs. -/
@[expose] def table {n : ℕ} [Quiver (Fin n)] [∀ i j : Fin n, Fintype (i ⟶ j)]
    (cost : ∀ {i j : Fin n}, (i ⟶ j) → ℚ) (r : Fin n → ℚ) : ℕ → Vector ℚ n
  | 0 => Vector.ofFn r
  | k + 1 =>
      let previous := table cost r k
      Vector.ofFn (relax cost r (fun i => previous[i.val]))

/-- Every entry of the tabulated Bellman layer equals `value`. -/
theorem table_correct {n : ℕ} [Quiver (Fin n)] [∀ i j : Fin n, Fintype (i ⟶ j)]
    (cost : ∀ {i j : Fin n}, (i ⟶ j) → ℚ) (r : Fin n → ℚ) (k : ℕ) (i : Fin n) :
    (table cost r k)[i.val] = value cost r k i := by
  induction k generalizing i with
  | zero => simp [table, value]
  | succ k ih => simpa [table, value] using congrArg (relax cost r · i) (funext ih)

end Finite

/-- A repeated vertex permits a strictly shorter walk to the same endpoint. -/
theorem exists_shorter_ge (hc : NonpositiveSimpleCircuits w) {a b : V} (p : Path a b)
    (hn : ¬p.vertices.Nodup) :
    ∃ q : Path a b, q.length < p.length ∧ p.addWeight w ≤ q.addWeight w := by
  classical
  induction p with
  | nil => simp at hn
  | @cons b c p e ih =>
    by_cases hp : p.vertices.Nodup
    · have hc' : c ∈ p.vertices := by_contra fun h => hn (List.Nodup.concat h hp)
      obtain ⟨q, tail, rfl⟩ := p.exists_eq_comp_of_mem_vertices hc'
      have hh := hc tail e (List.nodup_append.mp (Path.vertices_comp q tail ▸ hp)).2.1
      simp only [Path.length_cons, Path.length_comp, Path.addWeight_comp,
        Path.addWeight_cons] at hh ⊢
      exact ⟨q, by omega, by linarith⟩
    · obtain ⟨q, hq, hw⟩ := ih hp
      exact ⟨q.cons e, by simpa using hq, by simpa using add_le_add_right hw (w e)⟩

/-- The value and number of arcs are stored alongside the witness so comparisons need no
path scan. -/
structure Plan (r : V → ℚ) (i : V) where
  /-- Terminal vertex of the walk. -/
  finish : V
  /-- Witness walk from `i` to `finish`. -/
  path : Path i finish
  /-- Cached total score `path.addWeight w + r finish`. -/
  total : ℚ
  /-- Cached arc count `path.length`. -/
  steps : ℕ
  /-- Specification tying `total` to the walk weight and terminal reward. -/
  total_spec : total = path.addWeight w + r finish
  /-- Specification tying `steps` to the walk length. -/
  steps_spec : steps = path.length

/-- Lexicographic key preferring larger total score and, on ties, fewer steps. -/
@[expose] def rank (total : ℚ) (steps : ℕ) : ℚ ×ₗ OrderDual ℕ :=
  toLex (total, OrderDual.toDual steps)

/-- Unfolding the lexicographic order on `rank`. -/
theorem rank_le {x y : ℚ} {i j : ℕ} :
    rank x i ≤ rank y j ↔ x < y ∨ x = y ∧ j ≤ i := by
  simp [rank, Prod.Lex.toLex_le_toLex]

private theorem rank_add {x y : ℚ} {i j : ℕ} (hz : rank x i ≤ rank y j) (w' : ℚ) :
    rank (w' + x) (1 + i) ≤ rank (w' + y) (1 + j) := by
  rw [rank_le] at hz ⊢
  rcases hz with h | ⟨rfl, h⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨rfl, by omega⟩

namespace Plan

variable {w} {r : V → ℚ} {i j : V}

/-- The zero-arc plan that terminates immediately at `i`. -/
@[expose] def stop (w : ∀ {i j : V}, (i ⟶ j) → ℚ) (r : V → ℚ) (i : V) : Plan w r i :=
  ⟨i, .nil, r i, 0, by simp, rfl⟩

/-- Prepend an outgoing arc `e : i ⟶ j` to a plan starting at `j`. -/
@[expose] def prepend (e : i ⟶ j) (p : Plan w r j) : Plan w r i where
  finish := p.finish
  path := e.toPath.comp p.path
  total := w e + p.total
  steps := 1 + p.steps
  total_spec := by rw [p.total_spec, Path.addWeight_comp, addWeight_toPath, add_assoc]
  steps_spec := by rw [p.steps_spec, Path.length_comp, Path.length_toPath]

/-- Lexicographic comparison key of a plan (higher score, then fewer steps). -/
@[expose] def key (p : Plan w r i) : ℚ ×ₗ OrderDual ℕ := rank p.total p.steps

/-- A fixed input ordering resolves all remaining ties. -/
@[expose] def pick (first : Plan w r i) (rest : List (Plan w r i)) : Plan w r i :=
  ((first :: rest).argmax key).getD first

private theorem pick_argmax (first : Plan w r i) (rest : List (Plan w r i)) :
    pick first rest ∈ (first :: rest).argmax key := by
  cases h : (first :: rest).argmax key with
  | none => simp at h
  | some x => simp [pick, h]

private theorem le_pick {first x : Plan w r i} {rest : List (Plan w r i)}
    (hx : x ∈ first :: rest) : key x ≤ key (pick first rest) :=
  List.le_of_mem_argmax hx (pick_argmax first rest)

/-- Instrument the scan of a nonempty list. Its second component counts lexicographic
comparisons. -/
@[expose] def scan (first : Plan w r i) : List (Plan w r i) → Plan w r i × ℕ
  | [] => (first, 0)
  | next :: rest =>
    let ⟨best, checks⟩ := scan next rest
    (if first.key < best.key then best else first, checks + 1)

/-- The instrumented scan returns `pick` and performs one comparison per tail element. -/
theorem scan_eq (first : Plan w r i) (rest : List (Plan w r i)) :
    scan first rest = (pick first rest, rest.length) := by
  induction rest generalizing first with
  | nil => simp [scan, pick]
  | cons next rest ih =>
    have hm : (next :: rest).argmax key = some (pick next rest) := pick_argmax next rest
    rw [scan, ih, List.length_cons]
    conv_rhs => rw [pick, List.argmax_cons, hm]
    by_cases h : first.key < (pick next rest).key <;> simp [h]

end Plan

/-- A cached layer indexed by vertices with the dependent path origin preserved. -/
structure Layer {n : ℕ} (T : Fin n → Type*) where
  /-- Stored dependent entries paired with their vertex indices. -/
  entries : Vector (Σ i, T i) n
  /-- Invariant that entry `i` carries index `i`. -/
  origin : ∀ i : Fin n, entries[i.val].1 = i

/-- Build a `Layer` on `Fin n` by tabulating `f`. -/
@[expose] def Layer.ofFn {n : ℕ} {T : Fin n → Type*} (f : (i : Fin n) → T i) : Layer T where
  entries := Vector.ofFn (fun i => ⟨i, f i⟩)
  origin i := by simp

/-- Read entry `i` from a `Layer` on `Fin n`, transporting across `origin`. -/
@[expose] def Layer.get {n : ℕ} {T : Fin n → Type*} (t : Layer T) (i : Fin n) : T i :=
  (t.origin i) ▸ t.entries[i.val].2

/-- Reading from `Layer.ofFn f` recovers `f`. -/
@[simp] theorem Layer.get_ofFn {n : ℕ} {T : Fin n → Type*} (f : (i : Fin n) → T i)
    (i : Fin n) : (Layer.ofFn f).get i = f i := by
  have getSnd {pair : Σ j, T j} {x : T i} (hp : pair = ⟨i, x⟩) (hi : pair.1 = i) :
      hi ▸ pair.2 = x := by
    subst pair
    rfl
  exact getSnd (by simp [Layer.ofFn]) ((Layer.ofFn f).origin i)

/-- Use an explicit numbering to tabulate dependent rows on an arbitrary finite vertex type. -/
@[expose] def Layer.tabulate {V : Type*} {n : ℕ} (index : V ≃ Fin n) {T : V → Type*}
    (f : (i : V) → T i) : Layer (fun j => T (index.symm j)) :=
  Layer.ofFn fun j => f (index.symm j)

/-- Look up vertex `i` in a layer indexed via `index : V ≃ Fin n`. -/
@[expose] def Layer.lookup {V : Type*} {n : ℕ} (index : V ≃ Fin n) {T : V → Type*}
    (layer : Layer (fun j => T (index.symm j))) (i : V) : T i :=
  (index.symm_apply_apply i) ▸ layer.get (index i)

/-- Looking up a vertex in `Layer.tabulate index f` recovers `f`. -/
@[simp] theorem Layer.lookup_tabulate {V : Type*} {n : ℕ} (index : V ≃ Fin n)
    {T : V → Type*} (f : (i : V) → T i) (i : V) :
    Layer.lookup index (Layer.tabulate index f) i = f i := by
  refine eq_of_heq ((eqRec_heq _ _).trans ?_)
  rw [Layer.tabulate, Layer.get_ofFn, index.symm_apply_apply]

section Reconstruction

variable {n : ℕ} (index : V ≃ Fin n)
variable (cost : ∀ {i j : V}, (i ⟶ j) → ℚ) (r : V → ℚ)
variable (out : (i : V) → List (Σ j : V, i ⟶ j))

/-- The witness DP stores one row per vertex. A row selects the best of stopping and taking
one listed arc followed by the previously computed row at its head. -/
@[expose] def plans : ℕ → Layer (fun j => Plan cost r (index.symm j))
  | 0 => Layer.tabulate index (Plan.stop cost r)
  | k + 1 =>
    let previous := plans k
    Layer.tabulate index fun i => Plan.pick (Plan.stop cost r i)
      ((out i).map (fun je => Plan.prepend je.2 (Layer.lookup index previous je.1)))

/-- Every plan stored in layer `k` uses at most `k` arcs. -/
theorem plans_steps_le (k : ℕ) (i : V) :
    (Layer.lookup index (plans index cost r out k) i).steps ≤ k := by
  induction k generalizing i with
  | zero => simp [plans, Plan.stop]
  | succ k ih =>
    simp only [plans, Layer.lookup_tabulate]
    set opts := (out i).map (fun je =>
      Plan.prepend je.2 (Layer.lookup index (plans index cost r out k) je.1))
    rcases List.mem_cons.mp (List.argmax_mem (Plan.pick_argmax (Plan.stop cost r i) opts)) with
      hs | hs
    · rw [hs]
      simp [Plan.stop]
    · obtain ⟨⟨j, e⟩, _, he⟩ := List.mem_map.mp hs
      rw [← he]
      have := ih j
      simp only [Plan.prepend]
      omega

private theorem plans_path_length_le (k : ℕ) (a : V) :
    (Layer.lookup index (plans index cost r out k) a).path.length ≤ k :=
  (Layer.lookup index (plans index cost r out k) a).steps_spec ▸ plans_steps_le index cost r out k a

/-- Every walk of length at most `k` has lexicographic key bounded by the chosen plan in
layer `k`. -/
theorem plans_optimal
    (hout : ∀ {i j : V} (e : i ⟶ j), (⟨j, e⟩ : Σ z : V, i ⟶ z) ∈ out i)
    (k : ℕ) {a b : V} (p : Path a b) (hk : p.length ≤ k) :
    rank (p.addWeight cost + r b) p.length ≤
      Plan.key (Layer.lookup index (plans index cost r out k) a) := by
  induction k generalizing a b with
  | zero =>
    cases p with
    | nil => simp [plans, Plan.key, Plan.stop]
    | cons _ _ => simp at hk
  | succ k ih =>
    simp only [plans, Layer.lookup_tabulate]
    cases hh : p.length with
    | zero =>
      obtain rfl := p.eq_of_length_zero hh
      obtain rfl := (Path.length_eq_zero_iff p).mp hh
      simpa [Plan.key, Plan.stop] using
        Plan.le_pick (first := Plan.stop cost r a) List.mem_cons_self
    | succ l =>
      obtain ⟨j, e, q, hq, rfl⟩ := p.eq_toPath_comp_of_length_eq_succ hh
      have hm : Plan.prepend e (Layer.lookup index (plans index cost r out k) j) ∈
          Plan.stop cost r a :: ((out a).map (fun je =>
            Plan.prepend je.2 (Layer.lookup index (plans index cost r out k) je.1))) :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨j, e⟩, hout e, rfl⟩)
      have hstep : rank ((e.toPath.comp q).addWeight cost + r b) (l + 1) ≤
          Plan.key (Plan.prepend e (Layer.lookup index (plans index cost r out k) j)) := by
        simpa [Plan.key, Plan.prepend, add_assoc, hq, Nat.add_comm] using
          rank_add (ih q (by omega)) (cost e)
      exact le_trans hstep (Plan.le_pick hm)

/-- The tie rule selects a simple route even when nonpositive circuits of weight zero exist. -/
theorem plans_simple
    (hout : ∀ {i j : V} (e : i ⟶ j), (⟨j, e⟩ : Σ z : V, i ⟶ z) ∈ out i)
    (hc : NonpositiveSimpleCircuits cost) (k : ℕ) (a : V) :
    (Layer.lookup index (plans index cost r out k) a).path.vertices.Nodup := by
  let chosen := Layer.lookup index (plans index cost r out k) a
  by_contra hn
  obtain ⟨q, hlen, hw⟩ := exists_shorter_ge cost hc chosen.path hn
  have h := plans_optimal index cost r out hout k q
    (hlen.le.trans (plans_path_length_le index cost r out k a))
  rw [Plan.key, rank_le, chosen.steps_spec, chosen.total_spec] at h
  rcases h with h | ⟨_, h⟩
  · linarith
  · omega

/-- The internally stored rational is exactly the bounded-horizon Bellman value. -/
theorem plans_total_eq_value [Fintype V] [∀ i j : V, Fintype (i ⟶ j)]
    (hout : ∀ {i j : V} (e : i ⟶ j), (⟨j, e⟩ : Σ z : V, i ⟶ z) ∈ out i)
    (k : ℕ) (a : V) :
    (Layer.lookup index (plans index cost r out k) a).total = value cost r k a := by
  let chosen := Layer.lookup index (plans index cost r out k) a
  refine le_antisymm
    (chosen.total_spec ▸ walk_score_le_value cost r k chosen.path
      (plans_path_length_le index cost r out k a)) ?_
  obtain ⟨b, q, hq, hval⟩ := value_attained cost r k a
  have h := plans_optimal index cost r out hout k q hq
  rw [Plan.key, rank_le, ← hval] at h
  exact h.elim LT.lt.le fun z => z.1.le

/-- Each row examines the immediate stop and the listed outgoing arcs once. The comparison
count is one per arc, including a repeated arc if the input explicitly lists it twice. -/
theorem row_scan_checks (k : ℕ) (i : V) :
    (Plan.scan (Plan.stop cost r i) ((out i).map (fun je =>
      Plan.prepend je.2 (Layer.lookup index (plans index cost r out k) je.1)))).2 =
      (out i).length := by
  simp [Plan.scan_eq]

/-- All scores stored in layer `k` use the common denominator of costs and terminal rewards. -/
theorem plans_denominator (D : ℕ)
    (hedge : ∀ {i j : V} (e : i ⟶ j), ∃ z : ℤ, (D : ℚ) * cost e = z)
    (hend : ∀ i, ∃ z : ℤ, (D : ℚ) * r i = z) (k : ℕ) (a : V) :
    ∃ z : ℤ, (D : ℚ) * (Layer.lookup index (plans index cost r out k) a).total = z := by
  let p := Layer.lookup index (plans index cost r out k) a
  obtain ⟨z, hz⟩ := weight_denominator cost D hedge p.path
  obtain ⟨c, hc⟩ := hend p.finish
  exact ⟨z + c, by rw [p.total_spec, mul_add, hz, hc, Int.cast_add]⟩

/-- Every total score stored in layer `k` has magnitude at most `k * C + R`. -/
theorem plans_abs_total_le (C R : ℚ) (hC : 0 ≤ C)
    (hedge : ∀ {i j : V} (e : i ⟶ j), |cost e| ≤ C) (hend : ∀ i, |r i| ≤ R)
    (k : ℕ) (a : V) :
    |(Layer.lookup index (plans index cost r out k) a).total| ≤ (k : ℚ) * C + R := by
  let p := Layer.lookup index (plans index cost r out k) a
  rw [p.total_spec]
  exact (abs_add_le _ _).trans (add_le_add ((abs_weight_le cost C hedge p.path).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast plans_path_length_le index cost r out k a) hC))
    (hend _))

end Reconstruction

end Potentials

/-! ## Targeted Bellman Potentials for Augmenting Paths -/

namespace Augment

open Quiver
open Potentials

variable {V : Type*} [Quiver V] (w : ∀ {u v : V}, (u ⟶ v) → ℚ)

/-- A feasible arc potential bounds every path by telescoping. -/
theorem path_le_drop {π : V → ℚ}
    (hπ : ∀ {u v : V} (a : u ⟶ v), w a ≤ π u - π v) {s t : V} (p : Path s t) :
    p.addWeight w ≤ π s - π t := by
  induction p with
  | nil => simp
  | cons p e ih => simp only [Path.addWeight_cons]; linarith only [ih, hπ e]

/-- Existence of a feasible potential implies that every simple circuit has nonpositive weight. -/
theorem nonpositive_of_potential {π : V → ℚ}
    (hπ : ∀ {u v : V} (a : u ⟶ v), w a ≤ π u - π v) : NonpositiveSimpleCircuits w := by
  intro u v p e _
  simpa using path_le_drop w hπ (p.cons e)

section Finite

variable [DecidableEq V] [Fintype V] [∀ i j : V, Fintype (i ⟶ j)]

/-- The payoff for finishing at the target exceeds the loss on a known path to it. -/
@[expose] def targetReward (π : V → ℚ) {s t : V} (reference : Path s t) (v : V) : ℚ :=
  π v + if v = t then π s - π t - reference.addWeight w + 1 else 0

/-- Longest-walk Bellman potential induced by `targetReward`. -/
@[expose] def targetedPotential (π : V → ℚ) {s t : V} (reference : Path s t) : V → ℚ :=
  potential w (targetReward w π reference)

/-- Every maximizing terminal-reward path from `s` ends at `t` and saturates its potential
bound. -/
theorem target_attainment (π : V → ℚ)
    (hπ : ∀ {u v : V} (a : u ⟶ v), w a ≤ π u - π v) {s t : V} (reference : Path s t)
    {u : V} (p : Path s u)
    (hp : targetedPotential w π reference s = p.addWeight w + targetReward w π reference u) :
    u = t ∧
      p.addWeight w = targetedPotential w π reference s - targetedPotential w π reference t := by
  dsimp only [targetedPotential] at hp ⊢
  let B := π s - π t - reference.addWeight w + 1
  let r := targetReward w π reference
  have hc : NonpositiveSimpleCircuits w := nonpositive_of_potential w hπ
  have Bpos : 0 < B := by linarith [path_le_drop w hπ reference]
  have rt : r t = π t + B := by simp [r, B, targetReward]
  have qtarget : potential w r t = π t + B := by
    obtain ⟨v, z, _, hz⟩ := potential_attained w r hc t
    have hupper : r v ≤ π v + B := by by_cases h : v = t <;> simp [r, targetReward, h, B, Bpos.le]
    have hlower : π t + B ≤ potential w r t := by
      simpa [rt] using walk_score_le_potential w r hc (Path.nil : Path t t)
    linarith [path_le_drop w hπ z]
  have forced : π s < potential w r s := by
    have h := walk_score_le_potential w r hc reference
    rw [rt] at h
    linarith
  have hu : u = t := by
    by_contra ne
    have hru : r u = π u := by simp [r, targetReward, ne]
    linarith [path_le_drop w hπ p]
  subst hu
  exact ⟨rfl, by linarith⟩

/-- A maximum-weight simple augmenting path has zero slack under a feasible residual potential.
The target reward forces the bounded-horizon Bellman optimization to end at the requested
sink. -/
theorem targeted_path (π : V → ℚ)
    (hπ : ∀ {u v : V} (a : u ⟶ v), w a ≤ π u - π v) {s t : V} (reference : Path s t) :
    (∀ {u v : V} (a : u ⟶ v), w a ≤ targetedPotential w π reference u -
        targetedPotential w π reference v) ∧
    ∃ p : Path s t, p.vertices.Nodup ∧ p.addWeight w = targetedPotential w π reference s -
        targetedPotential w π reference t := by
  have hc : NonpositiveSimpleCircuits w := nonpositive_of_potential w hπ
  refine ⟨fun a => arc_le_potential_sub w _ hc a, ?_⟩
  obtain ⟨u, p, simple, hp⟩ := potential_attained w (targetReward w π reference) hc s
  obtain ⟨rfl, tight⟩ := target_attainment w π hπ reference p hp
  exact ⟨p, simple, tight⟩

end Finite

/-- The same path is maximum even among walks with repetitions. -/
theorem optimal_of_tight {π : V → ℚ}
    (hπ : ∀ {u v : V} (a : u ⟶ v), w a ≤ π u - π v) {s t : V} (p : Path s t)
    (hp : p.addWeight w = π s - π t) (q : Path s t) : q.addWeight w ≤ p.addWeight w :=
  hp ▸ path_le_drop w hπ q

end Augment

/-! ## Rational Grid and Bit-Length Bounds for Transshipment -/

namespace NumberBounds

open Quiver
open Potentials
open Augment

/-- A rational `x` lies on the `(1 / D)` integer grid if `D * x` is an integer. -/
@[expose] def OnGrid (D : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (D : ℚ) * x = z

/-- Zero lies on every integer grid. -/
theorem grid_zero (D : ℕ) : OnGrid D 0 := ⟨0, by simp⟩

/-- One lies on every integer grid. -/
theorem grid_one (D : ℕ) : OnGrid D 1 := ⟨Int.ofNat D, by simp⟩

/-- Sums of grid rationals remain on the same grid. -/
theorem OnGrid.add {D : ℕ} {x y : ℚ} (hx : OnGrid D x) (hy : OnGrid D y) :
    OnGrid D (x + y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, by simp [mul_add, ha, hb]⟩

/-- Negating a grid rational keeps it on the same grid. -/
theorem OnGrid.neg {D : ℕ} {x : ℚ} (hx : OnGrid D x) : OnGrid D (-x) := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨-a, by simp [ha]⟩

/-- The absolute value of a grid rational remains on the same grid. -/
theorem OnGrid.abs {D : ℕ} {x : ℚ} (hx : OnGrid D x) : OnGrid D |x| := by
  rcases le_total 0 x with h | h
  · simpa [abs_of_nonneg h] using hx
  · simpa [abs_of_nonpos h] using hx.neg

/-- For positive `D`, lying on the `(1 / D)` grid is equivalent to `x.den ∣ D`. -/
theorem grid_iff_den_dvd {D : ℕ} (hD : 0 < D) (x : ℚ) :
    OnGrid D x ↔ x.den ∣ D := by
  constructor
  · rintro ⟨z, hz⟩
    have heq : x = Rat.divInt z (D : ℤ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (by exact_mod_cast hD.ne'), mul_comm]
      exact hz
    exact_mod_cast heq ▸ Rat.den_dvd z (D : ℤ)
  · rintro ⟨k, hk⟩
    have he := (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp x.num_div_den
    exact ⟨x.num * (k : ℤ), by
      simp only [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, he]
      ring⟩

/-- A magnitude bound `|x| ≤ B` implies `|x.num| ≤ B * x.den`. -/
theorem numerator_le_of_abs_le {x : ℚ} {B : ℕ} (hb : |x| ≤ B) :
    x.num.natAbs ≤ B * x.den := by
  have he := (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp x.num_div_den
  have h := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℚ) x.den)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) x.den), ← abs_mul, ← he, ← Int.cast_abs,
    ← Nat.cast_natAbs] at h
  exact_mod_cast h

/-- Reduced numerator and denominator encoding length on a fixed grid. -/
theorem ratBits_grid {D B : ℕ} {x : ℚ} (hD : 0 < D) (hx : OnGrid D x) (hb : |x| ≤ B) :
    RAM.ratBits x ≤ 3 + B.size + 2 * D.size := by
  have hd := Nat.le_of_dvd hD ((grid_iff_den_dvd hD x).mp hx)
  have h1 := (Nat.log2_le_size x.num.natAbs).trans
    ((Nat.size_le_size ((numerator_le_of_abs_le hb).trans (Nat.mul_le_mul_left B hd))).trans
      (Nat.size_mul_le B D))
  have h2 := (Nat.log2_le_size x.den).trans (Nat.size_le_size hd)
  unfold RAM.ratBits
  omega

variable {V : Type*} [Quiver V] (w : ∀ {a b : V}, (a ⟶ b) → ℚ)

/-- At the target the previous target potential cancels. All other terminal
values are copied, so a zero-cost direct path gives at most one added unit. -/
theorem targetReward_at [DecidableEq V] (π : V → ℚ) {s t : V} (ref : Path s t) :
    targetReward w π ref t = π s - ref.addWeight w + 1 := by
  simp only [targetReward, ite_true]
  ring

/-- A zero-cost reference path keeps `targetReward` on the same `(1 / D)` grid as `π`. -/
theorem terminal_grid_of_direct [DecidableEq V] {D : ℕ} (π : V → ℚ)
    (hg : ∀ v, OnGrid D (π v)) {s t : V} (ref : Path s t) (h0 : ref.addWeight w = 0)
    (v : V) : OnGrid D (targetReward w π ref v) := by
  by_cases h : v = t
  · simpa [h, targetReward_at, h0] using (hg s).add (grid_one D)
  · simpa [targetReward, h] using hg v

/-- A zero-cost reference path increases the maximum potential magnitude by at most `1`. -/
theorem terminal_abs_of_direct [DecidableEq V] {U : ℚ} (π : V → ℚ)
    (hg : ∀ v, |π v| ≤ U) {s t : V} (ref : Path s t) (h0 : ref.addWeight w = 0)
    (v : V) : |targetReward w π ref v| ≤ U + 1 := by
  by_cases h : v = t
  · simpa [h, targetReward_at, h0] using
      (abs_add_le (π s) 1).trans (by simpa using add_le_add_right (hg s) 1)
  · rw [targetReward, ite_eq_right h, add_zero]
    linarith [hg v]

variable [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]

/-- Every intermediate Bellman value at round `k` has magnitude at most `k * C + U`. -/
theorem intermediate_abs {C U : ℚ} (hC : 0 ≤ C)
    (hc : ∀ {a b : V} (e : a ⟶ b), |w e| ≤ C)
    (r : V → ℚ) (hr : ∀ v, |r v| ≤ U) (k : ℕ) (v : V) :
    |value w r k v| ≤ (k : ℚ) * C + U := by
  obtain ⟨j, p, hp, he⟩ := value_attained w r k v
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add ((abs_weight_le w C hc p).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hC)) (hr j))

/-- Every intermediate Bellman value stays on the common `(1 / D)` grid of arc weights and
terminal rewards. -/
theorem intermediate_grid {D : ℕ} (hc : ∀ {a b : V} (e : a ⟶ b), OnGrid D (w e))
    (r : V → ℚ) (hr : ∀ v, OnGrid D (r v)) (k : ℕ) (v : V) : OnGrid D (value w r k v) := by
  obtain ⟨j, p, _, he⟩ := value_attained w r k v
  rw [he]
  exact OnGrid.add (weight_denominator w D hc p) (hr j)

end NumberBounds

/-! ## Execution Counts and Rational Register Sizes for the Bellman Table -/

namespace Potentials
namespace Cost

open Quiver
open scoped BigOperators

variable {V : Type*} [Quiver V] {n : ℕ} (index : V ≃ Fin n)

/-- Each vertex owns a materialized list of its outgoing arcs in input order. -/
abbrev Rows := Layer (fun j : Fin n => List (Σ b : V, index.symm j ⟶ b))

/-- Constructing this table evaluates the supplied adjacency list once for each vertex. -/
@[expose] def prepare (out : (a : V) → List (Σ b : V, a ⟶ b)) : Rows index :=
  Layer.tabulate index out

/-- Look up the materialized outgoing-arc list of vertex `a`. -/
@[expose] def outgoing (rows : Rows index) (a : V) : List (Σ b : V, a ⟶ b) :=
  Layer.lookup (T := fun i => List (Σ j : V, i ⟶ j)) index rows a

/-- Looking up outgoing arcs in `prepare index out` recovers `out`. -/
@[simp] theorem outgoing_prepare (out : (a : V) → List (Σ b : V, a ⟶ b)) (a : V) :
    outgoing index (prepare index out) a = out a := Layer.lookup_tabulate index out a

/-- Dense input presents one optional arc for each ordered pair of numbered vertices. -/
@[expose] def denseRow (edge : (a b : V) → Option (a ⟶ b)) (a : V) : List (Σ b : V, a ⟶ b) :=
  (List.finRange n).filterMap fun j => (edge a (index.symm j)).map (fun e => ⟨index.symm j, e⟩)

/-- Materialize all dense adjacency lists into a `Rows` table. -/
@[expose] def prepareDense (edge : (a b : V) → Option (a ⟶ b)) : Rows index :=
  prepare index (denseRow index edge)

/-- Every arc present in `edge` appears in the corresponding row of `prepareDense`. -/
theorem dense_complete (edge : (a b : V) → Option (a ⟶ b)) {a b : V} (e : a ⟶ b)
    (he : edge a b = some e) : (⟨b, e⟩ : Σ z : V, a ⟶ z) ∈
      outgoing index (prepareDense index edge) a := by
  simp only [prepareDense, outgoing_prepare, denseRow, List.mem_filterMap]
  refine ⟨index b, List.mem_finRange _, ?_⟩
  rw [index.symm_apply_apply, he]
  rfl

/-- Each dense adjacency list has length at most `n`. -/
theorem denseRow_length_le (edge : (a b : V) → Option (a ⟶ b)) (a : V) :
    (denseRow index edge a).length ≤ n :=
  (List.length_filterMap_le ..).trans (by simp)

/-- Total number of stored outgoing-arc entries across all vertices. -/
@[expose] def arcCount (rows : Rows index) : ℕ :=
  ∑ j : Fin n, (outgoing index rows (index.symm j)).length

/-- A dense adjacency table contains at most `n * n` arc entries. -/
theorem dense_arcCount_le (edge : (a b : V) → Option (a ⟶ b)) :
    arcCount index (prepareDense index edge) ≤ n * n :=
  (Finset.sum_le_sum fun j _ => by
    simpa [prepareDense] using denseRow_length_le index edge (index.symm j)).trans (by simp)

/-- `visits` counts the individual list entries examined by the maximum scan. -/
structure RowResult where
  /-- Best score found across the stopping option and scanned arcs. -/
  best : ℚ
  /-- Number of outgoing list entries examined. -/
  visits : ℕ

/-- Instrumented maximum scan over a list of outgoing arcs, counting examined entries. -/
@[expose] def scan {E : Type*} (score : E → ℚ) (best : ℚ) : List E → RowResult
  | [] => ⟨best, 0⟩
  | e :: es =>
    let result := scan score (max best (score e)) es
    ⟨result.best, result.visits + 1⟩

/-- The scan visits every entry in the input list exactly once. -/
theorem scan_visits {E : Type*} (score : E → ℚ) (best : ℚ) (es : List E) :
    (scan score best es).visits = es.length := by
  induction es generalizing best <;> simp [scan, *]

/-- Characterization of upper bounds on the maximum value produced by `scan`. -/
theorem scan_le_iff {E : Type*} (score : E → ℚ) (best limit : ℚ) (es : List E) :
    (scan score best es).best ≤ limit ↔ best ≤ limit ∧ ∀ e ∈ es, score e ≤ limit := by
  induction es generalizing best with
  | nil => simp [scan]
  | cons e es ih => simp [scan, ih, and_assoc]

/-- Read vertex `v`'s rational value from a vector indexed via `index`. -/
@[expose] def read (values : Vector ℚ n) (v : V) : ℚ := values[(index v).val]

variable (w : ∀ {i j : V}, (i ⟶ j) → ℚ) (r : V → ℚ)

/-- Evaluate one Bellman relaxation row for vertex `i` against `previous`. -/
@[expose] def evaluateRow (rows : Rows index) (previous : Vector ℚ n) (i : V) : RowResult :=
  scan (fun je : Σ j : V, i ⟶ j => w je.2 + read index previous je.1)
    (r i) (outgoing index rows i)

/-- The counters accumulate the visits made by the row scans.
The table stores one rational per vertex and discards the preceding layer once consumed. -/
structure Run (n : ℕ) where
  /-- Current layer of Bellman values indexed by vertices. -/
  values : Vector ℚ n
  /-- Cumulative number of outgoing-arc visits performed. -/
  visits : ℕ
  /-- Cumulative number of vertex table entries written. -/
  written : ℕ

/-- Execute `k` instrumented Bellman layers over materialized adjacency lists `rows`. -/
@[expose] def execute (rows : Rows index) : ℕ → Run n
  | 0 => ⟨Vector.ofFn (fun j => r (index.symm j)), 0, n⟩
  | k + 1 =>
    let previous := execute rows k
    let results := Vector.ofFn fun j =>
      evaluateRow index w r rows previous.values (index.symm j)
    ⟨results.map RowResult.best, previous.visits + ∑ j : Fin n, results[j.val].visits,
      previous.written + n⟩

/-- Running `k` Bellman layers adds and compares one cost at each actual edge visit,
and writes exactly one output per vertex in the initial and subsequent layers. -/
theorem execute_counts (rows : Rows index) (k : ℕ) :
    (execute index w r rows k).visits = k * arcCount index rows ∧
    (execute index w r rows k).written = (k + 1) * n := by
  induction k with
  | zero => simp [execute]
  | succ k ih => simp [execute, evaluateRow, scan_visits, ih.1, ih.2, arcCount, Nat.succ_mul]

/-- Visit and table-write bounds for `k` Bellman layers on a dense adjacency table. -/
theorem dense_execute_counts (edge : (a b : V) → Option (a ⟶ b)) (k : ℕ) :
    (execute index w r (prepareDense index edge) k).visits ≤ k * (n * n) ∧
    (execute index w r (prepareDense index edge) k).written = (k + 1) * n := by
  obtain ⟨hv, hw⟩ := execute_counts index w r (prepareDense index edge) k
  exact ⟨hv ▸ Nat.mul_le_mul_left k (dense_arcCount_le index edge), hw⟩

/-- Materialize all longest-walk potentials in one table. Subsequent reads do no relaxations. -/
@[expose] def computedPotential (adj : Rows index) : Vector ℚ n :=
  (execute index w r adj (n - 1)).values

section Correctness
variable [Fintype V] [∀ i j : V, Fintype (i ⟶ j)]
variable (rows : Rows index)
variable (full : ∀ {i j : V} (e : i ⟶ j),
  (⟨j, e⟩ : Σ z : V, i ⟶ z) ∈ outgoing index rows i)

include full in
/-- When `rows` contains every outgoing arc, `evaluateRow` agrees with `relax`. -/
theorem evaluateRow_eq (prev : Vector ℚ n) (i : V) :
    (evaluateRow index w r rows prev i).best = relax w r (read index prev) i := by
  refine le_antisymm ((scan_le_iff ..).mpr ⟨score_le_relax _ _ _ _ none,
      fun je _ => score_le_relax _ _ _ _ (some je)⟩) (Finset.sup'_le _ _ fun o _ => ?_)
  have h := (scan_le_iff (fun je : Σ j : V, i ⟶ j => w je.2 + read index prev je.1)
    (r i) (evaluateRow index w r rows prev i).best (outgoing index rows i)).mp le_rfl
  cases o with
  | none => exact h.1
  | some o => exact h.2 o (full o.2)

include full in
/-- Reading the `k`-th executed Bellman layer recovers `value w r k`. -/
theorem execute_correct (k : ℕ) (a : V) :
    read index (execute index w r rows k).values a = value w r k a := by
  induction k generalizing a with
  | zero => simp [execute, read, value]
  | succ k ih =>
    simp only [read, execute, Vector.getElem_map, Vector.getElem_ofFn, value]
    rw [evaluateRow_eq index w r rows full]
    simpa using congrArg (relax w r · a) (funext ih)

include full in
/-- Reading `computedPotential` recovers the longest-walk `potential`. -/
theorem computedPotential_correct (a : V) :
    read index (computedPotential index w r rows) a = potential w r a := by
  have hn : Fintype.card V = n := (Fintype.card_congr index).trans (Fintype.card_fin _)
  simpa [computedPotential, potential, hn] using execute_correct index w r rows full (n - 1) a

end Correctness

/-- This instruments the same accumulator and comparison function used by `List.argmax`. -/
@[expose] def tracedArgmax {α β : Type*} [LinearOrder β] (key : α → β) (xs : List α) :
    Option α × ℕ :=
  xs.foldl (fun state x =>
    (List.argAux (fun x y => key y < key x) state.1 x,
      state.2 + if state.1.isSome then 1 else 0))
    (none, 0)

/-- On a nonempty list `a :: xs`, `tracedArgmax` returns `List.argmax` and `xs.length`
comparisons. -/
theorem tracedArgmax_eq {α β : Type*} [LinearOrder β] (key : α → β) (a : α) (xs : List α) :
    tracedArgmax key (a :: xs) = ((a :: xs).argmax key, xs.length) := by
  let cmp (x y : α) := key y < key x
  let step (s : Option α × ℕ) (x : α) :=
    (List.argAux cmp s.1 x, s.2 + if s.1.isSome then 1 else 0)
  have run (ys : List α) (best : α) (cnt : ℕ) :
      ys.foldl step (some best, cnt) =
        (ys.foldl (List.argAux cmp) (some best), cnt + ys.length) := by
    induction ys generalizing best cnt with
    | nil => simp
    | cons y ys ih =>
      by_cases h : key best < key y <;>
        simpa [step, cmp, List.argAux, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih (if key best < key y then y else best) (cnt + 1)
  simpa [tracedArgmax, List.argmax, step, cmp, List.argAux] using run xs a 0

/-- A witness table row uses exactly one real argmax comparison per outgoing arc. The first
(stopping) candidate initializes the accumulator for free. -/
theorem actual_argmax_count {α β : Type*} [LinearOrder β] (key : α → β) (a : α) (xs : List α) :
    (tracedArgmax key (a :: xs)).2 = xs.length := by rw [tracedArgmax_eq]

/-- Count one comparison for each non-stop candidate examined by the witness-producing table. -/
@[expose] def witnessComparisons (rows : Rows index) (K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, ∑ v : Fin n,
    (Plan.scan (Plan.stop w r (index.symm v)) ((outgoing index rows (index.symm v)).map
      (fun je => Plan.prepend je.2
        (Layer.lookup index (plans index w r (outgoing index rows) k) je.1)))).2

/-- Total witness-table comparisons over `K` rounds equal `K * arcCount index rows`. -/
theorem witnessComparisons_eq (rows : Rows index) (K : ℕ) :
    witnessComparisons index w r rows K = K * arcCount index rows := by
  simp [witnessComparisons, arcCount, Plan.scan_eq]

/-- The quiver represents walks by snoc. Prepending an arc to a cached route thus copies one
constructor per old arc, plus the new arc. This counts even candidates discarded at that row. -/
@[expose] def witnessNodes (rows : Rows index) (K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, ∑ v : Fin n,
    ((outgoing index rows (index.symm v)).map (fun je =>
      (Layer.lookup index (plans index w r (outgoing index rows) k) je.1).path.length + 1)).sum

private theorem sum_list_le {α : Type*} (xs : List α) (f : α → ℕ) (b : ℕ) (hf : ∀ x, f x ≤ b) :
    (xs.map f).sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (hf x) ih

/-- Total copied path nodes across `K` witness-table layers are at most
`K * (arcCount index rows * K)`. -/
theorem witnessNodes_le (rows : Rows index) (K : ℕ) :
    witnessNodes index w r rows K ≤ K * (arcCount index rows * K) := by
  unfold witnessNodes
  refine (Finset.sum_le_sum (g := fun _ => arcCount index rows * K) fun k hk => ?_).trans (by simp)
  rw [arcCount, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => sum_list_le _ _ K fun je =>
    Nat.succ_le_of_lt ((plans_path_length_le index w r (outgoing index rows) k je.1).trans_lt
      (Finset.mem_range.mp hk))

/-- Comparison and copied-node bounds for `K` witness-table layers on a dense adjacency table. -/
theorem witness_dense_bounds (edge : (a b : V) → Option (a ⟶ b)) (K : ℕ) :
    witnessComparisons index w r (prepareDense index edge) K ≤ K * (n * n) ∧
    witnessNodes index w r (prepareDense index edge) K ≤ K * ((n * n) * K) := by
  have h := dense_arcCount_le index edge
  exact ⟨(witnessComparisons_eq index w r _ K).le.trans (Nat.mul_le_mul_left _ h),
    (witnessNodes_le index w r _ K).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))⟩

/-- Reduced numerator and denominator widths when a common integer scale and magnitude are
known. -/
theorem rational_bits {q : ℚ} {D M : ℕ} (hD : 0 < D) (hgrid : ∃ z : ℤ, (D : ℚ) * q = z)
    (hmag : |q| ≤ (M : ℚ)) :
    q.den.size ≤ D.size ∧ q.num.natAbs.size ≤ M.size + D.size := by
  have hden := Nat.le_of_dvd hD ((NumberBounds.grid_iff_den_dvd hD q).mp hgrid)
  have hnum := (NumberBounds.numerator_le_of_abs_le hmag).trans (Nat.mul_le_mul_left M hden)
  exact ⟨Nat.size_le_size hden,
    (Nat.size_le_size hnum).trans (Nat.size_mul_le M D)⟩

/-- A score is the sum of at most `k` arc weights and one terminal reward. This bounds its
reduced numerator/denominator in bits, including scores evaluated for losing candidates. -/
theorem path_score_bits (D C R k : ℕ) (hD : 0 < D)
    (edgegrid : ∀ {i j : V} (e : i ⟶ j), ∃ z : ℤ, (D : ℚ) * w e = z)
    (endgrid : ∀ j, ∃ z : ℤ, (D : ℚ) * r j = z)
    (hedge : ∀ {i j : V} (e : i ⟶ j), |w e| ≤ (C : ℚ))
    (hend : ∀ j, |r j| ≤ (R : ℚ)) {a b : V} (p : Path a b) (hp : p.length ≤ k) :
    (p.addWeight w + r b).den.size ≤ D.size ∧
    (p.addWeight w + r b).num.natAbs.size ≤ k.size + C.size + R.size + D.size + 1 := by
  have hg : NumberBounds.OnGrid D (p.addWeight w + r b) :=
    NumberBounds.OnGrid.add (weight_denominator w D edgegrid p) (endgrid b)
  have hm : |p.addWeight w + r b| ≤ ((k * C + R : ℕ) : ℚ) := by
    simp only [Nat.cast_add, Nat.cast_mul]
    exact (abs_add_le _ _).trans (add_le_add ((abs_weight_le w C hedge p).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (Nat.cast_nonneg _))) (hend b))
  obtain ⟨hd, hn⟩ := rational_bits hD hg hm
  have := Nat.size_add_le (k * C) R
  have := Nat.size_mul_le k C
  exact ⟨hd, by omega⟩

/-- The path length used to break score ties fits in the binary size of the current layer. -/
theorem tieLength_bits (rows : Rows index) (k : ℕ) (a : V) :
    (Layer.lookup index (plans index w r (outgoing index rows) k) a).steps.size ≤ k.size :=
  Nat.size_le_size (plans_steps_le index w r (outgoing index rows) k a)

/-- Instrumented dense enumeration includes unsuccessful arc probes. -/
@[expose] def filterProbes {α β : Type*} (f : α → Option β) : List α → List β × ℕ
  | [] => ([], 0)
  | a :: rest =>
    let result := filterProbes f rest
    match f a with
    | some b => (b :: result.1, result.2 + 1)
    | none => (result.1, result.2 + 1)

/-- `filterProbes` produces `List.filterMap` while probing every input list element once. -/
theorem filterProbes_eq {α β : Type*} (f : α → Option β) (xs : List α) :
    filterProbes f xs = (xs.filterMap f, xs.length) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [filterProbes, ih, h]

/-- Total number of `(i, j)` pair probes made to build dense adjacency lists. -/
@[expose] def preparationProbes (edge : (a b : V) → Option (a ⟶ b)) : ℕ :=
  ∑ i : Fin n, (filterProbes (fun j : Fin n =>
    (edge (index.symm i) (index.symm j)).map fun e =>
      (⟨index.symm j, e⟩ : Σ b : V, index.symm i ⟶ b))
    (List.finRange n)).2

/-- Dense adjacency preparation performs exactly `n * n` arc probes. -/
theorem preparationProbes_eq (edge : (a b : V) → Option (a ⟶ b)) :
    preparationProbes index edge = n * n := by simp [preparationProbes, filterProbes_eq]

/-- For the `n - 1`-round longest-walk computation these counts include dense adjacency
construction, every candidate comparison, every newly copied path node, and all stored
rows. -/
theorem full_horizon_work (edge : (a b : V) → Option (a ⟶ b)) (K : ℕ) (hk : K ≤ n) :
    preparationProbes index edge = n ^ 2 ∧
    witnessComparisons index w r (prepareDense index edge) K ≤ n ^ 3 ∧
    witnessNodes index w r (prepareDense index edge) K ≤ n ^ 4 ∧
    (execute index w r (prepareDense index edge) K).visits ≤ n ^ 3 ∧
    (execute index w r (prepareDense index edge) K).written ≤ (n + 1) * n := by
  obtain ⟨hc, hnodes⟩ := witness_dense_bounds index w r edge K
  obtain ⟨he, hw⟩ := dense_execute_counts index w r edge K
  have h₃ : K * (n * n) ≤ n ^ 3 :=
    (Nat.mul_le_mul_right _ hk).trans_eq (by ring)
  have h₄ : K * ((n * n) * K) ≤ n ^ 4 :=
    (Nat.mul_le_mul hk (Nat.mul_le_mul_left _ hk)).trans_eq (by ring)
  exact ⟨by simpa [pow_two] using preparationProbes_eq index edge, hc.trans h₃, hnodes.trans h₄,
    he.trans h₃, hw.le.trans (Nat.mul_le_mul_right _ (by omega))⟩

@[instance_reducible]
private noncomputable def fintypeHomOfFull (rows : Rows index)
    (full : ∀ {i j : V} (e : i ⟶ j),
      (⟨j, e⟩ : Σ z : V, i ⟶ z) ∈ outgoing index rows i) (i j : V) :
    Fintype (i ⟶ j) :=
  let s : Finset (Σ z : V, i ⟶ z) :=
    @List.toFinset _ (Classical.typeDecidableEq _) (outgoing index rows i)
  Fintype.ofInjective
    (fun e : i ⟶ j =>
      (⟨⟨j, e⟩, (@List.mem_toFinset _ (Classical.typeDecidableEq _) _ _).mpr (full e)⟩ : s))
    (fun _ _ h => by
      have hpair : (⟨j, _⟩ : Σ z : V, i ⟶ z) = ⟨j, _⟩ := congrArg Subtype.val h
      injection hpair)

section Intermediate
variable (rows : Rows index)
variable (full : ∀ {i j : V} (e : i ⟶ j),
  (⟨j, e⟩ : Σ z : V, i ⟶ z) ∈ outgoing index rows i)
variable (D C R : ℕ) (hD : 0 < D)
variable (edgegrid : ∀ {i j : V} (e : i ⟶ j), ∃ z : ℤ, (D : ℚ) * w e = z)
variable (endgrid : ∀ j, ∃ z : ℤ, (D : ℚ) * r j = z)
variable (hedge : ∀ {i j : V} (e : i ⟶ j), |w e| ≤ (C : ℚ)) (hend : ∀ j, |r j| ≤ (R : ℚ))

include full in
private theorem execute_value_attained (k : ℕ) (v : V) :
    ∃ (u : V) (p : Quiver.Path v u),
      p.length ≤ k ∧
      read index (execute index w r rows k).values v = p.addWeight w + r u := by
  have : Fintype V := Fintype.ofEquiv (Fin n) index.symm
  have : ∀ i j : V, Fintype (i ⟶ j) := fintypeHomOfFull index rows full
  rw [execute_correct index w r rows full k v]
  exact value_attained w r k v

include hD edgegrid endgrid hedge hend in
private theorem path_ratBits (k : ℕ) {a b : V} (p : Path a b) (hp : p.length ≤ k) :
    RAM.ratBits (p.addWeight w + r b) ≤ 4 + k.size + C.size + R.size + 2 * D.size := by
  obtain ⟨hd, hn⟩ := path_score_bits w r D C R k hD edgegrid endgrid hedge hend p hp
  have := Nat.log2_le_size (p.addWeight w + r b).num.natAbs
  have := Nat.log2_le_size (p.addWeight w + r b).den
  unfold RAM.ratBits
  omega

include full hD edgegrid endgrid hedge hend in
/-- Every rational stored in Bellman layer `k` has polynomially bounded numerator and
denominator bit-sizes. -/
theorem stored_score_bits (k : ℕ) (v : V) :
    let q := read index (execute index w r rows k).values v
    q.den.size ≤ D.size ∧ q.num.natAbs.size ≤ k.size + C.size + R.size + D.size + 1 := by
  obtain ⟨u, p, hp, h⟩ := execute_value_attained index w r rows full k v
  simpa only [h] using path_score_bits w r D C R k hD edgegrid endgrid hedge hend p hp

include full hD edgegrid endgrid hedge hend in
/-- Before comparison, including for an edge whose candidate loses, the resulting rational
already has the same polynomial width as the output of the next layer. -/
theorem candidate_score_bits (k : ℕ) {u v : V} (e : u ⟶ v) :
    let q := w e + read index (execute index w r rows k).values v
    q.den.size ≤ D.size ∧ q.num.natAbs.size ≤ (k + 1).size + C.size + R.size + D.size + 1 := by
  obtain ⟨z, p, hp, hh⟩ := execute_value_attained index w r rows full k v
  simpa only [hh, ← add_assoc, ← addWeight_toPath w e, ← Path.addWeight_comp] using
    path_score_bits w r D C R (k + 1) hD edgegrid endgrid hedge hend (e.toPath.comp p)
      (by simpa [Nat.add_comm] using Nat.succ_le_succ hp)

include full hD edgegrid endgrid hedge hend in
/-- A bound in precisely the signed numerator and positive denominator encoding of the
LP RAM. -/
theorem stored_ratBits (k : ℕ) (a : V) :
    RAM.ratBits (read index (execute index w r rows k).values a) ≤
      4 + k.size + C.size + R.size + 2 * D.size := by
  obtain ⟨u, p, hp, h⟩ := execute_value_attained index w r rows full k a
  exact h ▸ path_ratBits w r D C R hD edgegrid endgrid hedge hend k p hp

include full hD edgegrid endgrid hedge hend in
/-- Every candidate sum `w e + prev[b]` evaluated during round `k + 1` obeys the same
`RAM.ratBits` bound. -/
theorem candidate_ratBits (k : ℕ) {a b : V} (e : a ⟶ b) :
    RAM.ratBits (w e + read index (execute index w r rows k).values b) ≤
      4 + (k + 1).size + C.size + R.size + 2 * D.size := by
  obtain ⟨u, p, hp, h⟩ := execute_value_attained index w r rows full k b
  simpa only [h, ← add_assoc, ← addWeight_toPath w e, ← Path.addWeight_comp] using
    path_ratBits w r D C R hD edgegrid endgrid hedge hend (k + 1) (e.toPath.comp p)
      (by simpa [Nat.add_comm] using Nat.succ_le_succ hp)

end Intermediate

end Cost
end Potentials

end Market

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame
