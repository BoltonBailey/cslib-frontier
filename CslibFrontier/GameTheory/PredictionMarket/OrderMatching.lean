/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compound Prediction Market Order Matching and `coNP`-Completeness

This module formalizes compound conditional securities, indivisible and divisible order matching,
the linear-programming and small-support Farkas dual characterizations, and the native
`coNP`-completeness of divisible compound order matching from
[PennockSami2007, §26.3–§26.3.1, pp. 658–661].

## Model and conventions

Base events are indexed by natural numbers (`ℕ`), so a state of the world is a Boolean assignment
`ω : ℕ → Bool`. Following the library's canonical SAT representation (`Cslib.Logic.PL.CNF ℕ`,
`Cslib.Complexity.encCNF`), each conditional security `S_{φ|ψ}` in a `CompoundOrder` specifies
an event formula `φ : CNF ℕ` and a conditioning formula `ψ : CNF ℕ` (with `[] : CNF ℕ` representing
the unconditional tautology `⊤`), together with rational quantity `q : ℚ` (`q > 0` for a buy order,
`q < 0` for a sell order; `q = 0` orders carry zero traded shares and cannot witness a match) and
unconstrained rational unit limit price `p : ℚ`. Economically rational orders on a `[0, 1]`-paying
binary security satisfy `p ∈ [0, 1]`; keeping `p : ℚ` unconstrained makes the payoff formula,
LP/Farkas dual characterizations, and `coNP` upper bound strictly more general (even though orders
with `p ∉ [0, 1]` can yield guaranteed auctioneer surplus regardless of state), while the `UNSAT`
hardness reduction emits only orders with `q = 1 ≠ 0` and `p = 1 / 2 ∈ [0, 1]`.

* **Order payoff** (`orderPayoff`, §26.3.1.1, p. 659):
  `ϒ(ω) = q * 1_{ω ∈ ψ} * (1_{ω ∈ φ} - p)`.
* **Auctioneer surplus** (`auctioneerPayoff`, §26.3.1.2, p. 659):
  for acceptance fractions `α : Fin O.length → ℝ`,
  `ϒ_auc(ω) = ∑ i, -(α i) * orderPayoff O[i] ω`.
* **Indivisible and divisible matching** (`HasIndivisibleMatch`, Definition 26.3, p. 659;
  `HasDivisibleMatch`, Definition 26.5, p. 660): whether there exist acceptance fractions `α`
  in `{0, 1}` (resp. `[0, 1]`) trading a strictly positive quantity on at least one order
  (`∃ i, 0 < α i * |O[i].quantity|`, so zero-quantity orders cannot witness a vacuous match)
  with `∀ ω, 0 ≤ auctioneerPayoff O α ω`.

## Theorem 26.6(i) and Theorem 26.6(ii)

* **Theorem 26.6(i) LP equivalence** (`hasDivisibleMatch_iff_exists_pos_sum`,
  `hasDivisibleMatch_iff_exists_unit_sum`): `HasDivisibleMatch O` holds iff the finite-variable
  linear program `0 ≤ α i ≤ 1`, `∀ ω, 0 ≤ auctioneerPayoff O α ω` attains strictly positive total
  traded volume `0 < ∑ i, α i * |O[i].quantity|` (equivalently `0 ≤ α`,
  `∑ i, α i * |O[i].quantity| = 1`, `∀ ω, ...`), where only assignments to the base variables
  occurring in `O` matter. Polynomial-time LP solving on Turing machines (for `O(log n)` base
  events) is not formalized here (open under `#7789`).
* **Small-support Farkas / Carathéodory characterization**
  (`not_hasDivisibleMatch_iff_exists_small_farkas`,
  `not_hasDivisibleMatch_iff_exists_small_subset`): by Farkas' lemma
  (`Matrix.not_exists_mulVec_le_iff`) and sparse basic solutions
  (`Matrix.exists_int_nonneg_mulVec_eq_card_support_le`), `¬ HasDivisibleMatch O` holds iff there
  exists a set `S` of **at most `O.length`** states (a fortiori `≤ O.length + 1`,
  [PennockSami2007, p. 661]) admitting a nonnegative rational Farkas dual certificate
  `w : (ℕ → Bool) → ℚ` with `∀ i, O[i].quantity ≠ 0 → 0 < ∑ ω ∈ S, w ω * orderPayoff O[i] ω`
  (and equivalently `¬ HasDivisibleMatchOn O S`).
* **Theorem 26.6(ii) native `coNP`-completeness** (`DivisibleOrderMatching_coNPComplete`):
  - **Upper bound (`DivisibleOrderMatching_mem_coNP`)**: clearing rational denominators order by
    order and applying `Matrix.exists_int_nonneg_mulVec_eq_card_support_le` yields a
    polynomial-bit-size integer Farkas certificate on at most `O.length` states, verified
    natively in polynomial time on multi-tape Turing machines via
    `Cslib.Complexity.mem_NP_of_check`.
  - **Lower bound (`DivisibleOrderMatching_coNPHard`)**: the single-order polynomial-time
    reduction `φ ↦ [⟨1, 1 / 2, φ, []⟩]` reduces `UNSAT` to `DivisibleOrderMatching`
    [PennockSami2007, p. 661].

## Main definitions

* `Cslib.GameTheory.PredictionMarket.CompoundOrder`,
  `Cslib.GameTheory.PredictionMarket.encCompoundOrder`,
  `Cslib.GameTheory.PredictionMarket.encOrderList`: compound conditional orders and their
  multi-tape TM binary encoding.
* `Cslib.GameTheory.PredictionMarket.orderPayoff`,
  `Cslib.GameTheory.PredictionMarket.auctioneerPayoff`: trader payoff and auctioneer surplus.
* `Cslib.GameTheory.PredictionMarket.HasIndivisibleMatch`,
  `Cslib.GameTheory.PredictionMarket.HasDivisibleMatch`,
  `Cslib.GameTheory.PredictionMarket.HasDivisibleMatchOn`,
  `Cslib.GameTheory.PredictionMarket.DivisibleOrderMatching`: indivisible and divisible matching
  decision problems [PennockSami2007, Definitions 26.3 and 26.5, pp. 659–660].

## Main results

* `Cslib.GameTheory.PredictionMarket.hasDivisibleMatch_of_hasIndivisibleMatch`: every indivisible
  match is a divisible match.
* `Cslib.GameTheory.PredictionMarket.hasDivisibleMatch_iff_exists_pos_sum`,
  `Cslib.GameTheory.PredictionMarket.hasDivisibleMatch_iff_exists_unit_sum`: LP objective and
  simplex-normalized feasibility characterizations [PennockSami2007, Theorem 26.6(i), pp. 660–661].
* `Cslib.GameTheory.PredictionMarket.not_hasDivisibleMatch_iff_exists_small_farkas`,
  `Cslib.GameTheory.PredictionMarket.not_hasDivisibleMatch_iff_exists_small_subset`: at most
  `O.length` (hence `≤ O.length + 1`) states certify infeasibility via a rational Farkas dual
  [PennockSami2007, Theorem 26.6(ii), p. 661].
* `Cslib.GameTheory.PredictionMarket.polyTimeReducible_UNSAT_DivisibleOrderMatching`,
  `Cslib.GameTheory.PredictionMarket.DivisibleOrderMatching_coNPHard`,
  `Cslib.GameTheory.PredictionMarket.DivisibleOrderMatching_mem_coNP`,
  `Cslib.GameTheory.PredictionMarket.DivisibleOrderMatching_coNPComplete`: native
  `coNP`-completeness of divisible compound order matching
  [PennockSami2007, Theorem 26.6(ii), pp. 660–661].

## References

* [D. M. Pennock, R. Sami, *Computational Aspects of Prediction Markets*, Chapter 26 of
  *Algorithmic Game Theory*, §26.3–§26.3.1, pp. 658–661][PennockSami2007]
-/

public section

open Finset Matrix Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace Cslib.GameTheory.PredictionMarket

/-! ### Compound conditional orders and payoffs (§26.3.1.1–26.3.1.2, pp. 659–660) -/

/-- A compound conditional order "`quantity` units of security `S_{event | condition}` at unit
limit price `price`" [PennockSami2007, §26.3.1.1, p. 659]. Positive `quantity` represents a buy
order and negative `quantity` represents a sell order (`quantity = 0` carries zero traded shares
and cannot witness a match); `price : ℚ` is unconstrained (generalizing the economic `[0, 1]`
range); `condition = []` represents the unconditional tautology `⊤`. -/
@[ext]
structure CompoundOrder where
  /-- Signed order quantity `q` (`q > 0` buy, `q < 0` sell). -/
  quantity : ℚ
  /-- Signed rational unit limit price `p` (economically `p ∈ [0, 1]`). -/
  price : ℚ
  /-- Event formula `φ` paying `$1` when satisfied under `condition`. -/
  event : CNF ℕ
  /-- Conditioning formula `ψ` (the order is cancelled and refunded if `ψ` is false). -/
  condition : CNF ℕ
  deriving DecidableEq, Repr

/-- Framed `encRat` (quantity), framed `encRat` (price), framed `encCNF` (event), and `encCNF`
(condition), encoding `CompoundOrder`. -/
enc_structure encCompoundOrder : CompoundOrder where
  quantity : encRat,
  price : encRat,
  event : encCNF,
  condition : encCNF

attribute [fun_prop] encCompoundOrder_quantity_polyTime encCompoundOrder_price_polyTime
  encCompoundOrder_event_polyTime encCompoundOrder_condition_polyTime encCompoundOrder_mk_polyTime

/-- Encoded list of compound orders: `encList encCompoundOrder`. -/
abbrev encOrderList : List CompoundOrder ↪ List Bool :=
  encList encCompoundOrder

/-- Trader payoff `ϒ^ω = q · 1_{ω ∈ ψ} · (1_{ω ∈ φ} - p)` of compound order `o` in state `ω`
[PennockSami2007, §26.3.1.1, p. 659]. -/
@[expose] noncomputable def orderPayoff (o : CompoundOrder) (ω : ℕ → Bool) : ℝ :=
  if o.condition.eval ω then
    (o.quantity : ℝ) * ((if o.event.eval ω then (1 : ℝ) else 0) - (o.price : ℝ))
  else 0

/-- Auctioneer payoff (surplus) `ϒ_auc^ω = ∑ i, -(α i) * ϒ_i^ω` under acceptance vector `α` in
state `ω` [PennockSami2007, §26.3.1.2, p. 659]. -/
@[expose] noncomputable def auctioneerPayoff (O : List CompoundOrder) (α : Fin O.length → ℝ)
    (ω : ℕ → Bool) : ℝ :=
  ∑ i : Fin O.length, -(α i) * orderPayoff O[i] ω

/-- **Indivisible matching problem** [PennockSami2007, Definition 26.3, p. 659]: there exist
`α_i ∈ {0, 1}` trading a strictly positive quantity on at least one order
(`∃ i, 0 < α i * |O[i].quantity|`, ruling out vacuous acceptance of `quantity = 0` orders) such
that the auctioneer never loses money in any state `ω`. -/
@[expose] def HasIndivisibleMatch (O : List CompoundOrder) : Prop :=
  ∃ α : Fin O.length → ℝ, (∀ i, α i = 0 ∨ α i = 1) ∧
    (∃ i, 0 < α i * |(O[i].quantity : ℝ)|) ∧
    ∀ ω : ℕ → Bool, 0 ≤ auctioneerPayoff O α ω

/-- **Divisible matching problem** [PennockSami2007, Definition 26.5, p. 660]: there exist
`α_i ∈ [0, 1]` trading a strictly positive quantity on at least one order
(`∃ i, 0 < α i * |O[i].quantity|`, ruling out vacuous acceptance of `quantity = 0` orders) such
that the auctioneer never loses money in any state `ω`. -/
@[expose] def HasDivisibleMatch (O : List CompoundOrder) : Prop :=
  ∃ α : Fin O.length → ℝ, (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧
    (∃ i, 0 < α i * |(O[i].quantity : ℝ)|) ∧
    ∀ ω : ℕ → Bool, 0 ≤ auctioneerPayoff O α ω

/-- Divisible matching restricted to a finite set `S` of states: the auctioneer trades a positive
quantity on at least one order and breaks even on every state `ω ∈ S`. -/
@[expose] def HasDivisibleMatchOn (O : List CompoundOrder) (S : Finset (ℕ → Bool)) : Prop :=
  ∃ α : Fin O.length → ℝ, (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧
    (∃ i, 0 < α i * |(O[i].quantity : ℝ)|) ∧
    ∀ ω ∈ S, 0 ≤ auctioneerPayoff O α ω

/-- Decision problem **Divisible Compound Order Matching**
[PennockSami2007, Definition 26.5 & Theorem 26.6, pp. 660–661]: lists of compound orders admitting
a divisible match. -/
@[expose] def DivisibleOrderMatching : Set (List CompoundOrder) :=
  {O | HasDivisibleMatch O}

/-- Every indivisible match is in particular a divisible match. -/
theorem hasDivisibleMatch_of_hasIndivisibleMatch {O : List CompoundOrder}
    (h : HasIndivisibleMatch O) : HasDivisibleMatch O := by
  obtain ⟨α, h01, ⟨i₀, hi₀⟩, hpay⟩ := h
  refine ⟨α, fun i => ?_, ⟨i₀, hi₀⟩, hpay⟩
  rcases h01 i with h0 | h1 <;> constructor <;> linarith

private theorem orderPayoff_eq_zero_of_quantity_eq_zero {o : CompoundOrder} (hq : o.quantity = 0)
    (ω : ℕ → Bool) : orderPayoff o ω = 0 := by
  simp [orderPayoff, hq]

private theorem auctioneerPayoff_eq_neg_sum_nonzero (O : List CompoundOrder)
    (α : Fin O.length → ℝ) (ω : ℕ → Bool) :
    auctioneerPayoff O α ω =
      -∑ i : {i : Fin O.length // O[i].quantity ≠ 0}, α i.val * orderPayoff O[i.val] ω := by
  classical
  simp only [auctioneerPayoff, neg_mul, sum_neg_distrib, neg_inj]
  rw [← sum_filter_of_ne (p := fun i : Fin O.length => O[i].quantity ≠ 0)
    fun i _ h hq => h (by
      simp only [Fin.getElem_fin] at hq
      simp [orderPayoff_eq_zero_of_quantity_eq_zero hq])]
  exact Finset.sum_subtype (p := fun i : Fin O.length => O[i].quantity ≠ 0)
    (univ.filter fun i : Fin O.length => O[i].quantity ≠ 0)
    (fun _ => by simp) fun i => α i * orderPayoff O[i] ω

/-! ### Linear-programming characterizations (Theorem 26.6(i), pp. 660–661) -/

/-- **LP objective equivalence** [PennockSami2007, Theorem 26.6(i) proof, pp. 660–661]:
`HasDivisibleMatch O` holds if and only if the linear program `0 ≤ α i ≤ 1`,
`∀ ω, 0 ≤ auctioneerPayoff O α ω` attains a strictly positive total traded volume
`0 < ∑ i, α i * |O[i].quantity|`. -/
theorem hasDivisibleMatch_iff_exists_pos_sum (O : List CompoundOrder) :
    HasDivisibleMatch O ↔
      ∃ α : Fin O.length → ℝ, (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧
        (∀ ω : ℕ → Bool, 0 ≤ auctioneerPayoff O α ω) ∧
        0 < ∑ i, α i * |(O[i].quantity : ℝ)| := by
  constructor
  · rintro ⟨α, hbounds, ⟨i₀, hi₀⟩, hpay⟩
    exact ⟨α, hbounds, hpay,
      sum_pos' (fun i _ => mul_nonneg (hbounds i).1 (abs_nonneg _)) ⟨i₀, mem_univ i₀, hi₀⟩⟩
  · rintro ⟨α, hbounds, hpay, hpos⟩
    obtain ⟨i₀, -, hi₀⟩ :=
      (sum_pos_iff_of_nonneg fun i _ => mul_nonneg (hbounds i).1 (abs_nonneg _)).mp hpos
    exact ⟨α, hbounds, ⟨i₀, hi₀⟩, hpay⟩

/-- **Volume-normalized LP feasibility equivalence**: by homogeneity of `auctioneerPayoff`,
`HasDivisibleMatch O` holds if and only if there exists `α ≥ 0` with total traded share volume
`∑ i, α i * |O[i].quantity| = 1` and `∀ ω, 0 ≤ auctioneerPayoff O α ω`. -/
theorem hasDivisibleMatch_iff_exists_unit_sum (O : List CompoundOrder) :
    HasDivisibleMatch O ↔
      ∃ α : Fin O.length → ℝ, (∀ i, 0 ≤ α i) ∧
        ∑ i, α i * |(O[i].quantity : ℝ)| = 1 ∧
        ∀ ω : ℕ → Bool, 0 ≤ auctioneerPayoff O α ω := by
  rw [hasDivisibleMatch_iff_exists_pos_sum]
  constructor
  · rintro ⟨α, hbounds, hpay, hpos⟩
    set S : ℝ := ∑ i, α i * |(O[i].quantity : ℝ)|
    refine ⟨fun i => α i / S, fun i => div_nonneg (hbounds i).1 hpos.le, ?_, fun ω => ?_⟩
    · simp only [div_mul_eq_mul_div, ← sum_div]
      exact div_self hpos.ne'
    · have hscale : auctioneerPayoff O (fun i => α i / S) ω = auctioneerPayoff O α ω / S := by
        sum_ring [auctioneerPayoff]
      rw [hscale]
      exact div_nonneg (hpay ω) hpos.le
  · rintro ⟨α, hnn, hsum, hpay⟩
    have hpos : 0 < ∑ i, α i * |(O[i].quantity : ℝ)| := by linarith
    obtain ⟨i₀, -, hi₀⟩ :=
      (sum_pos_iff_of_nonneg fun i _ => mul_nonneg (hnn i) (abs_nonneg _)).mp hpos
    have hα₀ : 0 < α i₀ := pos_of_mul_pos_left hi₀ (abs_nonneg _)
    set T : ℝ := ∑ i, α i
    have hT : 0 < T := sum_pos' (fun i _ => hnn i) ⟨i₀, mem_univ i₀, hα₀⟩
    refine ⟨fun i => α i / T,
      fun i => ⟨div_nonneg (hnn i) hT.le,
        (div_le_one hT).2 (single_le_sum (fun j _ => hnn j) (mem_univ i))⟩,
      fun ω => ?_, ?_⟩
    · have hscale : auctioneerPayoff O (fun i => α i / T) ω = auctioneerPayoff O α ω / T := by
        sum_ring [auctioneerPayoff]
      rw [hscale]
      exact div_nonneg (hpay ω) hT.le
    · simp only [div_mul_eq_mul_div, ← sum_div, hsum]
      exact div_pos one_pos hT

/-! ### Finite-variable projection, Farkas duality, and small integer certificates -/

/-- All variable occurrences across all event and conditioning formulas of `O`. -/
@[expose] def orderVars (O : List CompoundOrder) : List ℕ :=
  O.flatMap fun o => o.event.vars ++ o.condition.vars

/-- Assignment described by a certificate bit-list `bits` along the variable occurrences
`orderVars O` (analogous to `SAT.assignment`). -/
@[expose] def orderAssignment (O : List CompoundOrder) (bits : List Bool) (v : ℕ) : Bool :=
  bits.getD ((orderVars O).idxOf v) false

/-- Integer-scaled trader payoff `(q.den * p.den) * orderPayoff o ω`, avoiding rational division
during certificate verification. -/
@[expose] def intOrderPayoff (o : CompoundOrder) (ω : ℕ → Bool) : ℤ :=
  if o.condition.eval ω then
    o.quantity.num * ((if o.event.eval ω then (o.price.den : ℤ) else 0) - o.price.num)
  else 0

theorem intOrderPayoff_cast_eq (o : CompoundOrder) (ω : ℕ → Bool) :
    (intOrderPayoff o ω : ℝ) =
      (o.quantity.den : ℝ) * (o.price.den : ℝ) * orderPayoff o ω := by
  have hqd : (o.quantity.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr o.quantity.den_nz
  have hpd : (o.price.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr o.price.den_nz
  have hq : (o.quantity : ℝ) = (o.quantity.num : ℝ) / (o.quantity.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den o.quantity).symm
  have hp : (o.price : ℝ) = (o.price.num : ℝ) / (o.price.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den o.price).symm
  simp only [intOrderPayoff, orderPayoff]
  split_ifs with hc he
  · push_cast
    rw [hq, hp]
    field_simp [hqd, hpd]
  · push_cast
    rw [hq, hp]
    field_simp [hqd, hpd]
    ring
  · simp

/-- The factor `q.den * p.den` relating `intOrderPayoff` to `orderPayoff` is at least `1`. -/
theorem one_le_den_mul_den (o : CompoundOrder) :
    (1 : ℝ) ≤ (o.quantity.den : ℝ) * (o.price.den : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero o.quantity.den_nz o.price.den_nz)

/-- A real number whose `q.den * p.den` multiple is a positive integer is positive. -/
private theorem pos_of_den_mul_den_mul_eq {o : CompoundOrder} {x : ℝ} {z : ℤ}
    (h : (o.quantity.den : ℝ) * (o.price.den : ℝ) * x = z) (hz : 0 < z) : 0 < x :=
  pos_of_mul_pos_right (h ▸ Int.cast_pos.2 hz) (zero_le_one.trans (one_le_den_mul_den o))

theorem orderPayoff_congr {o : CompoundOrder} {ω₁ ω₂ : ℕ → Bool}
    (h : ∀ v ∈ o.event.vars ++ o.condition.vars, ω₁ v = ω₂ v) :
    orderPayoff o ω₁ = orderPayoff o ω₂ := by
  have he : o.event.eval ω₁ = o.event.eval ω₂ :=
    CNF.eval_congr fun v hv => h v (List.mem_append_left _ hv)
  have hc : o.condition.eval ω₁ = o.condition.eval ω₂ :=
    CNF.eval_congr fun v hv => h v (List.mem_append_right _ hv)
  simp only [orderPayoff, he, hc]

theorem orderAssignment_vars_map (O : List CompoundOrder) (ω : ℕ → Bool) {v : ℕ}
    (hv : v ∈ orderVars O) :
    orderAssignment O ((orderVars O).map ω) v = ω v := by
  simp [orderAssignment, List.getD_eq_getElem?_getD, List.idxOf_lt_length_iff.mpr hv]

/-- Assignment corresponding to a finite Boolean table `s : Fin (orderVars O).length → Bool`. -/
private def evalState (O : List CompoundOrder) (s : Fin (orderVars O).length → Bool) :
    ℕ → Bool :=
  orderAssignment O (List.ofFn s)

private theorem exists_evalState_eq_orderPayoff (O : List CompoundOrder) (ω : ℕ → Bool) :
    ∃ s : Fin (orderVars O).length → Bool,
      ∀ o ∈ O, orderPayoff o (evalState O s) = orderPayoff o ω := by
  refine ⟨fun k => ω (orderVars O)[k.val], fun o ho => ?_⟩
  have hofFn : List.ofFn (fun k : Fin (orderVars O).length => ω (orderVars O)[k.val]) =
      (orderVars O).map ω := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  refine orderPayoff_congr fun v hv => ?_
  have hvO : v ∈ orderVars O := List.mem_flatMap.mpr ⟨o, ho, hv⟩
  rw [evalState, hofFn, orderAssignment_vars_map O ω hvO]

theorem length_orderVars_le (O : List CompoundOrder) :
    (orderVars O).length ≤ (encOrderList O).length := by
  have h1 : (orderVars O).length =
      (O.map fun o => o.event.vars.length + o.condition.vars.length).sum := by
    simp only [orderVars, List.length_flatMap, List.length_append]
  rw [h1]
  refine (List.sum_le_sum fun o _ => ?_).trans (sum_length_le_length_encList encCompoundOrder O)
  have he := SAT.length_vars_le o.event
  have hc := SAT.length_vars_le o.condition
  have hord : (encCompoundOrder o).length =
      2 * (encRat o.quantity).length + 1 +
        (2 * (encRat o.price).length + 1 +
          (2 * (encCNF o.event).length + 1 + (encCNF o.condition).length)) := by
    simp only [encCompoundOrder_apply, length_encProd]
  omega

private theorem abs_intOrderPayoff_le {O : List CompoundOrder} {o : CompoundOrder} (ho : o ∈ O)
    (ω : ℕ → Bool) :
    |intOrderPayoff o ω| ≤ ((2 ^ (2 * (encOrderList O).length + 1) : ℕ) : ℤ) := by
  set L := (encOrderList O).length
  have ho_le : (encCompoundOrder o).length ≤ L :=
    length_le_encList_of_mem encCompoundOrder ho
  have hq_len : (encRat o.quantity).length ≤ L :=
    (encCompoundOrder_quantity_length_le o).trans ho_le
  have hp_len : (encRat o.price).length ≤ L :=
    (encCompoundOrder_price_length_le o).trans ho_le
  have hq_num : o.quantity.num.natAbs ≤ 2 ^ L :=
    (natAbs_num_lt_two_pow_length_encRat o.quantity).le.trans
      (Nat.pow_le_pow_right (by decide) hq_len)
  have hp_num : o.price.num.natAbs ≤ 2 ^ L :=
    (natAbs_num_lt_two_pow_length_encRat o.price).le.trans
      (Nat.pow_le_pow_right (by decide) hp_len)
  have hp_den : o.price.den ≤ 2 ^ L :=
    (den_lt_two_pow_length_encRat o.price).le.trans
      (Nat.pow_le_pow_right (by decide) hp_len)
  have hq_abs : |o.quantity.num| ≤ ((2 ^ L : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hq_num
  have hp_abs : |o.price.num| ≤ ((2 ^ L : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hp_num
  have hpd_abs : (o.price.den : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) := by exact_mod_cast hp_den
  have hdiff : |((if o.event.eval ω then (o.price.den : ℤ) else 0) - o.price.num)| ≤
      2 * ((2 ^ L : ℕ) : ℤ) := by
    split_ifs
    · exact (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith)
    · rw [zero_sub, abs_neg]; linarith
  by_cases hc : o.condition.eval ω = true
  · simp only [intOrderPayoff, hc, ↓reduceIte, abs_mul]
    have hmul := mul_le_mul hq_abs hdiff (abs_nonneg _) (Nat.cast_nonneg _)
    have hpow : ((2 ^ L : ℕ) : ℤ) * (2 * ((2 ^ L : ℕ) : ℤ)) =
        ((2 ^ (2 * L + 1) : ℕ) : ℤ) := by
      push_cast
      rw [show 2 * L + 1 = L + L + 1 by omega, pow_succ, pow_add]
      ring
    linarith
  · simp only [intOrderPayoff, ite_eq_right hc, abs_zero]
    exact Nat.cast_nonneg _

/-- Core small-support integer Farkas certificate extraction: if `¬ HasDivisibleMatch O`, then
there exists a subset `T` of at most `O.length` finite-variable assignments together with
nonnegative integer weights `p : T → ℤ` bounded by `2 ^ ((5 * L + 3) * (4 * L))` (where
`L = (encOrderList O).length`) certifying
`∀ i, O[i].quantity ≠ 0 → 0 < ∑ s ∈ T, p s * intOrderPayoff O[i] (evalState O s)`. -/
private theorem exists_small_int_farkas (O : List CompoundOrder) (hno : ¬ HasDivisibleMatch O) :
    ∃ (T : Finset (Fin (orderVars O).length → Bool))
      (w : (Fin (orderVars O).length → Bool) → ℤ),
      T.card ≤ O.length ∧
      (∀ s ∈ T, 0 ≤ w s ∧
        w s ≤ ((2 ^ ((5 * (encOrderList O).length + 3) * (4 * (encOrderList O).length)) : ℕ) : ℤ)) ∧
      ∀ i : Fin O.length, O[i].quantity ≠ 0 →
        0 < ∑ s ∈ T, w s * intOrderPayoff O[i] (evalState O s) := by
  classical
  set N := (orderVars O).length
  set L := (encOrderList O).length
  let Nz := {i : Fin O.length // O[i].quantity ≠ 0}
  set m' := Fintype.card Nz
  have hm'_le_len : m' ≤ O.length := by
    simp [m', Nz, Fintype.card_fin]
  -- Step 1: by Farkas' lemma over the simplex on nonzero-quantity orders, as no acceptance
  -- distribution keeps the auctioneer solvent on every state `s : Fin N → Bool`, some `lam ≥ 0`
  -- gives every nonzero-quantity order payoff `≥ 1`.
  let U : Matrix (Fin N → Bool) Nz ℝ := of fun s i => orderPayoff O[i.val] (evalState O s)
  obtain ⟨lam, hlam_nn, hlam⟩ : ∃ lam, 0 ≤ lam ∧ ∀ i : Nz, 1 ≤ (lam ᵥ* U) i := by
    by_contra h
    obtain ⟨α, hα0, hα1, hUα⟩ := (exists_prob_mulVec_le_zero_iff U).2 h
    have hα_pos : 0 < ∑ i : Nz, α i := by linarith
    obtain ⟨i₀, -, hi₀⟩ := (sum_pos_iff_of_nonneg fun i _ => hα0 i).mp hα_pos
    let β : Fin O.length → ℝ := fun i => if hi : O[i].quantity ≠ 0 then α ⟨i, hi⟩ else 0
    refine hno ⟨β, fun i => ?_, ⟨i₀.val, ?_⟩, fun ω => ?_⟩
    · dsimp only [β]
      split_ifs with hi
      · exact ⟨hα0 ⟨i, hi⟩, (single_le_sum (fun j _ => hα0 j) (mem_univ ⟨i, hi⟩)).trans_eq hα1⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · have hq0 : (0 : ℝ) < |(O[i₀.val].quantity : ℝ)| :=
        abs_pos.2 (Rat.cast_ne_zero.2 i₀.property)
      dsimp only [β]
      rw [dite_eq_left i₀.property]
      exact mul_pos hi₀ hq0
    · obtain ⟨s, hs⟩ := exists_evalState_eq_orderPayoff O ω
      rw [auctioneerPayoff_eq_neg_sum_nonzero, neg_nonneg]
      have hpay : ∑ i : Nz, β i.val * orderPayoff O[i.val] ω = (U *ᵥ α) s := by
        simp only [U, mulVec, dotProduct, of_apply]
        refine sum_congr rfl fun i _ => ?_
        rw [show β i.val = α i from dite_eq_left i.property,
          ← hs O[i.val] (List.getElem_mem i.val.isLt), mul_comm]
      exact hpay.le.trans (hUα s)
  -- Step 2: clear denominators order by order; the integer system `V z ≥ 1`, `z ≥ 0` has a
  -- small solution supported on at most `m' ≤ O.length` coordinates.
  let V : Matrix Nz (Fin N → Bool) ℤ := of fun i s => intOrderPayoff O[i.val] (evalState O s)
  let Aint : Matrix Nz ((Fin N → Bool) ⊕ Nz) ℤ := fromCols V (-1)
  have hV (i : Nz) : 1 ≤ (V.map (Int.cast : ℤ → ℝ) *ᵥ lam) i := by
    have h : (V.map (Int.cast : ℤ → ℝ) *ᵥ lam) i =
        (O[i.val].quantity.den : ℝ) * (O[i.val].price.den : ℝ) * (lam ᵥ* U) i := by
      sum_ring [V, U, mulVec, vecMul, dotProduct, map_apply, of_apply, intOrderPayoff_cast_eq]
    rw [h]
    exact one_le_mul_of_one_le_of_one_le (one_le_den_mul_den O[i.val]) (hlam i)
  set B : ℕ := 2 ^ (2 * L + 1)
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hAint (i : Nz) (k) : |Aint i k| ≤ (B : ℤ) := by
    rcases k with s | j
    · exact abs_intOrderPayoff_le (List.getElem_mem i.val.isLt) (evalState O s)
    · simp only [Aint, fromCols_apply_inr, Matrix.neg_apply, abs_neg, Matrix.one_apply]
      split_ifs <;> simp [hB1]
  obtain ⟨d, p, hd, hp_nn, hAp, hp_card, -, hp_le⟩ :=
    exists_int_nonneg_mulVec_eq_card_support_le (b := 1) hAint (fun _ => by simp [hB1])
      (x := Sum.elim lam (V.map (Int.cast : ℤ → ℝ) *ᵥ lam - 1))
      (by rintro (s | i); exacts [hlam_nn s, sub_nonneg.2 (hV i)])
      (by ext i; simp [Aint, fromCols_map, Matrix.map_neg, Matrix.map_one, neg_mulVec])
  -- Step 3: the support `T` of the state part of `p`, with weights `p`, is the certificate.
  have hm'_le : m' ≤ L := hm'_le_len.trans (length_le_length_encList encCompoundOrder O)
  have hbound : m'.factorial * (m' * B ^ 2 + 1) ^ m' ≤ 2 ^ ((5 * L + 3) * (4 * L)) := by
    have : m' ≤ 2 ^ m' := Nat.lt_two_pow_self.le
    have : m'.factorial ≤ m' ^ m' := Nat.factorial_le_pow m'
    have : m' * B ^ 2 + 1 ≤ 2 ^ (5 * L + 3) :=
      (by nlinarith : m' * B ^ 2 + 1 ≤ (m' + 1) * B ^ 2).trans (by nat_log)
    have : m' * m' + (5 * L + 3) * m' ≤ (5 * L + 3) * (4 * L) := by nlinarith
    nat_log
  refine ⟨({s | p (.inl s) ≠ 0} : Finset _), fun s => p (.inl s), ?_,
    fun s _ => ⟨hp_nn _, (hp_le _).trans (by exact_mod_cast hbound)⟩, fun i hi => ?_⟩
  · refine ((card_le_card_of_injOn Sum.inl (fun s hs => ?_) Sum.inl_injective.injOn).trans
      hp_card).trans hm'_le_len
    simpa using hs
  · have h := congrFun hAp ⟨i, hi⟩
    simp only [Aint, fromCols_mulVec, neg_mulVec, one_mulVec, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
    simp only [V, mulVec, dotProduct, of_apply, Function.comp_apply] at h
    rw [sum_filter_of_ne fun s _ (hs : p (.inl s) * _ ≠ 0) => left_ne_zero_of_mul hs]
    simp only [mul_comm (p _)]
    linarith [show 0 ≤ p (.inr ⟨i, hi⟩) from hp_nn _]

/-! ### Small-support Farkas & subset-infeasibility characterizations (p. 661) -/

private theorem not_hasDivisibleMatchOn_of_weighted {O : List CompoundOrder}
    {S : Finset (ℕ → Bool)} {κ : Type*} [Fintype κ] (st : κ → ℕ → Bool) (w : κ → ℝ)
    (hst : ∀ k, st k ∈ S) (hw : ∀ k, 0 ≤ w k)
    (hpos : ∀ i : Fin O.length, O[i].quantity ≠ 0 → 0 < ∑ k, w k * orderPayoff O[i] (st k)) :
    ¬ HasDivisibleMatchOn O S := by
  rintro ⟨α, hbounds, ⟨i₀, hi₀⟩, hpay⟩
  let Nz := {i : Fin O.length // O[i].quantity ≠ 0}
  let U : Matrix κ Nz ℝ := of fun k i => orderPayoff O[i.val] (st k)
  have hq₀ : O[i₀].quantity ≠ 0 := fun hq => by
    simp only [Fin.getElem_fin] at hq
    simp [hq] at hi₀
  refine (Cslib.ForMathlib.Matrix.exists_nonneg_ne_zero_mulVec_le_zero_iff U).1
    ⟨fun i => α i.val, fun i => (hbounds i.val).1, fun h0 => ?_, fun k => ?_⟩
    ⟨w, hw, fun i => hpos i.val i.property⟩
  · have hα₀ : α i₀ = 0 := congrFun h0 ⟨i₀, hq₀⟩
    simp [hα₀] at hi₀
  · have hk := hpay (st k) (hst k)
    rw [auctioneerPayoff_eq_neg_sum_nonzero, neg_nonneg] at hk
    simpa only [U, mulVec, dotProduct, of_apply, Pi.zero_apply, mul_comm] using hk

private theorem not_hasDivisibleMatchOn_of_farkas {O : List CompoundOrder}
    {S : Finset (ℕ → Bool)} {w : (ℕ → Bool) → ℚ}
    (hw_nn : ∀ ω ∈ S, 0 ≤ w ω)
    (hw_pos : ∀ i : Fin O.length, O[i].quantity ≠ 0 →
      0 < ∑ ω ∈ S, (w ω : ℝ) * orderPayoff O[i] ω) :
    ¬ HasDivisibleMatchOn O S :=
  not_hasDivisibleMatchOn_of_weighted (κ := S) Subtype.val (fun ω => (w ω.val : ℝ))
    (fun ω => ω.property) (fun ω => by exact_mod_cast hw_nn ω.val ω.property) fun i hi => by
      rw [Finset.sum_coe_sort S fun ω => (w ω : ℝ) * orderPayoff O[i] ω]
      exact hw_pos i hi

/-- **Small-support rational Farkas certificate** [PennockSami2007, Theorem 26.6(ii) proof,
p. 661]: a list of `m = O.length` compound orders admits no divisible match if and only if there
exist at most `m` states `S` (hence `S.card ≤ m + 1`) and nonnegative rational weights
`w : (ℕ → Bool) → ℚ` such that every nonzero-quantity order has strictly positive weighted payoff
on `S`. -/
theorem not_hasDivisibleMatch_iff_exists_small_farkas (O : List CompoundOrder) :
    ¬ HasDivisibleMatch O ↔
      ∃ (S : Finset (ℕ → Bool)) (w : (ℕ → Bool) → ℚ),
        S.card ≤ O.length ∧ (∀ ω ∈ S, 0 ≤ w ω) ∧
        ∀ i : Fin O.length, O[i].quantity ≠ 0 →
          0 < ∑ ω ∈ S, (w ω : ℝ) * orderPayoff O[i] ω := by
  classical
  constructor
  · intro hno
    obtain ⟨T, wint, hTcard, hw_nn, hw_pos⟩ := exists_small_int_farkas O hno
    let S : Finset (ℕ → Bool) := T.image (evalState O)
    let w : (ℕ → Bool) → ℚ := fun ω =>
      ∑ s ∈ T.filter fun s => evalState O s = ω, (wint s : ℚ)
    refine ⟨S, w, Finset.card_image_le.trans hTcard, fun ω _ =>
      sum_nonneg fun s hs => by exact_mod_cast (hw_nn s (mem_filter.mp hs).1).1, fun i hi => ?_⟩
    have hsum_eq : ∑ ω ∈ S, (w ω : ℝ) * orderPayoff O[i] ω =
        (∑ s ∈ T, (wint s : ℝ) * orderPayoff O[i] (evalState O s)) := by
      have hfib : ∑ ω ∈ S, ∑ s ∈ T.filter (fun s => evalState O s = ω),
            (wint s : ℝ) * orderPayoff O[i] (evalState O s) =
          ∑ s ∈ T, (wint s : ℝ) * orderPayoff O[i] (evalState O s) :=
        Finset.sum_fiberwise_of_maps_to (fun s hs => mem_image_of_mem _ hs) _
      rw [← hfib]
      refine sum_congr rfl fun ω _ => ?_
      simp only [w, Rat.cast_sum, Rat.cast_intCast, sum_mul]
      exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]
    have hmul_eq : (O[i].quantity.den : ℝ) * (O[i].price.den : ℝ) *
        ∑ ω ∈ S, (w ω : ℝ) * orderPayoff O[i] ω =
        ((∑ s ∈ T, wint s * intOrderPayoff O[i] (evalState O s) : ℤ) : ℝ) := by
      rw [hsum_eq]
      push_cast
      sum_ring [intOrderPayoff_cast_eq]
    exact pos_of_den_mul_den_mul_eq hmul_eq (hw_pos i hi)
  · rintro ⟨S, w, -, hw_nn, hw_pos⟩ ⟨α, hbounds, hpos, hpay⟩
    exact not_hasDivisibleMatchOn_of_farkas hw_nn hw_pos ⟨α, hbounds, hpos, fun ω _ => hpay ω⟩

/-- **Small-constraint infeasibility characterization** [PennockSami2007, Theorem 26.6(ii) proof,
p. 661]: no divisible match exists for `m = O.length` orders if and only if there exists a subset
`S` of at most `m` states (hence at most `m + 1` state constraints) that already forbids every
divisible match (`¬ HasDivisibleMatchOn O S`). -/
theorem not_hasDivisibleMatch_iff_exists_small_subset (O : List CompoundOrder) :
    ¬ HasDivisibleMatch O ↔
      ∃ S : Finset (ℕ → Bool), S.card ≤ O.length ∧ ¬ HasDivisibleMatchOn O S := by
  constructor
  · intro hno
    obtain ⟨S, w, hcard, hw_nn, hw_pos⟩ :=
      (not_hasDivisibleMatch_iff_exists_small_farkas O).mp hno
    exact ⟨S, hcard, not_hasDivisibleMatchOn_of_farkas hw_nn hw_pos⟩
  · rintro ⟨S, -, hnoS⟩ ⟨α, hbounds, hpos, hpay⟩
    exact hnoS ⟨α, hbounds, hpos, fun ω _ => hpay ω⟩

/-! ### Native `coNP`-membership of `DivisibleOrderMatching` (Theorem 26.6(ii) upper bound) -/

/-- Encoding of an integer Farkas certificate `List (List Bool × ℤ)` pairing raw assignment bit
lists with signed-binary integer weights. -/
private abbrev encFarkasCert : List (List Bool × ℤ) ↪ List Bool :=
  encList (encProd encBits encIntBin)

/-- The `coNP` check for `DivisibleOrderMatchingᶜ`: every certificate weight is nonnegative and
every nonzero-quantity order has strictly positive integer-scaled weighted payoff across the
certified states. -/
private def farkasCertCheck : List CompoundOrder × List (List Bool × ℤ) → Bool
  | (O, cert) =>
    cert.all (fun p => decide (0 ≤ p.2)) &&
      O.all fun o =>
        decide (o.quantity.num = 0) ||
          decide (0 < (cert.map fun p => p.2 * intOrderPayoff o (orderAssignment O p.1)).sum)

private theorem cert_scale_eq (O : List CompoundOrder) (o : CompoundOrder)
    (cert : List (List Bool × ℤ)) :
    (o.quantity.den : ℝ) * (o.price.den : ℝ) *
        (cert.map fun p => (p.2 : ℝ) * orderPayoff o (orderAssignment O p.1)).sum =
      ((cert.map fun p => p.2 * intOrderPayoff o (orderAssignment O p.1)).sum : ℝ) := by
  induction cert with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, mul_add]
    rw [ih, intOrderPayoff_cast_eq]
    ring

private theorem notMem_of_farkasCertCheck {O : List CompoundOrder}
    {cert : List (List Bool × ℤ)} (h : farkasCertCheck (O, cert) = true) :
    O ∉ DivisibleOrderMatching := by
  classical
  simp only [farkasCertCheck, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hnn, hpos⟩ := h
  let st : Fin cert.length → ℕ → Bool := fun k => orderAssignment O cert[k].1
  have hnoS : ¬ HasDivisibleMatchOn O (univ.image st) :=
    not_hasDivisibleMatchOn_of_weighted st (fun k => (cert[k].2 : ℝ))
      (fun k => mem_image_of_mem st (mem_univ k))
      (fun k => by exact_mod_cast hnn cert[k] (List.getElem_mem k.isLt)) fun i hq => by
        have hci := (hpos O[i] (List.getElem_mem i.isLt)).resolve_left (mt Rat.num_eq_zero.mp hq)
        have hsum : ∑ k : Fin cert.length, (cert[k].2 : ℝ) * orderPayoff O[i] (st k) =
            (cert.map fun p => (p.2 : ℝ) * orderPayoff O[i] (orderAssignment O p.1)).sum := by
          rw [← List.sum_ofFn]
          exact congrArg List.sum (List.ext_getElem (by simp) fun j _ _ => by simp [st])
        rw [hsum]
        exact pos_of_den_mul_den_mul_eq (cert_scale_eq O O[i] cert) hci
  exact fun ⟨α, hbounds, hpos', hpay⟩ => hnoS ⟨α, hbounds, hpos', fun ω _ => hpay ω⟩

private theorem length_encIntBin_le_of_le {z : ℤ} {E : ℕ} (h0 : 0 ≤ z)
    (hz : z ≤ ((2 ^ E : ℕ) : ℤ)) :
    (encIntBin z).length ≤ E + 2 := by
  rw [length_encIntBin]
  have h1 : z.natAbs ≤ 2 ^ E := by omega
  have h2 : z.natAbs.size ≤ E + 1 := by nat_log
  omega

/-- Polynomial bounding the encoded size of a small integer Farkas certificate. -/
private noncomputable def certPoly : Polynomial ℕ :=
  Polynomial.X * (2 * ((5 * Polynomial.X + 3) * (4 * Polynomial.X) + 2 * Polynomial.X + 3) + 1)

private theorem eval_certPoly (L : ℕ) :
    certPoly.eval L = L * (2 * ((5 * L + 3) * (4 * L) + 2 * L + 3) + 1) := by
  simp [certPoly]

private theorem exists_farkasCertCheck_of_notMem {O : List CompoundOrder}
    (hO : O ∉ DivisibleOrderMatching) :
    ∃ cert : List (List Bool × ℤ), farkasCertCheck (O, cert) = true ∧
      (encFarkasCert cert).length ≤ certPoly.eval (encOrderList O).length := by
  classical
  set L := (encOrderList O).length
  set E := (5 * L + 3) * (4 * L)
  obtain ⟨T, w, hTcard, hw_bound, hw_pos⟩ := exists_small_int_farkas O hO
  let cert : List (List Bool × ℤ) := T.toList.map fun s => (List.ofFn s, w s)
  refine ⟨cert, ?_, ?_⟩
  · simp only [farkasCertCheck, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      decide_eq_true_eq]
    refine ⟨fun p hp => ?_, fun o ho => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
      exact (hw_bound s (Finset.mem_toList.mp hs)).1
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
      by_cases hq : O[i].quantity = 0
      · exact Or.inl (Rat.num_eq_zero.2 hq)
      · right
        have hsum : (cert.map fun p => p.2 * intOrderPayoff O[i] (orderAssignment O p.1)).sum =
            ∑ s ∈ T, w s * intOrderPayoff O[i] (evalState O s) := by
          simp only [cert, List.map_map, Function.comp_def, evalState]
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [hsum]
        exact hw_pos ⟨i, hi⟩ hq
  · rw [eval_certPoly]
    have hvars_le : (orderVars O).length ≤ L := length_orderVars_le O
    have hcert_len : cert.length ≤ L := by
      calc cert.length = T.toList.length := List.length_map _
        _ = T.card := Finset.length_toList T
        _ ≤ O.length := hTcard
        _ ≤ L := length_le_length_encList encCompoundOrder O
    refine (length_encList_le (encProd encBits encIntBin) cert (b := E + 2 * L + 3) ?_).trans ?_
    · intro p hp
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
      have hsT : s ∈ T := Finset.mem_toList.mp hs
      rw [length_encProd, encBits_apply, List.length_ofFn]
      dsimp only
      have hw_len : (encIntBin (w s)).length ≤ E + 2 :=
        length_encIntBin_le_of_le (hw_bound s hsT).1 (hw_bound s hsT).2
      omega
    · exact Nat.mul_le_mul_right _ hcert_len

@[fun_prop]
theorem computableInPolyTime_orderVars :
    ComputableInPolyTime orderVars encOrderList (encList encNat) := by
  polytime [orderVars]

@[fun_prop]
theorem computableInPolyTime_orderAssignment :
    ComputableInPolyTime
      (fun p : (List CompoundOrder × List Bool) × ℕ => orderAssignment p.1.1 p.1.2 p.2)
      (encProd (encProd encOrderList encBits) encNat) encBool := by
  polytime [orderAssignment]

@[fun_prop]
theorem computableInPolyTime_intOrderPayoff :
    ComputableInPolyTime
      (fun p : (List CompoundOrder × List Bool) × CompoundOrder =>
        intOrderPayoff p.2 (orderAssignment p.1.1 p.1.2))
      (encProd (encProd encOrderList encBits) encCompoundOrder) encIntBin := by
  have hassign : ComputableInPolyTime
      (fun q : ((List CompoundOrder × List Bool) × CompoundOrder) × ℕ =>
        orderAssignment q.1.1.1 q.1.1.2 q.2)
      (encProd (encProd (encProd encOrderList encBits) encCompoundOrder) encNat) encBool :=
    computableInPolyTime_orderAssignment.comp
      (by polytime : ComputableInPolyTime
        (fun q : ((List CompoundOrder × List Bool) × CompoundOrder) × ℕ => (q.1.1, q.2))
        (encProd (encProd (encProd encOrderList encBits) encCompoundOrder) encNat)
        (encProd (encProd encOrderList encBits) encNat))
  polytime [intOrderPayoff]

private theorem computableInPolyTime_farkasCertCheck :
    ComputableInPolyTime farkasCertCheck (encProd encOrderList encFarkasCert) encBool := by
  have _ : ComputableInPolyTime
      (fun r : ((List CompoundOrder × List (List Bool × ℤ)) × CompoundOrder) × (List Bool × ℤ) =>
        intOrderPayoff r.1.2 (orderAssignment r.1.1.1 r.2.1))
      (encProd (encProd (encProd encOrderList encFarkasCert) encCompoundOrder)
        (encProd encBits encIntBin)) encIntBin :=
    computableInPolyTime_intOrderPayoff.comp
      (by polytime : ComputableInPolyTime
        (fun r : ((List CompoundOrder × List (List Bool × ℤ)) × CompoundOrder) × (List Bool × ℤ) =>
          ((r.1.1.1, r.2.1), r.1.2))
        (encProd (encProd (encProd encOrderList encFarkasCert) encCompoundOrder)
          (encProd encBits encIntBin))
        (encProd (encProd encOrderList encBits) encCompoundOrder))
  change ComputableInPolyTime
    (fun x : List CompoundOrder × List (List Bool × ℤ) =>
      x.2.all (fun p => decide (0 ≤ p.2)) &&
        x.1.all fun o =>
          decide (o.quantity.num = 0) ||
            decide (0 < (x.2.map fun p => p.2 * intOrderPayoff o (orderAssignment x.1 p.1)).sum))
    (encProd encOrderList encFarkasCert) encBool
  polytime

/-- **Divisible compound order matching belongs to `coNP`**
[PennockSami2007, Theorem 26.6(ii), pp. 660–661]: every non-matchable order list has a
polynomial-size integer Farkas certificate supported on at most `O.length` states, verified
natively in polynomial time on multi-tape Turing machines. -/
theorem DivisibleOrderMatching_mem_coNP :
    DivisibleOrderMatching ∈ coNP encOrderList :=
  mem_NP_of_check (.list (.pair .bits .intBin)) computableInPolyTime_farkasCertCheck
    (fun _ _ h => notMem_of_farkasCertCheck h)
    fun _ hO => exists_farkasCertCheck_of_notMem hO

/-! ### Native `coNP`-hardness and `coNP`-completeness (Theorem 26.6(ii), p. 661) -/

/-- The single-order reduction `φ ↦ [⟨1, 1 / 2, φ, []⟩]` from `UNSAT` to
`DivisibleOrderMatching` [PennockSami2007, Theorem 26.6(ii) proof, p. 661]. -/
private def unsatToOrderMatching (φ : CNF ℕ) : List CompoundOrder :=
  [⟨1, 1 / 2, φ, []⟩]

private theorem unsatToOrderMatching_mem_iff (φ : CNF ℕ) :
    φ ∈ UNSAT ↔ unsatToOrderMatching φ ∈ DivisibleOrderMatching := by
  let o : CompoundOrder := ⟨1, 1 / 2, φ, []⟩
  change ¬ φ.Satisfiable ↔ HasDivisibleMatch [o]
  have hpay_single (α : Fin [o].length → ℝ) (ω : ℕ → Bool) :
      auctioneerPayoff [o] α ω = -(α ⟨0, by simp⟩) * orderPayoff o ω := by
    simp only [auctioneerPayoff]
    exact Fin.sum_univ_one fun i : Fin 1 => -(α i) * orderPayoff [o][i] ω
  constructor
  · intro hunsat
    refine ⟨fun _ => 1, fun _ => ⟨by norm_num, le_rfl⟩, ⟨⟨0, by simp⟩, by simp [o]⟩, fun ω => ?_⟩
    have hfalse : φ.eval ω = false := by
      cases h : φ.eval ω
      · rfl
      · exact absurd ⟨ω, h⟩ hunsat
    rw [hpay_single]
    simp only [orderPayoff, o, CNF.eval_nil, ↓reduceIte, hfalse, Bool.false_eq_true]
    norm_num
  · rintro ⟨α, -, ⟨⟨k, hk⟩, hi₀⟩, hpay⟩ ⟨ω, hω⟩
    have hk0 : k = 0 := by simp only [List.length_singleton] at hk; omega
    subst hk0
    have h := hpay ω
    rw [hpay_single] at h
    simp only [orderPayoff, o, CNF.eval_nil, ↓reduceIte, hω] at h
    have h0 : (⟨0, hk⟩ : Fin [o].length) = 0 := rfl
    rw [h0] at hi₀
    have hα0 : 0 < α 0 := pos_of_mul_pos_left hi₀ (abs_nonneg _)
    norm_num at h
    linarith

private theorem computableInPolyTime_unsatToOrderMatching :
    ComputableInPolyTime unsatToOrderMatching encCNF encOrderList := by
  polytime [unsatToOrderMatching]

/-- Polynomial-time many-one reduction `UNSAT ≤ₚ DivisibleOrderMatching`
[PennockSami2007, Theorem 26.6(ii) proof, p. 661]. -/
theorem polyTimeReducible_UNSAT_DivisibleOrderMatching :
    PolyTimeReducible encCNF encOrderList UNSAT DivisibleOrderMatching :=
  ⟨unsatToOrderMatching, computableInPolyTime_unsatToOrderMatching, unsatToOrderMatching_mem_iff⟩

/-- **Divisible compound order matching is `coNP`-hard**
[PennockSami2007, Theorem 26.6(ii), pp. 660–661]. -/
theorem DivisibleOrderMatching_coNPHard :
    coNPHard encOrderList DivisibleOrderMatching :=
  CookLevin.UNSAT_coNPComplete.2.trans polyTimeReducible_UNSAT_DivisibleOrderMatching

/-- **Theorem 26.6(ii)** ([PennockSami2007, pp. 660–661]): the divisible order-matching problem
for compound conditional securities with unlimited base events is **`coNP`-complete**. -/
theorem DivisibleOrderMatching_coNPComplete :
    coNPComplete encOrderList DivisibleOrderMatching :=
  ⟨DivisibleOrderMatching_mem_coNP, DivisibleOrderMatching_coNPHard⟩

end Cslib.GameTheory.PredictionMarket
