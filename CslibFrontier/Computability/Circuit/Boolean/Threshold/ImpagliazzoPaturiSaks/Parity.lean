/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import
    CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.LayeredBound
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwo
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.Layering
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.WireBound

/-!
# Wire lower bound for parity in bounded-depth threshold circuits

This module transfers Corollary 2 and a variant of Corollary 4 of
[Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997] to CSLib's weighted threshold circuits
(`Circuit` over `WeightedThreshold.signature`). A program truncated at depth `d` becomes a
leveled circuit (`toLeveled`): a gate keeps its depth as level, its input weights `inputWeight`,
its gate weights `gateWeight` and its threshold; gates deeper than `d` become inert. Below depth
`d` it computes the same gate values (`eval_toLeveled`), and its wires are active wires of the
program (`wires_toLeveled_le`).

The headline `sq_le_of_computes_parity` bounds the active wire count `Circuit.wireCount`, which is
at most the total fan-in (`Circuit.wireCount_le_cost_arity`); the depth-two case is
`le_of_computes_parity_of_depth_le_two`. The bound `le_of_computes_parity_explicit` with the base
`1 + √2` makes the leveled circuit layered first (`LeveledCircuit.layer`).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.toLeveled`: the leveled circuit of a program.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.sq_le_of_computes_parity`: a depth-`d` weighted
  threshold circuit computing parity on `n` bits with at most `n K` wires has
  `n² ≤ (6K²)^(3^(d-1) - 1)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.le_of_computes_parity_of_depth_le_two`: in depth two,
  at most `n K` active wires force `n ≤ 6K²`.
* `Cslib.Circuits.Boolean.WeightedThreshold.le_of_computes_parity_explicit`: a variant of
  Corollary 4, not the cited result, `n ≤ c_d · ((d + 2) K)^(ν_d - 1)`. The exponent is the
  original's and grows like `(1 + √2)^d`; for `d ≥ 3` it is better than the one with `3^(d-1)`.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Corollary 2 and Corollary 4][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString ImpagliazzoPaturiSaks

variable {n g : ℕ}

private theorem depths_lt_of_gateWeight_ne_zero (p : Program signature n g) {j i : Fin g}
    (h : gateWeight p j i ≠ 0) : p.depths i < p.depths j := by
  unfold gateWeight lineWeight at h
  obtain ⟨a, ha, -⟩ := exists_ne_zero_of_sum_ne_zero h
  have hw : (p.lines j).wires a = .gate i := (Finset.mem_filter.1 ha).2
  have := p.wireDepths_lines_lt j a
  rwa [hw, Program.wireDepths_gateWire] at this

/-- The leveled circuit of a weighted threshold program, truncated at depth `d`: a gate of depth at
most `d` keeps its depth as level and keeps its weights; a deeper gate becomes an inert gate of
level one without wires. -/
@[expose, reducible] noncomputable def toLeveled (p : Program signature n g) (d : ℕ) :
    LeveledCircuit n ℝ where
  N := g
  level j := if p.depths j ≤ d then p.depths j else 1
  one_le_level j := by
    split_ifs
    · exact p.depths_pos j
    · exact le_rfl
  w j i := if p.depths j ≤ d then inputWeight p j i else 0
  v j i := if p.depths j ≤ d then gateWeight p j i else 0
  b j := (p.lines j).op.threshold
  v_eq_zero j i h := by
    by_cases hj : p.depths j ≤ d
    · simp only [hj, ↓reduceIte] at h ⊢
      by_contra hne
      have hlt := depths_lt_of_gateWeight_ne_zero p hne
      have hi : p.depths i ≤ d := by omega
      simp only [hi, ↓reduceIte] at h
      exact h hlt
    · simp only [hj, ↓reduceIte]

/-- Below the truncation depth, the leveled circuit computes the gate values of the program. -/
theorem eval_toLeveled (p : Program signature n g) (d : ℕ) (x : BitString n) :
    ∀ L, ∀ j, p.depths j = L → L ≤ d → (toLeveled p d).eval x j = p.eval interpretation x j := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro j hj hjd
  have hA : (∑ i, if x i then (toLeveled p d).w j i else 0) =
      ∑ i, inputWeight p j i * (x i).toNat := by
    refine sum_congr rfl fun i _ => ?_
    simp only [hj ▸ hjd, ↓reduceIte]
    cases x i <;> simp
  have hB : (∑ i, if (toLeveled p d).eval x i then (toLeveled p d).v j i else 0) =
      ∑ i, gateWeight p j i * (p.eval interpretation x i).toNat := by
    refine sum_congr rfl fun i _ => ?_
    have hv : (toLeveled p d).v j i = gateWeight p j i := by simp only [hj ▸ hjd, ↓reduceIte]
    rw [hv]
    by_cases hz : gateWeight p j i = 0
    · simp [hz]
    · have hlt := depths_lt_of_gateWeight_ne_zero p hz
      rw [ih (p.depths i) (hj ▸ hlt) i rfl (by omega)]
      cases p.eval interpretation x i <;> simp
  rw [(toLeveled p d).eval_gate x j, eval_gate_eq p x j]
  simp only [gateValue]
  rw [hA, hB]

/-- The wires of the truncated leveled circuit are active wires of the program. -/
theorem wires_toLeveled_le (p : Program signature n g) (d : ℕ) :
    (toLeveled p d).wires univ ≤ wireCount p := by
  unfold LeveledCircuit.wires wireCount
  refine sum_le_sum fun j _ => ?_
  rw [card_lineSupport_eq]
  apply add_le_add
  · refine card_le_card fun i hi => ?_
    rw [Finset.mem_filter] at hi
    rw [mem_inputSupport]
    intro h0
    apply hi.2
    change (if p.depths j ≤ d then inputWeight p j i else 0) = 0
    simp [h0]
  · refine card_le_card fun i hi => ?_
    rw [Finset.mem_filter] at hi
    rw [mem_gateSupport]
    intro h0
    apply hi.2
    change (if p.depths j ≤ d then gateWeight p j i else 0) = 0
    simp [h0]

/-- A function computed on an input wire is not parity on two or more bits. -/
private theorem le_one_of_parity_eq_apply (i : Fin n) (h : ∀ x : BitString n, x i = parity n x) :
    n ≤ 1 := by
  by_contra hn
  have hcard : 1 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨i', hi'⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  have h1 := h (Function.update (fun _ => false) i' (!false))
  rw [parity_update_not, Function.update_of_ne hi'.symm, ← h (fun _ => false)] at h1
  simp at h1

/-- A circuit whose output is an input wire computes parity on at most one bit. -/
theorem le_one_of_computes_parity_of_input (c : Circuit signature n 1)
    (hc : c.Computes interpretation (single (parity n))) {i : Fin n}
    (ho : c.outputs 0 = .input i) : n ≤ 1 := by
  have hpar : ∀ x, c.program.trace interpretation x (c.outputs 0) = parity n x :=
    fun x => congrFun (hc x) 0
  rw [ho] at hpar
  exact le_one_of_parity_eq_apply i hpar

/-- A circuit of depth at most `d` whose output is the gate `j` and computes parity gives a leveled
circuit with all levels at most `d` whose gate `j` computes parity. -/
theorem leveled_of_computes_parity {d : ℕ} (c : Circuit signature n 1)
    (hc : c.Computes interpretation (single (parity n))) (hd : c.depth ≤ d) {j : Fin _}
    (ho : c.outputs 0 = .gate j) :
    (∀ i, (toLeveled c.program d).level i ≤ d) ∧
      ∀ x, (toLeveled c.program d).eval x j = parity n x := by
  have hpar : ∀ x, c.program.trace interpretation x (c.outputs 0) = parity n x :=
    fun x => congrFun (hc x) 0
  have hout : c.program.wireDepths (c.outputs 0) ≤ d := (c.outputDepths_le_depth 0).trans hd
  rw [ho] at hpar hout
  rw [Program.wireDepths_gateWire] at hout
  have hd1 : 1 ≤ d := (c.program.depths_pos j).trans_le hout
  refine ⟨fun i => ?_, fun x => ?_⟩
  · change (if c.program.depths i ≤ d then c.program.depths i else 1) ≤ d
    split_ifs <;> omega
  · rw [eval_toLeveled c.program d x _ j rfl hout]
    exact hpar x

/-- **Corollary 2 of Impagliazzo, Paturi and Saks**: a weighted threshold circuit of depth at most
`d` computing parity on `n` bits with at most `n * K` active wires (`K ≥ 1`) satisfies
`n² ≤ (6K²)^(3^(d-1) - 1)`. Since `K` is an integer, a circuit with `E` active wires gives only
`E > n^(1 + 1/(3^(d-1) - 1)) / √6 - n` (take `K = ⌈E / n⌉`); the original states at least
`n^(1 + 1/(3^(d-1) - 1)) / (3√2)` edges, and active wires are at most the edges. -/
theorem sq_le_of_computes_parity {d K : ℕ} (c : Circuit signature n 1)
    (hc : c.Computes interpretation (single (parity n))) (hd : c.depth ≤ d) (hK : 1 ≤ K)
    (hw : c.wireCount ≤ n * K) : n ^ 2 ≤ (6 * K ^ 2) ^ (3 ^ (d - 1) - 1) := by
  cases ho : c.outputs 0 with
  | input i =>
    have hn := le_one_of_computes_parity_of_input c hc ho
    calc n ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hn 2
      _ = 1 := one_pow 2
      _ ≤ _ := Nat.one_le_pow _ _ (by positivity)
  | gate j =>
    obtain ⟨hlev, hval⟩ := leveled_of_computes_parity c hc hd ho
    have := parity_wire_bound (toLeveled c.program d) j d hlev K hK
      ((wires_toLeveled_le c.program d).trans hw) hval
    calc n ^ 2 ≤ (6 * K * K) ^ (3 ^ (d - 1) - 1) := this
      _ = _ := by ring

/-- Depth two: a weighted threshold circuit of depth at most two computing parity on `n` bits with
at most `n * K` active wires (`K ≥ 1`) has `n ≤ 6K²`. Active wires are at most the total fan-in
(`Circuit.wireCount_le_cost_arity`). -/
theorem le_of_computes_parity_of_depth_le_two {K : ℕ} (c : Circuit signature n 1)
    (hc : c.Computes interpretation (single (parity n))) (hd : c.depth ≤ 2) (hK : 1 ≤ K)
    (hw : c.wireCount ≤ n * K) : n ≤ 6 * K ^ 2 := by
  have h := sq_le_of_computes_parity c hc hd hK hw
  norm_num at h
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h

/-- A variant of Corollary 4 of [Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997], not the
cited result, for arbitrary weighted threshold circuits: a circuit of depth at most `d` computing
parity on `n` bits with at most `n * K` active wires (`K ≥ 1` an integer) satisfies
`n ≤ c_d · ((d + 2) K)^(ν_d - 1)`, where `ν_d = depthExponent d` grows like `(1 + √2)^d` and
`c_d = (layerConst (d - 1)).2` (`c_2 = 12`, `c_3 = 5184`).

The exponent `ν_d - 1` is the original's. The original states at least
`(n / 11)^(1 + 1/(ν_d - 1))` edges for `d ≥ 2`. Here making the circuit layered costs the factor
`(d + 2)^(ν_d - 1)`, the constant `c_d` is not compared with the original's in Lean, and since `K`
is an integer the bound gives only `E > n (n / c_d)^(1 / (ν_d - 1)) / (d + 2) - n` for `E` active
wires. Active wires are at most the total fan-in (`Circuit.wireCount_le_cost_arity`), so the bound
also holds for `Circuit.totalFanIn`. The faithful Corollary 4 remains open, tracked in
[#16265](https://github.com/cslib-community/cslib-frontier/issues/16265). -/
theorem le_of_computes_parity_explicit {d K : ℕ} (c : Circuit signature n 1)
    (hc : c.Computes interpretation (single (parity n))) (hd : c.depth ≤ d) (hK : 1 ≤ K)
    (hw : c.wireCount ≤ n * K) :
    n ≤ (layerConst (d - 1)).2 * ((d + 2) * K) ^ (depthExponent d - 1) := by
  cases ho : c.outputs 0 with
  | input i =>
    calc n ≤ 1 := le_one_of_computes_parity_of_input c hc ho
      _ ≤ _ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
          (Nat.one_le_iff_ne_zero.1 (one_le_layerConst _).2) (by positivity))
  | gate j =>
    obtain ⟨hlev, hval⟩ := leveled_of_computes_parity c hc hd ho
    exact parity_wire_bound_general (toLeveled c.program d) j d hlev K hK
      ((wires_toLeveled_le c.program d).trans hw) hval

/-! ### Examples -/

/-- In depth three, the exponent `ν₃ - 1 = 6` of `le_of_computes_parity_explicit` beats the
exponent `3² - 1 = 8` of `sq_le_of_computes_parity`: if `n > 5184 · (5K)^6`, a depth-three
circuit computing parity on `n` bits needs more than `n K` wires. -/
private example {K : ℕ} (c : Circuit signature n 1)
    (hc : c.Computes interpretation (single (parity n))) (hd : c.depth ≤ 3) (hK : 1 ≤ K)
    (hn : 5184 * (5 * K) ^ 6 < n) : n * K < c.wireCount := by
  by_contra hw
  have h := le_of_computes_parity_explicit c hc hd hK (Nat.le_of_not_lt hw)
  norm_num [layerConst, depthExponent] at h
  omega

/-- In depth two, `le_of_computes_parity_of_depth_le_two` gives `n ≤ 6K²`: a depth-two circuit
computing parity on `n > 6K²` bits needs more than `n K` wires. -/
private example {K : ℕ} (c : Circuit signature n 1)
    (hc : c.Computes interpretation (single (parity n))) (hd : c.depth ≤ 2) (hK : 1 ≤ K)
    (hn : 6 * K ^ 2 < n) : n * K < c.wireCount := by
  by_contra hw
  have h := le_of_computes_parity_of_depth_le_two c hc hd hK (Nat.le_of_not_lt hw)
  omega

end Cslib.Circuits.Boolean.WeightedThreshold
