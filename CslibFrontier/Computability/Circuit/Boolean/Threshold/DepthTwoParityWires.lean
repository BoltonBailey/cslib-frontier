/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import
    CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.LeveledCircuit
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwo
public import CslibFrontier.Foundations.BooleanAnalysis.EdgeSlicing
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.Parity
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Depth-two threshold circuits for parity need `≈ n² / log n` input wires

A depth-two threshold circuit on `{±1}^n` with arbitrary real weights has bottom gates
`g(x) = [θ_g ≤ ∑_k w_{gk} x_k]` and an output gate `[θ₀ ≤ ∑_k β_k x_k + ∑_g γ_g g(x)]` that may
also read the inputs directly (skip wires). If the output flips with every input bit, so that it
computes parity or its negation, then for every input `i` the `2 r_i` hyperplanes obtained from
the `r_i` bottom gates reading `i` slice every edge of `{±1}^{n-1}`. This is the skip-wire
elimination of [ZhouLi2026] (Lemma C.1, Appendix C, p. 19), going back to [PaturiSaks1994] (§4,
Lemmas 1–2 and the remark on Problem 1, pp. 262–263). Lemma C.1 assumes at least three inputs;
the statement here holds for every number `n ≥ 1` of inputs. With the edge-slicing bound of
[WangZhang2026] (Theorem 1.1, inequality (2), §1.1, p. 2) every input is read by at least
`N / (2 (20 ⌊log₃ N⌋ + 8))` bottom gates, where `n = N + 1`, so there are at least
`(N + 1) N / (2 (20 ⌊log₃ N⌋ + 8))` input wires.

The bound is transferred to the leveled circuits of `ImpagliazzoPaturiSaks.LeveledCircuit` and to
CSLib's weighted threshold circuits (`Circuit` over `WeightedThreshold.signature`). The `{0, 1}`
inputs of `gateValue` are rewritten in the `±1` form of `D2` by `[b] w = w/2 - (w/2) · signVal b`.
The model differs from [PaturiSaks1994], whose weights are integers and whose circuits are
layered.

## Main definitions

- `Cslib.Circuits.Boolean.WeightedThreshold.D2`: depth-two real-weight threshold circuits with
  skip wires, with `D2.out`, `D2.readers` and `D2.inputWires` and their defining equations
  `D2.out_eq`, `D2.readers_eq` and `D2.inputWires_eq`.

## Main results

- `Cslib.Circuits.Boolean.WeightedThreshold.D2.exists_slices_of_flip`: skip-wire elimination; the
  readers of input `i` give `2 r_i` forms slicing the cube `{±1}^N`.
- `Cslib.Circuits.Boolean.WeightedThreshold.D2.inputWires_ge`:
  `(N + 1) N ≤ 2 (20 ⌊log₃ N⌋ + 8) · W_in`.
- `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.mul_le_wires_of_parity`: the same bound for a
  gate of level at most two of a leveled circuit.
- `Cslib.Circuits.Boolean.WeightedThreshold.mul_le_wireCount_of_computes_parity_of_depth_le_two`:
  the same bound for the active wires of a weighted threshold circuit of depth at most two.

## References

- [ZhouLi2026]
- [PaturiSaks1994]
- [WangZhang2026]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset Function BitString Cslib.BitString.EdgeSlicing

/-- A depth-two threshold circuit with real weights, skip wires, `n` inputs and `M` bottom
gates. -/
structure D2 (n M : ℕ) where
  /-- Bottom weights. -/
  w : Fin M → Fin n → ℝ
  /-- Bottom thresholds. -/
  θ : Fin M → ℝ
  /-- Skip wires from the inputs to the output. -/
  β : Fin n → ℝ
  /-- Output weights on the bottom gates. -/
  γ : Fin M → ℝ
  /-- Output threshold. -/
  θ₀ : ℝ

namespace D2

variable {n M : ℕ} (C : D2 n M)

/-- Value of the output gate on `x`: bottom gate `g` is true when
`θ_g ≤ ∑_k w_{gk} · signVal (x k)`, and the output is true when
`θ₀ ≤ ∑_k β_k · signVal (x k) + ∑_g γ_g · [gate g]`. -/
noncomputable def out (x : Fin n → Bool) : Bool :=
  decide (C.θ₀ ≤ ∑ k, C.β k * signVal (x k) +
    ∑ g, C.γ g * (if C.θ g ≤ ∑ k, C.w g k * signVal (x k) then 1 else 0))

/-- The defining equation of `D2.out`. -/
theorem out_eq (x : Fin n → Bool) :
    C.out x = decide (C.θ₀ ≤ ∑ k, C.β k * signVal (x k) +
      ∑ g, C.γ g * (if C.θ g ≤ ∑ k, C.w g k * signVal (x k) then 1 else 0)) := by
  unfold out; rfl

/-- The bottom gates reading input `i` (with nonzero weight). -/
noncomputable def readers (i : Fin n) : Finset (Fin M) := univ.filter fun g => C.w g i ≠ 0

/-- The defining equation of `D2.readers`. -/
theorem readers_eq (i : Fin n) : C.readers i = univ.filter fun g => C.w g i ≠ 0 := by
  unfold readers; rfl

/-- The number of input wires into the bottom layer. -/
noncomputable def inputWires : ℕ := ∑ i, #(C.readers i)

/-- The defining equation of `D2.inputWires`. -/
theorem inputWires_eq : C.inputWires = ∑ i, #(C.readers i) := by
  unfold inputWires; rfl

/-- Weighted sum of a bottom gate. -/
private noncomputable def act (g : Fin M) (x : Fin n → Bool) : ℝ := ∑ k, C.w g k * signVal (x k)

/-- Value of a bottom gate. -/
private noncomputable def gate (g : Fin M) (x : Fin n → Bool) : Bool :=
  decide (C.θ g ≤ C.act g x)

/-- Weighted sum of the output gate. -/
private noncomputable def outSum (x : Fin n → Bool) : ℝ :=
  ∑ k, C.β k * signVal (x k) + ∑ g, C.γ g * (if C.gate g x then 1 else 0)

private theorem out_eq_outSum (x : Fin n → Bool) : C.out x = decide (C.θ₀ ≤ C.outSum x) := by
  rw [out_eq, outSum]
  congr 3
  refine sum_congr rfl fun g _ => ?_
  by_cases h : C.θ g ≤ ∑ k, C.w g k * signVal (x k)
  · have hg : C.gate g x = true := decide_eq_true h
    rw [ite_eq_left h, hg, ite_eq_left rfl]
  · have hg : C.gate g x = false := decide_eq_false h
    rw [ite_eq_right h, hg]
    rfl

/-- The output cannot flip along two parallel edges `p q` and `r s` with `r` across from `p` while
the change of the output sum is the same on both edges. -/
private theorem false_of_outSum_sub_eq {p q r s : Fin n → Bool} (hr : C.out r = !C.out p)
    (hq : C.out q = !C.out p) (hs : C.out s = C.out p)
    (hD : C.outSum p - C.outSum q = C.outSum r - C.outSum s) : False := by
  simp only [out_eq_outSum] at hr hq hs
  by_cases h : C.θ₀ ≤ C.outSum p
  · rw [decide_eq_true h] at hr hq hs
    have h1 : ¬C.θ₀ ≤ C.outSum r := of_decide_eq_false hr
    have h2 : ¬C.θ₀ ≤ C.outSum q := of_decide_eq_false hq
    have h3 : C.θ₀ ≤ C.outSum s := of_decide_eq_true hs
    linarith [not_le.1 h1, not_le.1 h2]
  · rw [decide_eq_false h] at hr hq hs
    have h1 : C.θ₀ ≤ C.outSum r := of_decide_eq_true hr
    have h2 : C.θ₀ ≤ C.outSum q := of_decide_eq_true hq
    have h3 : ¬C.θ₀ ≤ C.outSum s := of_decide_eq_false hs
    linarith [not_le.1 h, not_le.1 h3]

end D2

/-- A strict threshold: a value strictly between the scores below `θ` and `θ` itself keeps every
comparison and makes them strict. -/
private theorem exists_strict_threshold {α : Type*} [Finite α] (f : α → ℝ) (θ : ℝ) :
    ∃ θ' : ℝ, ∀ x, (θ ≤ f x → θ' < f x) ∧ (f x < θ → f x < θ') := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨θ', hlo, hhi⟩ := Order.exists_between_finsets
    ((univ.filter fun x => f x < θ).image f) {θ} (by simp +contextual)
  have hθ := hhi θ (mem_singleton_self θ)
  exact ⟨θ', fun x => ⟨fun hx => hθ.trans_le hx,
    fun hx => hlo _ (mem_image_of_mem f (by simp [hx]))⟩⟩

/-- Flipping bit `j` before inserting bit `i` flips bit `i.succAbove j` afterwards. -/
private theorem insertNth_update_not {N : ℕ} (i : Fin (N + 1)) (v : Bool) (y : Fin N → Bool)
    (j : Fin N) :
    Fin.insertNth (α := fun _ => Bool) i v (update y j (!y j))
      = update (Fin.insertNth (α := fun _ => Bool) i v y) (i.succAbove j)
          (!Fin.insertNth (α := fun _ => Bool) i v y (i.succAbove j)) := by
  rw [Fin.insertNth_update, Fin.insertNth_apply_succAbove]

/-- Inserting the negated bit flips bit `i`. -/
private theorem insertNth_not {N : ℕ} (i : Fin (N + 1)) (v : Bool) (y : Fin N → Bool) :
    Fin.insertNth (α := fun _ => Bool) i (!v) y
      = update (Fin.insertNth (α := fun _ => Bool) i v y) i
          (!Fin.insertNth (α := fun _ => Bool) i v y i) := by
  rw [Fin.insertNth_apply_same, Fin.update_insertNth]

namespace D2

variable {N M : ℕ} (C : D2 (N + 1) M)

private theorem act_insertNth (g : Fin M) (i : Fin (N + 1)) (v : Bool) (y : Fin N → Bool) :
    C.act g (Fin.insertNth i v y)
      = C.w g i * signVal v + ∑ l, C.w g (i.succAbove l) * signVal (y l) := by
  unfold act
  rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
  congr 1
  exact sum_congr rfl fun l _ => by rw [Fin.insertNth_apply_succAbove]

private theorem gate_indep {g : Fin M} {i : Fin (N + 1)} (hg : C.w g i = 0) (y : Fin N → Bool) :
    C.gate g (Fin.insertNth i true y) = C.gate g (Fin.insertNth i false y) := by
  unfold gate
  rw [act_insertNth, act_insertNth, hg]
  simp

/-- If every reader of input `i` keeps its value along the edge in direction `j` for both values
of bit `i`, the output sum changes by the same amount along both edges. -/
private theorem outSum_sub_eq {i : Fin (N + 1)} {y : Fin N → Bool} {j : Fin N}
    (hsame : ∀ g ∈ C.readers i, ∀ v, C.gate g (Fin.insertNth i v (update y j (!y j)))
      = C.gate g (Fin.insertNth i v y)) :
    C.outSum (Fin.insertNth i true y) - C.outSum (Fin.insertNth i true (update y j (!y j)))
      = C.outSum (Fin.insertNth i false y)
        - C.outSum (Fin.insertNth i false (update y j (!y j))) := by
  set x : Fin (N + 1) → Bool := Fin.insertNth i true y
  set xm : Fin (N + 1) → Bool := Fin.insertNth i false y
  set x' : Fin (N + 1) → Bool := Fin.insertNth i true (update y j (!y j))
  set xm' : Fin (N + 1) → Bool := Fin.insertNth i false (update y j (!y j))
  have hβ : ∑ k, C.β k * signVal (x k) - ∑ k, C.β k * signVal (x' k)
      = ∑ k, C.β k * signVal (xm k) - ∑ k, C.β k * signVal (xm' k) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
    · simp [x, xm, x', xm', Fin.insertNth_apply_same]
    · simp only [x, xm, x', xm', Fin.insertNth_apply_succAbove]
  have hγ : ∑ g, C.γ g * (if C.gate g x then 1 else 0)
        - ∑ g, C.γ g * (if C.gate g x' then 1 else 0)
      = ∑ g, C.γ g * (if C.gate g xm then 1 else 0)
        - ∑ g, C.γ g * (if C.gate g xm' then 1 else 0) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : g ∈ C.readers i
    · rw [hsame g hg true, hsame g hg false]
      ring
    · have hw : C.w g i = 0 := by simpa [readers] using hg
      rw [gate_indep C hw y, gate_indep C hw (update y j (!y j))]
  unfold outSum
  linarith

/-- **Skip-wire elimination** ([ZhouLi2026], Lemma C.1, Appendix C, p. 19; [PaturiSaks1994],
§4, Lemmas 1–2, pp. 262–263): if the output of a depth-two circuit on `N + 1` bits flips with
every input bit, then for every input `i` some `2 r_i` affine forms in `N` variables, where `r_i`
is the number of bottom gates reading `i`, slice every edge of the cube `Fin N → Bool`. The proof's
witnesses are the forms `± w_{gi} + ∑_l w_{g, i.succAbove l} y_l - θ'_g`, two for each bottom
gate `g` reading `i`, with strict thresholds `θ'_g`. Lemma C.1 of [ZhouLi2026] assumes at least
three inputs; this statement holds for every `N`. -/
theorem exists_slices_of_flip (hC : ∀ x k, C.out (update x k (!x k)) = !C.out x)
    (i : Fin (N + 1)) :
    ∃ (b : Fin (2 * #(C.readers i)) → ℝ) (a : Fin (2 * #(C.readers i)) → Fin N → ℝ),
      Slices b a := by
  classical
  have hθ : ∀ g, ∃ θ' : ℝ, ∀ x, (C.θ g ≤ C.act g x → θ' < C.act g x) ∧
      (C.act g x < C.θ g → C.act g x < θ') := fun g => exists_strict_threshold _ _
  choose θ' hθ' using hθ
  -- the rows are the pairs of a reader of `i` and a value of bit `i`
  have hm : Fintype.card ({g // g ∈ C.readers i} × Bool) = 2 * #(C.readers i) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
    ring
  set e := Fintype.equivFinOfCardEq hm
  let b : Fin (2 * #(C.readers i)) → ℝ := fun r =>
    C.w (e.symm r).1.val i * signVal (e.symm r).2 - θ' (e.symm r).1.val
  let a : Fin (2 * #(C.readers i)) → Fin N → ℝ := fun r l => C.w (e.symm r).1.val (i.succAbove l)
  have hL : ∀ r y, affineForm (b r) (a r) y
      = C.act (e.symm r).1.val (Fin.insertNth i (e.symm r).2 y) - θ' (e.symm r).1.val := by
    intro r y
    unfold affineForm
    rw [act_insertNth]
    simp only [b, a]
    ring
  have hpos : ∀ g x, C.gate g x = true → 0 < C.act g x - θ' g := by
    intro g x h
    have := (hθ' g x).1 (by simpa [gate] using h)
    linarith
  have hneg : ∀ g x, C.gate g x = false → C.act g x - θ' g < 0 := by
    intro g x h
    have := (hθ' g x).2 (by simpa [gate] using h)
    linarith
  refine ⟨b, a, fun y j => ?_⟩
  by_contra hno
  push Not at hno
  -- every reader keeps its value along the edge, for both values of bit `i`
  have hsame : ∀ g ∈ C.readers i, ∀ v,
      C.gate g (Fin.insertNth i v (update y j (!y j))) = C.gate g (Fin.insertNth i v y) := by
    intro g hg v
    have h := hno (e ⟨⟨g, hg⟩, v⟩)
    rw [hL, hL] at h
    simp only [Equiv.symm_apply_apply] at h
    cases h1 : C.gate g (Fin.insertNth i v (update y j (!y j))) <;>
      cases h2 : C.gate g (Fin.insertNth i v y) <;> try rfl
    · have := hneg _ _ h1
      have := hpos _ _ h2
      nlinarith
    · have := hpos _ _ h1
      have := hneg _ _ h2
      nlinarith
  -- the output flips along both edges and across bit `i`, contradicting `outSum_sub_eq`
  refine C.false_of_outSum_sub_eq (q := Fin.insertNth i true (update y j (!y j)))
    (s := Fin.insertNth i false (update y j (!y j))) ?_ ?_ ?_ (C.outSum_sub_eq hsame)
  · rw [← Bool.not_true, insertNth_not, hC]
  · rw [insertNth_update_not, hC]
  · rw [insertNth_update_not, hC, ← Bool.not_true, insertNth_not, hC, Bool.not_not]

/-- **Depth-two parity wire bound**: a depth-two real-weight threshold circuit with skip wires
whose output flips with every one of its `N + 1` input bits has
`(N + 1) · N ≤ 2 (20 ⌊log₃ N⌋ + 8) · W_in`, so `W_in = Ω(n² / log n)`. Each input is read by at
least `N / (2 (20 ⌊log₃ N⌋ + 8))` bottom gates, by `exists_slices_of_flip` and the edge-slicing
bound `slicing_bound` of [WangZhang2026]. -/
theorem inputWires_ge (hC : ∀ x k, C.out (update x k (!x k)) = !C.out x) :
    (N + 1) * N ≤ 2 * (20 * Nat.log 3 N + 8) * C.inputWires := by
  unfold inputWires
  rw [mul_sum]
  calc (N + 1) * N = ∑ _i : Fin (N + 1), N := by simp
    _ ≤ ∑ i, 2 * (20 * Nat.log 3 N + 8) * #(C.readers i) := by
        refine sum_le_sum fun i _ => ?_
        obtain ⟨b, a, hS⟩ := C.exists_slices_of_flip hC i
        exact (slicing_bound hS).trans (le_of_eq (by ring))

end D2

end Cslib.Circuits.Boolean.WeightedThreshold

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open Finset BitString WeightedThreshold

variable {n : ℕ}

/-- `[b] w = w / 2 - (w / 2) · signVal b`. -/
private theorem ite_eq_half_sub (b : Bool) (w : ℝ) :
    (if b then w else 0) = w / 2 + -(w / 2) * signVal b := by
  cases b <;> simp [signVal]

/-- The depth-two circuit of `D2` read off a leveled circuit at its gate `j`: the bottom gates are
the level-one gates, the output is gate `j`. -/
private noncomputable def ofLeveled (C : LeveledCircuit n ℝ) (j : Fin C.N) : D2 n C.N where
  w g k := if C.level g = 1 then -(C.w g k / 2) else 0
  θ g := C.b g - ∑ k, C.w g k / 2
  β k := -(C.w j k / 2)
  γ g := C.v j g
  θ₀ := C.b j - ∑ k, C.w j k / 2

private theorem sum_ite_eq (w : Fin n → ℝ) (x : Fin n → Bool) :
    (∑ k, if x k then w k else 0) = ∑ k, w k / 2 + ∑ k, -(w k / 2) * signVal (x k) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun k _ => ite_eq_half_sub _ _

private theorem gate_ofLeveled (C : LeveledCircuit n ℝ) (j : Fin C.N) {g : Fin C.N}
    (hg : C.level g = 1) (x : Fin n → Bool) : (ofLeveled C j).gate g x = C.eval x g := by
  rw [C.eval_of_level_one x hg]
  unfold gateValue D2.gate D2.act
  rw [sum_ite_eq]
  simp only [Bool.false_eq_true, ↓reduceIte, sum_const_zero, add_zero]
  simp only [ofLeveled, hg, ↓reduceIte]
  apply decide_eq_decide.2
  constructor <;> intro h <;> linarith

private theorem out_ofLeveled (C : LeveledCircuit n ℝ) (j : Fin C.N) (hj : C.level j ≤ 2)
    (x : Fin n → Bool) : (ofLeveled C j).out x = C.eval x j := by
  rw [C.eval_gate x j]
  have hS : (∑ g, if C.eval x g then C.v j g else 0) =
      ∑ g, (ofLeveled C j).γ g * (if (ofLeveled C j).gate g x then 1 else 0) := by
    refine sum_congr rfl fun g _ => ?_
    by_cases hz : C.v j g = 0
    · simp [ofLeveled, hz]
    · have hlt : C.level g < C.level j := by
        by_contra h
        exact hz (C.v_eq_zero j g h)
      have h1 : C.level g = 1 := by
        have := C.one_le_level g
        omega
      rw [gate_ofLeveled C j h1 x]
      simp only [ofLeveled]
      cases C.eval x g <;> simp
  rw [D2.out_eq_outSum]
  unfold gateValue D2.outSum
  rw [hS, sum_ite_eq]
  simp only [ofLeveled]
  apply decide_eq_decide.2
  constructor <;> intro h <;> linarith

private theorem inputWires_ofLeveled_le (C : LeveledCircuit n ℝ) (j : Fin C.N) :
    (ofLeveled C j).inputWires ≤ C.wires univ := by
  unfold D2.inputWires D2.readers LeveledCircuit.wires
  calc ∑ i, #(univ.filter fun g => (ofLeveled C j).w g i ≠ 0)
      = ∑ g, #(univ.filter fun i => (ofLeveled C j).w g i ≠ 0) := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ g, (#(univ.filter fun i => C.w g i ≠ 0) + #(univ.filter fun i => C.v g i ≠ 0)) := by
        refine sum_le_sum fun g _ => le_add_right (card_le_card fun i hi => ?_)
        rw [mem_filter] at hi ⊢
        refine ⟨mem_univ _, fun h0 => hi.2 ?_⟩
        simp [ofLeveled, h0]

/-- **Depth-two parity wire bound, leveled form**: if gate `j` of level at most two of a leveled
real threshold circuit computes parity on `N + 1` bits, the circuit has
`(N + 1) · N ≤ 2 (20 ⌊log₃ N⌋ + 8) · wires`. A companion of `parity_wire_bound` (Corollary 2 of
Impagliazzo, Paturi and Saks) in depth two: asymptotically, the exponent is `2` up to a logarithm
instead of `3/2`; for small `N` the two exact inequalities can order differently. -/
theorem mul_le_wires_of_parity {N : ℕ} (C : LeveledCircuit (N + 1) ℝ) (j : Fin C.N)
    (hj : C.level j ≤ 2) (hpar : ∀ x, C.eval x j = parity (N + 1) x) :
    (N + 1) * N ≤ 2 * (20 * Nat.log 3 N + 8) * C.wires univ := by
  have hC : ∀ x k, (ofLeveled C j).out (Function.update x k (!x k)) = !(ofLeveled C j).out x := by
    intro x k
    rw [out_ofLeveled C j hj, out_ofLeveled C j hj, hpar, hpar]
    exact parity_update_not x k
  exact ((ofLeveled C j).inputWires_ge hC).trans
    (Nat.mul_le_mul_left _ (inputWires_ofLeveled_le C j))

end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BitString ImpagliazzoPaturiSaks

/-- **Depth-two parity wire bound** for CSLib's weighted threshold circuits: a circuit of depth at
most two computing parity on `N + 1` bits has `(N + 1) · N ≤ 2 (20 ⌊log₃ N⌋ + 8) · wireCount`,
so `Ω(n² / log n)` active wires. It combines the skip-wire elimination of [ZhouLi2026]
(Lemma C.1) and [PaturiSaks1994] (§4) with the edge-slicing bound of [WangZhang2026]
(Theorem 1.1, inequality (2)). It improves `le_of_computes_parity_of_depth_le_two`
asymptotically; for small `N` the two exact inequalities can order differently. -/
theorem mul_le_wireCount_of_computes_parity_of_depth_le_two {N : ℕ}
    (c : Circuit signature (N + 1) 1) (hc : c.Computes interpretation (single (parity (N + 1))))
    (hd : c.depth ≤ 2) : (N + 1) * N ≤ 2 * (20 * Nat.log 3 N + 8) * c.wireCount := by
  cases ho : c.outputs 0 with
  | input i =>
    have hn := le_one_of_computes_parity_of_input c hc ho
    have hN : N = 0 := by omega
    simp [hN]
  | gate j =>
    obtain ⟨hlev, hval⟩ := leveled_of_computes_parity c hc hd ho
    exact (mul_le_wires_of_parity _ j (hlev j) hval).trans
      (Nat.mul_le_mul_left _ (wires_toLeveled_le c.program 2))

end Cslib.Circuits.Boolean.WeightedThreshold
