/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatrixMult.Basic
import CslibFrontier.Computability.Circuit.CriticalPath
import Mathlib.Tactic.Ring

/-!
# Exact `2 n³ - n²` monotone circuit lower bounds for Boolean matrix multiplication

Building on `CslibFrontier.Computability.Circuit.Monotone.MatrixMult.Basic`, this module proves the
exact unconditional lower bounds of **Paterson (1975)** and **Mehlhorn and Galil (1976)** for
monotone Boolean circuits computing `m × p × q` Boolean matrix multiplication over
`Cslib.Circuits.Monotone` (arbitrary Boolean constants `false` and `true` allowed for free)
[Paterson1975], [MehlhornGalil1976]:

1. **Exact `m * p * q` AND-gate lower bound (`le_andCost_of_computes_boolMatMul`):**
   We prove the stronger invariant `S.card * q ≤ C.program.cost andCost` for the partial product
   `F_S(A, B)_{i, j} = (⋁_{(i, k) ∉ S} B_{k, j}) ∨ (⋁_{(i, k) ∈ S} (A_{i, k} ∧ B_{k, j}))` by
   induction on `|S|` and inner strong induction on `C.program.cost andCost`. Fixing `(i₀, k₀) ∈ S`,
   for each column `j : Fin q` tracing backwards along wires satisfying
   `w(x₁(j)) = true ∧ w(e_A) = false ∧ w(z(j)) = false` produces an AND gate
   `g_j = u_j ∧ v_j` with `u_j(e_A) = true` (so `g_j` collapses to `v_j` when `A_{i₀, k₀} := true`).
   If `g_{j₁} = g_{j₂}` for `j₁ ≠ j₂`, a single-gate sandwich replacement replaces `g` directly by
   input `A_{i₀, k₀}` (preserving every minimal `1`-input via `g ≤ A_{i₀, k₀}` and every maximal
   `0`-input via `A_{i₀, k₀} ≤ g`), strictly reducing `andCost`. Hence all `q` gates `g_j` are
   distinct and collapse under `A_{i₀, k₀} := true`.
2. **Exact `m * q * (p - 1)` OR-gate lower bound (`le_orCost_of_computes_boolMatMul`):**
   We prove `q * ∑ i, (|{k | (i, k) ∈ S}| - 1) ≤ C.program.cost orCost` for
   `G_S(A, B)_{i, j} = ⋁_{(i, k) ∈ S} (A_{i, k} ∧ B_{k, j})` by induction on `|S|` and inner strong
   induction on `C.program.cost orCost`. Whenever row `i₀` has two active columns `k₀ ≠ k₁`, for
   each `j : Fin q` tracing backwards along wires satisfying
   `w(x₁(j)) = true ∧ w(t₀) = true ∧ w(z(j)) = false` (where `t₀` is all-`true` except
   `A_{i₀, k₀} = false`) produces an OR gate `g_j = u_j ∨ v_j` with `u_j(t₀) = false`. The
   same single-gate sandwich replacement eliminates any collision `g_{j₁} = g_{j₂}` (`j₁ ≠ j₂`)
   while strictly reducing `orCost`, so all `q` gates `g_j` are distinct and collapse under
   `A_{i₀, k₀} := false`.
3. **Exact monotone complexity (`ecomplexity_boolMatMulFn`, `ecomplexity_boolMatMulFn_square`):**
   Summing the disjoint AND and OR lower bounds matches `boolMatMulCircuit` from
   `CslibFrontier.Computability.Circuit.Monotone.MatrixMult.Basic`:
   `ecomplexity interpretation (boolMatMulFn m p q) = m * q * (2 * p - 1)` (`0 < p`), and
   `ecomplexity interpretation (boolMatMulFn n n n) = 2 * n ^ 3 - n ^ 2` (`0 < n`).

## Main results

* `Cslib.Circuits.Monotone.MatrixMult.le_andCost_of_computes_boolMatMul`:
  `m * p * q ≤ C.program.cost andCost`.
* `Cslib.Circuits.Monotone.MatrixMult.le_orCost_of_computes_boolMatMul`:
  `m * q * (p - 1) ≤ C.program.cost orCost`.
* `Cslib.Circuits.Monotone.MatrixMult.le_binaryCost_of_computes_boolMatMul`:
  `m * q * (2 * p - 1) ≤ C.program.cost binaryCost`.
* `Cslib.Circuits.Monotone.MatrixMult.le_size_of_computes_boolMatMul`:
  `m * q * (2 * p - 1) ≤ C.size`.
* `Cslib.Circuits.Monotone.MatrixMult.ecomplexity_boolMatMulFn`:
  `ecomplexity interpretation (boolMatMulFn m p q) = (m * q * (2 * p - 1) : ℕ)`.
* `Cslib.Circuits.Monotone.MatrixMult.ecomplexity_boolMatMulFn_square`:
  `ecomplexity interpretation (boolMatMulFn n n n) = (2 * n ^ 3 - n ^ 2 : ℕ)`.

## References

* [M. S. Paterson, *Complexity of monotone networks for Boolean matrix product*][Paterson1975]
* [K. Mehlhorn and Z. Galil, *Monotone switching circuits and Boolean matrix
  product*][MehlhornGalil1976]
-/

public section

namespace Cslib.Circuits.Monotone.MatrixMult

open Finset

/-! ### Wire-bypass and input-fixing helpers -/

section Helpers

private def lowerWire {n g k : ℕ} : (w : Wire n g) → w.rank ≤ k → Wire n k
  | .input i, _ => .input i
  | .gate j, h => .gate (Fin.mk j.val h)

private def castWire {n k g : ℕ} (h : k ≤ g) : Wire n k → Wire n g
  | .input i => .input i
  | .gate j => .gate (j.castLE h)

private theorem castWire_lowerWire {n g k : ℕ} (hkg : k ≤ g) (w : Wire n g) (hw : w.rank ≤ k) :
    castWire hkg (lowerWire w hw) = w := by
  cases w <;> rfl

private def buildProgram {n : ℕ} :
    ∀ {g : ℕ}, (∀ k : Fin g, Line signature n k.val) → Program signature n g
  | 0, _ => .empty
  | _ + 1, f => (buildProgram fun k => f k.castSucc).gate (f (Fin.last _))

private theorem buildProgram_lines {n : ℕ} :
    ∀ {g : ℕ} (f : ∀ k : Fin g, Line signature n k.val) (k : Fin g),
      (buildProgram f).lines k = (f k).mapWires (castWire (Nat.le_of_lt k.isLt))
  | 0, _, k => Fin.elim0 k
  | _ + 1, f, k => Fin.lastCases
      (by
        rw [buildProgram, Program.lines_gate_last]
        exact Line.ext rfl (funext fun a => by cases (f (Fin.last _)).wires a <;> rfl))
      (fun j => by
        rw [buildProgram, Program.lines_gate_castSucc, buildProgram_lines (fun i => f i.castSucc) j]
        rcases f j.castSucc with ⟨op, wires⟩
        simp only [Line.mapWires, Line.mk.injEq, heq_eq_eq, true_and]
        funext a
        dsimp only [Function.comp_apply]
        cases wires a <;> rfl) k

private def resolveWire {n g : ℕ} (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → w.rank < (Wire.gate (inputCount := n) k).rank) :
    Wire n g → Wire n g
  | .input i => .input i
  | .gate k =>
      match _h : repl k with
      | none => .gate k
      | some w => resolveWire repl hrepl w
termination_by w => w.rank
decreasing_by exact hrepl k w _h

private theorem rank_resolveWire_le {n g : ℕ} (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → w.rank < (Wire.gate (inputCount := n) k).rank) :
    ∀ w : Wire n g, (resolveWire repl hrepl w).rank ≤ w.rank
  | .input _ => by
    rw [resolveWire]
  | .gate k => by
    rw [resolveWire]
    cases h : repl k with
    | none => exact le_rfl
    | some w' => exact (rank_resolveWire_le repl hrepl w').trans (hrepl k w' h).le
termination_by w => w.rank
decreasing_by exact hrepl k w' h

private def bypassProgram {n g : ℕ} (P : Program signature n g)
    (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → w.rank < (Wire.gate (inputCount := n) k).rank) :
    Program signature n g :=
  buildProgram fun k =>
    if (repl k).isSome then { op := .const false, wires := Fin.elim0 }
    else
      { op := (P.lines k).op
        wires := fun a =>
          lowerWire (resolveWire repl hrepl ((P.lines k).wires a))
            (Nat.le_of_lt_succ ((rank_resolveWire_le repl hrepl _).trans_lt
              (P.rank_lt_of_lines_eq k rfl a))) }

private def bypassCircuit {n o : ℕ} (C : Circuit signature n o)
    (repl : Fin C.size → Option (Wire n C.size))
    (hrepl : ∀ k w, repl k = some w → w.rank < (Wire.gate (inputCount := n) k).rank) :
    Circuit signature n o where
  size := C.size
  program := bypassProgram C.program repl hrepl
  outputs j := resolveWire repl hrepl (C.outputs j)

private theorem cost_bypassProgram_add {n g : ℕ} (P : Program signature n g)
    (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → w.rank < (Wire.gate (inputCount := n) k).rank)
    (cost : Op → ℕ) (hfalse : cost (.const false) = 0) :
    (bypassProgram P repl hrepl).cost cost +
      ∑ k ∈ Finset.univ.filter (fun k : Fin g => (repl k).isSome), cost (P.lines k).op =
      P.cost cost := by
  rw [Program.cost_eq_sum, Program.cost_eq_sum,
    ← Finset.sum_filter_not_add_sum_filter (s := Finset.univ)
      (p := fun k : Fin g => (repl k).isSome) (f := fun k => cost (P.lines k).op)]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bypassProgram, buildProgram_lines]
  by_cases h : (repl k).isSome <;> simp [h, hfalse]

private theorem trace_bypassProgram_rel {n g : ℕ} (P : Program signature n g)
    (repl : Fin g → Option (Wire n g))
    (hrepl : ∀ k w, repl k = some w → w.rank < (Wire.gate (inputCount := n) k).rank)
    (R : Bool → Bool → Prop) (hR_refl : ∀ b, R b b)
    (hR_trans : ∀ {a b c}, R a b → R b c → R a c)
    (hR_op : ∀ op {u v : Fin (signature.Arity op) → Bool},
      (∀ a, R (u a) (v a)) → R (interpretation op u) (interpretation op v))
    (x : Fin n → Bool)
    (hstep : ∀ k w, repl k = some w →
      R (P.trace interpretation x (.gate k)) (P.trace interpretation x w)) :
    ∀ w : Wire n g,
      R (P.trace interpretation x w)
        ((bypassProgram P repl hrepl).trace interpretation x (resolveWire repl hrepl w))
  | .input i => by
    rw [resolveWire]
    exact hR_refl (x i)
  | .gate k => by
    rw [resolveWire]
    cases h : repl k with
    | none =>
      rw [Program.trace_gate, Program.trace_gate,
        show (bypassProgram P repl hrepl).lines k =
          { op := (P.lines k).op
            wires := fun a => resolveWire repl hrepl ((P.lines k).wires a) } by
          rw [bypassProgram, buildProgram_lines]
          simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          exact Line.ext rfl (funext fun a => castWire_lowerWire (Nat.le_of_lt k.isLt) _ _)]
      exact hR_op (P.lines k).op fun a =>
        trace_bypassProgram_rel P repl hrepl R hR_refl hR_trans hR_op x hstep ((P.lines k).wires a)
    | some w' =>
      exact hR_trans (hstep k w' h)
        (trace_bypassProgram_rel P repl hrepl R hR_refl hR_trans hR_op x hstep w')
termination_by w => w.rank
decreasing_by
  · exact P.rank_lt_of_lines_eq k rfl a
  · exact hrepl k w' h

private def fixInputCircuit {n o : ℕ} (C : Circuit signature n o) (v₀ : Fin n) (b : Bool) :
    Circuit signature n o :=
  C.comp
    { size := 1
      program := Program.empty.gate { op := .const b, wires := Fin.elim0 }
      outputs := fun v => if v = v₀ then .gate 0 else .input v }

private theorem eval_fixInputCircuit {n o : ℕ} (C : Circuit signature n o) (v₀ : Fin n) (b : Bool)
    (x : Fin n → Bool) :
    (fixInputCircuit C v₀ b).eval interpretation x =
      C.eval interpretation (Function.update x v₀ b) := by
  rw [fixInputCircuit, Circuit.eval_comp]
  refine congrArg (C.eval interpretation) (funext fun v => ?_)
  by_cases hv : v = v₀
  · subst hv
    simpa [Circuit.eval] using Program.trace_gate_last (Program.empty (σ := signature))
      { op := Op.const b, wires := Fin.elim0 } interpretation x
  · simp [Circuit.eval, hv]

private theorem cost_fixInputCircuit {n o : ℕ} (C : Circuit signature n o) (v₀ : Fin n) (b : Bool)
    (cost : Op → ℕ) (hconst : cost (.const b) = 0) :
    (fixInputCircuit C v₀ b).program.cost cost = C.program.cost cost := by
  rw [fixInputCircuit, Circuit.cost_program_comp, Program.cost_gate, Program.cost_empty, hconst,
    Nat.zero_add]

end Helpers

/-! ### Test inputs, partial matrix products, and unified sandwich replacement -/

section PartialProducts

variable {m p q : ℕ}

/-- Auxiliary input setting `A_{i₀, k₀} = b` and every other entry to `!b`. For `b = true` this is
`e_A` (only `A_{i₀, k₀} = true`), and for `b = false` it is `t₀` (all-`true` except
`A_{i₀, k₀} = false`). -/
private def auxInput (b : Bool) (i₀ : Fin m) (k₀ : Fin p) : Fin (m * p + p * q) → Bool :=
  fun v => cond b (decide (v = idxA m p q i₀ k₀)) (decide (v ≠ idxA m p q i₀ k₀))

/-- Input with only `B_{k, j}` set to `true`. -/
private def singleBInput (k : Fin p) (j : Fin q) : Fin (m * p + p * q) → Bool :=
  fun v => decide (v = idxB m p q k j)

/-- Input with only `A_{i, k}` and `B_{k, j}` set to `true`. -/
private def pairInput (i : Fin m) (k : Fin p) (j : Fin q) : Fin (m * p + p * q) → Bool :=
  fun v => decide (v = idxA m p q i k ∨ v = idxB m p q k j)

/-- Pivot zero input for `(i₀, k₀, j)`: `A_{i₀, k₀} = false`, all other `A` entries `true`,
`B_{k₀, j} = true`, `B_{k, j} = false` for `k ≠ k₀`, and all `B_{·, j'} = true` for `j' ≠ j`. -/
private def zeroPivotInput (i₀ : Fin m) (k₀ : Fin p) (j : Fin q) : Fin (m * p + p * q) → Bool :=
  mkBoolMatMulInput
    (fun i k => decide (¬(i = i₀ ∧ k = k₀)))
    (fun k j' => decide (j' ≠ j ∨ k = k₀))

/-- Unified partial matrix product after setting `A_{i, k} := b` for all `(i, k) ∉ S`.
For `b = true` this gives `F_S` (the AND-gate induction invariant), and for `b = false` this gives
`G_S` (the OR-gate induction invariant). -/
private def partialFn (b : Bool) (S : Finset (Fin m × Fin p))
    (x : Fin (m * p + p * q) → Bool) : Fin (m * q) → Bool :=
  boolMatMulFn m p q
    (mkBoolMatMulInput (fun i k => if (i, k) ∈ S then x (idxA m p q i k) else b)
      (fun k j => x (idxB m p q k j)))

private theorem partialFn_outIdx (b : Bool) (S : Finset (Fin m × Fin p))
    (x : Fin (m * p + p * q) → Bool) (i : Fin m) (j : Fin q) :
    partialFn b S x (outIdx m q i j) =
      decide (∃ k : Fin p,
        ((if (i, k) ∈ S then x (idxA m p q i k) else b) = true) ∧
        x (idxB m p q k j) = true) := by
  simp only [partialFn, boolMatMulFn_outIdx, mkBoolMatMulInput_idxA, mkBoolMatMulInput_idxB]

private theorem partialFn_univ (b : Bool) :
    partialFn b (Finset.univ : Finset (Fin m × Fin p)) = boolMatMulFn m p q := by
  funext x out
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective out
  change partialFn b Finset.univ x (outIdx m q i j) = boolMatMulFn m p q x (outIdx m q i j)
  simp only [partialFn_outIdx, boolMatMulFn_outIdx, Finset.mem_univ, ↓reduceIte]

private theorem partialFn_update (b : Bool) (S : Finset (Fin m × Fin p)) (i₀ : Fin m) (k₀ : Fin p)
    (x : Fin (m * p + p * q) → Bool) :
    partialFn b S (Function.update x (idxA m p q i₀ k₀) b) =
      partialFn b (S.erase (i₀, k₀)) x := by
  refine congrArg (boolMatMulFn m p q) (congrArg₂ mkBoolMatMulInput (funext₂ fun i k => ?_)
    (funext₂ fun k j => Function.update_of_ne (idxA_ne_idxB i₀ k₀ k j).symm _ _))
  by_cases hik : (i, k) = (i₀, k₀)
  · rcases Prod.mk.inj hik with ⟨rfl, rfl⟩
    simp only [Function.update_self, ite_self, Finset.notMem_erase, ↓reduceIte]
  · have hne : idxA m p q i k ≠ idxA m p q i₀ k₀ :=
      fun h => hik (Prod.ext (idxA_injective h).1 (idxA_injective h).2)
    simp only [Function.update_of_ne hne, Finset.mem_erase, ne_eq, hik, not_false_eq_true,
      true_and]

/-- Explicit maximal zero of `partialFn b S (·) (outIdx m q i j)` dominating `x`. -/
private def maxZeroPartial (b : Bool) (S : Finset (Fin m × Fin p)) (i : Fin m) (j : Fin q)
    (x : Fin (m * p + p * q) → Bool) : Fin (m * p + p * q) → Bool :=
  mkBoolMatMulInput
    (fun i' k' => decide (i' ≠ i ∨ (i, k') ∉ S ∨ x (idxA m p q i k') = true))
    (fun k' j' => decide (j' ≠ j ∨ (b = false ∧ (i, k') ∉ S) ∨
      ((i, k') ∈ S ∧ x (idxA m p q i k') = false)))

private theorem le_maxZeroPartial {b : Bool} {S : Finset (Fin m × Fin p)} {i : Fin m} {j : Fin q}
    {x : Fin (m * p + p * q) → Bool} (hx : partialFn b S x (outIdx m q i j) = false)
    (v : Fin (m * p + p * q)) :
    x v ≤ maxZeroPartial b S i j x v := by
  cases hxv : x v
  · exact Bool.false_le _
  · rw [partialFn_outIdx, decide_eq_false_iff_not] at hx
    suffices h : maxZeroPartial b S i j x v = true by rw [h]
    rcases eq_idxA_or_eq_idxB v with ⟨i', k', rfl⟩ | ⟨k', j', rfl⟩
    · simp only [maxZeroPartial, mkBoolMatMulInput_idxA, decide_eq_true_eq]
      rcases eq_or_ne i' i with rfl | hi
      · simp [hxv]
      · simp [hi]
    · simp only [maxZeroPartial, mkBoolMatMulInput_idxB, decide_eq_true_eq]
      by_contra h
      push Not at h
      rcases h with ⟨rfl, hbS, hSA⟩
      refine hx ⟨k', ?_, hxv⟩
      by_cases hS : (i, k') ∈ S
      · simp [hS, Bool.eq_true_of_not_eq_false (hSA hS)]
      · simp [hS, Bool.eq_true_of_not_eq_false fun hb => hS (hbS hb)]

private theorem partialFn_maxZeroPartial_eq_false (b : Bool) (S : Finset (Fin m × Fin p))
    (i : Fin m) (j : Fin q) (x : Fin (m * p + p * q) → Bool) :
    partialFn b S (maxZeroPartial b S i j x) (outIdx m q i j) = false := by
  rw [partialFn_outIdx, decide_eq_false_iff_not]
  rintro ⟨k, hA, hB⟩
  simp only [maxZeroPartial, mkBoolMatMulInput_idxB, ne_eq, not_true_eq_false, false_or,
    decide_eq_true_eq] at hB
  by_cases hS : (i, k) ∈ S <;>
    simp only [hS, ↓reduceIte, maxZeroPartial, mkBoolMatMulInput_idxA, ne_eq, not_true_eq_false,
      false_or, decide_eq_true_eq] at hA <;>
    rcases hB with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all

private theorem pairInput_le_of_eq_true {i : Fin m} {k : Fin p} {j : Fin q}
    {x : Fin (m * p + p * q) → Bool}
    (hA : x (idxA m p q i k) = true) (hB : x (idxB m p q k j) = true)
    (w : Fin (m * p + p * q)) : pairInput i k j w ≤ x w := by
  by_cases hw : w = idxA m p q i k ∨ w = idxB m p q k j
  · rcases hw with rfl | rfl <;> simp [pairInput, hA, hB]
  · simp [pairInput, hw]

private theorem singleBInput_le_of_eq_true {k : Fin p} {j : Fin q}
    {x : Fin (m * p + p * q) → Bool} (hB : x (idxB m p q k j) = true)
    (w : Fin (m * p + p * q)) : singleBInput (m := m) k j w ≤ x w := by
  by_cases hw : w = idxB m p q k j <;> simp [singleBInput, hw, hB]

private theorem trace_eq_false_of_le_zeroPivot {g : ℕ}
    {P : Program signature (m * p + p * q) g} {i₀ : Fin m} {k₀ : Fin p}
    {j j₁ j₂ : Fin q} (hne : j₁ ≠ j₂) {k : Fin g}
    {x₀ : Fin (m * p + p * q) → Bool}
    (hle : ∀ j', j ≠ j' → ∀ w, x₀ w ≤ zeroPivotInput i₀ k₀ j' w)
    (hz1 : P.trace interpretation (zeroPivotInput i₀ k₀ j₁) (.gate k) = false)
    (hz2 : P.trace interpretation (zeroPivotInput i₀ k₀ j₂) (.gate k) = false) :
    P.trace interpretation x₀ (.gate k) = false := by
  by_cases hj1 : j = j₁
  · exact Bool.eq_false_of_le_false
      (hz2 ▸ Program.trace_mono P (hle j₂ fun h => hne (hj1.symm.trans h)) (.gate k))
  · exact Bool.eq_false_of_le_false (hz1 ▸ Program.trace_mono P (hle j₁ hj1) (.gate k))

/-- **Unified single-gate sandwich replacement (Paterson 1975 / Mehlhorn–Galil 1976):**
if a gate `g` of positive `cost` (with `cost (.const false) = 0`) evaluates to `true` on both
`pairInput i₀ k₀ j₁` and `pairInput i₀ k₀ j₂` (`j₁ ≠ j₂`) and to `false` on both
`zeroPivotInput i₀ k₀ j₁` and `zeroPivotInput i₀ k₀ j₂`, then bypassing `g` directly to
`.input (idxA m p q i₀ k₀)` preserves `partialFn b S` while strictly decreasing
`C.program.cost cost`. -/
private theorem exists_lt_cost_of_collision {b : Bool} {S : Finset (Fin m × Fin p)}
    {C : Circuit signature (m * p + p * q) (m * q)}
    (hC : C.Computes interpretation (partialFn b S))
    {cost : Op → ℕ} (hfalse : cost (.const false) = 0)
    {i₀ : Fin m} {k₀ : Fin p} {j₁ j₂ : Fin q} (hne : j₁ ≠ j₂)
    {g : Fin C.size} (hpos : 1 ≤ cost (C.program.lines g).op)
    (hp1 : C.program.trace interpretation (pairInput i₀ k₀ j₁) (.gate g) = true)
    (hp2 : C.program.trace interpretation (pairInput i₀ k₀ j₂) (.gate g) = true)
    (hz1 : C.program.trace interpretation (zeroPivotInput i₀ k₀ j₁) (.gate g) = false)
    (hz2 : C.program.trace interpretation (zeroPivotInput i₀ k₀ j₂) (.gate g) = false) :
    ∃ C' : Circuit signature (m * p + p * q) (m * q),
      C'.Computes interpretation (partialFn b S) ∧
      C'.program.cost cost < C.program.cost cost := by
  let repl : Fin C.size → Option (Wire (m * p + p * q) C.size) :=
    fun k => if k = g then some (.input (idxA m p q i₀ k₀)) else none
  have hrepl_eq {k w} (h : repl k = some w) : k = g ∧ w = .input (idxA m p q i₀ k₀) := by
    by_cases hk : k = g <;> simp only [repl, hk, ↓reduceIte, Option.some.injEq, reduceCtorEq] at h
    exact ⟨hk, h.symm⟩
  let C' := bypassCircuit C repl fun _ _ h => (hrepl_eq h).2.symm ▸ Nat.succ_pos _
  refine ⟨C', fun x => funext fun out => ?_,
    (Nat.lt_add_of_pos_right (hpos.trans (Finset.single_le_sum
      (f := fun k => cost (C.program.lines k).op) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ g, by simp [repl]⟩)))).trans_le
      (cost_bypassProgram_add C.program repl _ cost hfalse).le⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective out
  change C'.eval interpretation x (outIdx m q i j) = partialFn b S x (outIdx m q i j)
  have heval (y) := congrFun (hC y) (outIdx m q i j)
  cases hval : partialFn b S x (outIdx m q i j) with
  | true =>
    have htrue (x₀) (hle_x : ∀ w, x₀ w ≤ x w)
        (hgle : C.program.trace interpretation x₀ (.gate g) ≤ x₀ (idxA m p q i₀ k₀))
        (horig : partialFn b S x₀ (outIdx m q i j) = true) :
        C'.eval interpretation x (outIdx m q i j) = true :=
      Bool.eq_true_of_true_le <|
        (((show C.program.trace interpretation x₀ (C.outputs (outIdx m q i j)) = true from
            (heval x₀).trans horig) ▸
          trace_bypassProgram_rel C.program repl _ (· ≤ ·) Bool.le_refl le_trans
            (fun op _ _ h => interpretation_mono op h) x₀
            (fun _ _ h => (hrepl_eq h).1.symm ▸ (hrepl_eq h).2.symm ▸ hgle)
            (C.outputs (outIdx m q i j)))).trans (Circuit.eval_mono C' hle_x _)
    rw [partialFn_outIdx, decide_eq_true_eq] at hval
    rcases hval with ⟨k, hA, hB⟩
    have hBz {j'} (hj' : j ≠ j') : zeroPivotInput i₀ k₀ j' (idxB m p q k j) = true :=
      (mkBoolMatMulInput_idxB _ _ k j).trans (decide_eq_true (Or.inl hj'))
    by_cases hS : (i, k) ∈ S <;> simp only [hS, ↓reduceIte] at hA
    · refine htrue (pairInput i k j) (pairInput_le_of_eq_true hA hB) ?_
        ((partialFn_outIdx b S _ i j).trans (decide_eq_true ⟨k,
          by simp only [hS, ↓reduceIte, pairInput, true_or, decide_true],
          decide_eq_true (Or.inr rfl)⟩))
      by_cases hik : i = i₀ ∧ k = k₀
      · rcases hik with ⟨rfl, rfl⟩
        simp [pairInput]
      · exact (trace_eq_false_of_le_zeroPivot hne (fun _ hj' => pairInput_le_of_eq_true
          ((mkBoolMatMulInput_idxA _ _ i k).trans (decide_eq_true hik)) (hBz hj')) hz1 hz2).symm ▸
          Bool.false_le _
    · exact htrue (singleBInput (m := m) k j) (singleBInput_le_of_eq_true hB)
        ((trace_eq_false_of_le_zeroPivot hne (fun _ hj' =>
          singleBInput_le_of_eq_true (hBz hj')) hz1 hz2).symm ▸ Bool.false_le _)
        ((partialFn_outIdx b S _ i j).trans (decide_eq_true
          ⟨k, by simp only [hS, ↓reduceIte, hA], decide_eq_true rfl⟩))
  | false =>
    let z := maxZeroPartial b S i j x
    have hleg : z (idxA m p q i₀ k₀) ≤ C.program.trace interpretation z (.gate g) :=
      match hAz : z (idxA m p q i₀ k₀) with
      | false => Bool.false_le _
      | true =>
        let hpick (j' : Fin q) (hj' : j' ≠ j)
            (hp : C.program.trace interpretation (pairInput i₀ k₀ j') (.gate g) = true) :=
          hp ▸ Program.trace_mono C.program (pairInput_le_of_eq_true hAz
            ((mkBoolMatMulInput_idxB _ _ k₀ j').trans (decide_eq_true (Or.inl hj')))) (.gate g)
        if hj1 : j₁ = j then hpick j₂ (fun h => hne (hj1.trans h.symm)) hp2
        else hpick j₁ hj1 hp1
    exact Bool.eq_false_of_le_false ((Circuit.eval_mono C' (le_maxZeroPartial hval) _).trans
      (((heval z).trans (partialFn_maxZeroPartial_eq_false b S i j x)) ▸
        trace_bypassProgram_rel C.program repl _ (fun a b => b ≤ a) Bool.le_refl
          (fun h₁ h₂ => le_trans h₂ h₁) (fun op _ _ h => interpretation_mono op h) z
          (fun _ _ h => (hrepl_eq h).1.symm ▸ (hrepl_eq h).2.symm ▸ hleg)
          (C.outputs (outIdx m q i j))))

/-- Injectively bypassing `q` unit-cost gates that collapse to lower-ranked wires once
`A_{i₀, k₀}` is fixed to `b` yields a circuit for `partialFn b (S.erase (i₀, k₀))` whose `cost`
drops by at least `q`. -/
private theorem exists_erased_of_injective_collapse {b : Bool} {S : Finset (Fin m × Fin p)}
    {C : Circuit signature (m * p + p * q) (m * q)}
    (hC : C.Computes interpretation (partialFn b S))
    {cost : Op → ℕ} (hconst_b : cost (.const b) = 0) (hconst_f : cost (.const false) = 0)
    {i₀ : Fin m} {k₀ : Fin p}
    {g : Fin q → Fin C.size} (hinj : Function.Injective g)
    (child : Fin q → Wire (m * p + p * q) C.size)
    (hrank : ∀ j, (child j).rank < (Wire.gate (inputCount := m * p + p * q) (g j)).rank)
    (hunit : ∀ j, cost (C.program.lines (g j)).op = 1)
    (hcoll : ∀ (x : Fin (m * p + p * q) → Bool) (j : Fin q),
      C.program.trace interpretation (Function.update x (idxA m p q i₀ k₀) b) (.gate (g j)) =
        C.program.trace interpretation (Function.update x (idxA m p q i₀ k₀) b) (child j)) :
    ∃ C' : Circuit signature (m * p + p * q) (m * q),
      C'.Computes interpretation (partialFn b (S.erase (i₀, k₀))) ∧
      C'.program.cost cost + q ≤ C.program.cost cost := by
  let repl : Fin C.size → Option (Wire (m * p + p * q) C.size) :=
    Function.extend g (fun j => some (child j)) (fun _ => none)
  have hrepl_eq {k w} (h : repl k = some w) : ∃ j, g j = k ∧ w = child j := by
    by_cases hk : k ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hk
      exact ⟨j, rfl, (Option.some.inj
        ((hinj.extend_apply (fun j => some (child j)) (fun _ => none) j).symm.trans h)).symm⟩
    · exact nomatch (Function.extend_apply' _ _ _ hk).symm.trans h
  refine ⟨fixInputCircuit (bypassCircuit C repl fun _ _ h =>
      (hrepl_eq h).elim fun j hj => hj.1 ▸ hj.2 ▸ hrank j) (idxA m p q i₀ k₀) b, fun x => ?_, ?_⟩
  · rw [eval_fixInputCircuit, ← partialFn_update b S i₀ k₀ x, ← hC]
    exact funext fun j => (trace_bypassProgram_rel C.program repl _ (· = ·) (fun _ => rfl)
      Eq.trans (fun op _ _ h => congrArg (interpretation op) (funext h)) _
      (fun _ _ h => (hrepl_eq h).elim fun j hj => hj.1 ▸ hj.2 ▸ hcoll x j) (C.outputs j)).symm
  · rw [cost_fixInputCircuit _ _ _ cost hconst_b]
    refine (Nat.add_le_add_left ((show q = ∑ k ∈ Finset.univ.image g, cost (C.program.lines k).op by
        rw [Finset.sum_image fun _ _ _ _ h => hinj h]
        simp only [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one]).trans_le (Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun j _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          congrArg Option.isSome (hinj.extend_apply (fun j => some (child j)) _ j)⟩))) _).trans
      (cost_bypassProgram_add C.program repl _ cost hconst_f).le

end PartialProducts

/-! ### Unified AND/OR inductive lower bound (Paterson 1975 / Mehlhorn–Galil 1976) -/

section GateLowerBounds

variable {m p q : ℕ}

/-- Unified inductive lower bound for `andCost` (`b = true`) and `orCost` (`b = false`) on
`partialFn b S`. Whenever a potential `pot S` either vanishes or exposes a pivot `(i₀, k₀) ∈ S`
whose erasure drops `pot` by `1` while `partialFn b S (auxInput b i₀ k₀)` vanishes on row `i₀`
(with value `!b`), any monotone circuit computing `partialFn b S` has at least `pot S * q`
gates of type `cond b .and .or`. -/
private theorem potential_mul_le_gateCost_of_computes_partialFn
    (b : Bool) (pot : Finset (Fin m × Fin p) → ℕ)
    (hstep : ∀ S : Finset (Fin m × Fin p), pot S = 0 ∨
      ∃ (i₀ : Fin m) (k₀ : Fin p), (i₀, k₀) ∈ S ∧
        pot S = pot (S.erase (i₀, k₀)) + 1 ∧
        ∀ j : Fin q, partialFn b S (auxInput (q := q) b i₀ k₀) (outIdx m q i₀ j) = !b)
    (S : Finset (Fin m × Fin p)) (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (partialFn b S)) :
    pot S * q ≤ C.program.cost (cond b andCost orCost) := by
  let cost := cond b andCost orCost
  induction hs : S.card using Nat.strong_induction_on generalizing S C with
  | _ s ihS =>
    induction hc : C.program.cost cost using Nat.strong_induction_on generalizing C with
    | _ c ihC =>
      rcases hstep S with hzero | ⟨i₀, k₀, hik, hpot_er, haux_out⟩
      · exact (by rw [hzero, Nat.zero_mul] : pot S * q = 0) ▸ Nat.zero_le _
      · let tr := C.program.trace interpretation
        let a₀ := idxA m p q i₀ k₀
        let aux := auxInput (q := q) b i₀ k₀
        have hmono_aux {w x} (hx : x a₀ = b) (hw : tr aux w = b) : tr x w = b := by
          cases b
          · exact Bool.eq_false_of_le_false (hw ▸ Program.trace_mono C.program (fun v =>
              if hv : v = a₀ then hv.symm ▸ hx.symm ▸ Bool.false_le _
              else le_of_le_of_eq (Bool.le_true _) (decide_eq_true hv).symm) w)
          · exact Bool.eq_true_of_true_le (hw ▸ Program.trace_mono C.program (fun v =>
              if hv : v = a₀ then hv.symm ▸ hx.symm ▸ Bool.le_true _
              else le_of_eq_of_le (decide_eq_false hv) (Bool.false_le _)) w)
        let Wit (j : Fin q) (w : Wire (m * p + p * q) C.size) : Prop :=
          tr (pairInput i₀ k₀ j) w = true ∧ tr aux w = !b ∧ tr (zeroPivotInput i₀ k₀ j) w = false
        let Goal (j : Fin q) : Prop :=
          ∃ (g : Fin C.size) (v : Wire (m * p + p * q) C.size),
            (C.program.lines g).op = cond b .and .or ∧ v.rank < g.val + 1 ∧
            tr (pairInput i₀ k₀ j) (.gate g) = true ∧
            tr (zeroPivotInput i₀ k₀ j) (.gate g) = false ∧
            ∀ x, x a₀ = b → tr x (.gate g) = tr x v
        have hex : ∀ j : Fin q, Goal j := fun j =>
          C.program.wire_induction (P := fun w => Wit j w → Goal j)
            (fun v ⟨hp1, haux, hz⟩ => by
              rcases of_decide_eq_true hp1 with rfl | rfl
              · cases b <;> simp [tr, aux, auxInput] at haux
              · simp [tr, zeroPivotInput] at hz)
            (fun k ih ⟨hp1, haux, hz⟩ => by
              have hgate (x) := C.program.trace_gate interpretation x k
              have hlt := C.program.rank_lt_of_lines_eq k rfl
              revert ih hgate hlt
              generalize hline : C.program.lines k = l
              rcases l with ⟨op, wires⟩
              intro ih hgate hlt
              have hbin (c' : Bool) (wires : Fin 2 → _)
                  (hop : (C.program.lines k).op = cond c' .and .or)
                  (ih : ∀ a : Fin 2, Wit j (wires a) → Goal j)
                  (hlt : ∀ a : Fin 2, (wires a).rank < k.val + 1)
                  (hg : ∀ x, tr x (.gate k) = cond c' and or (tr x (wires 0)) (tr x (wires 1))) :
                  Goal j := by
                have hdesc (h0 : tr aux (wires 0) = !b) (h1 : tr aux (wires 1) = !b) : Goal j := by
                  have hp1' := hg (pairInput i₀ k₀ j) ▸ hp1
                  have hz' := hg (zeroPivotInput i₀ k₀ j) ▸ hz
                  cases c' <;> simp only [Bool.cond_true, Bool.cond_false, Bool.and_eq_true,
                      Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff] at hp1' hz'
                  · exact hp1'.elim (fun h => ih 0 ⟨h, h0, hz'.1⟩) fun h => ih 1 ⟨h, h1, hz'.2⟩
                  · exact hz'.elim (fun h => ih 0 ⟨hp1'.1, h0, h⟩) fun h => ih 1 ⟨hp1'.2, h1, h⟩
                by_cases hcb : c' = b
                · subst hcb
                  by_cases h0 : tr aux (wires 0) = c'
                  · exact ⟨k, wires 1, hop, hlt 1, hp1, hz, fun x hx =>
                      (hg x).trans ((hmono_aux hx h0).symm ▸ by cases c' <;> rfl)⟩
                  · by_cases h1 : tr aux (wires 1) = c'
                    · exact ⟨k, wires 0, hop, hlt 0, hp1, hz, fun x hx => (hg x).trans
                        ((hmono_aux hx h1).symm ▸ by cases c' <;> cases tr x (wires 0) <;> rfl)⟩
                    · exact hdesc (Bool.eq_not_iff.mpr h0) (Bool.eq_not_iff.mpr h1)
                · obtain rfl : c' = !b := Bool.eq_not_iff.mpr hcb
                  have haux' := hg aux ▸ haux
                  cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.cond_true,
                      Bool.cond_false, Bool.and_eq_true, Bool.or_eq_false_iff] at haux' <;>
                    exact hdesc haux'.1 haux'.2
              rcases op with (_ | _) | _ | _
              · exact Bool.noConfusion ((hgate (pairInput i₀ k₀ j)).symm.trans hp1)
              · exact Bool.noConfusion ((hgate (zeroPivotInput i₀ k₀ j)).symm.trans hz)
              · exact hbin true wires (congrArg Line.op hline) ih hlt hgate
              · exact hbin false wires (congrArg Line.op hline) ih hlt hgate)
            (C.outputs (outIdx m q i₀ j))
            ⟨(congrFun (hC _) _).trans ((partialFn_outIdx b S _ i₀ j).trans (decide_eq_true ⟨k₀,
                by simp only [hik, ↓reduceIte, pairInput, true_or, decide_true],
                decide_eq_true (Or.inr rfl)⟩)),
              (congrFun (hC _) _).trans (haux_out j),
              (congrFun (hC _) _).trans ((partialFn_outIdx b S _ i₀ j).trans (decide_eq_false
                fun ⟨k, hA, hB⟩ => by
                  obtain rfl := (of_decide_eq_true
                    ((mkBoolMatMulInput_idxB _ _ k j).symm.trans hB)).resolve_left (not_not.mpr rfl)
                  simp [hik, zeroPivotInput] at hA))⟩
        choose g child hop hrank hp1 hz hcoll using hex
        by_cases hinj : Function.Injective g
        · obtain ⟨C_next, hC_next, hcost_next⟩ :=
            exists_erased_of_injective_collapse hC (cost := cost) (by cases b <;> rfl)
              (by cases b <;> rfl) (i₀ := i₀) (k₀ := k₀) hinj child hrank
              (fun j => hop j ▸ by cases b <;> rfl)
              (fun x j => hcoll j _ (Function.update_self _ b x))
          rw [hpot_er, Nat.add_mul, one_mul]
          exact hc ▸ (Nat.add_le_add_right (ihS _ (hs ▸ Finset.card_erase_lt_of_mem hik) _ C_next
            hC_next rfl) q).trans hcost_next
        · obtain ⟨j₁, j₂, hgeq, hne⟩ := Function.not_injective_iff.mp hinj
          obtain ⟨C', hC', hlt⟩ := exists_lt_cost_of_collision hC (cost := cost)
            (by cases b <;> rfl) hne (hop j₁ ▸ by cases b <;> decide)
            (hp1 j₁) (hgeq ▸ hp1 j₂) (hz j₁) (hgeq ▸ hz j₂)
          exact hc ▸ (ihC _ (hc ▸ hlt) C' hC' rfl).trans hlt.le

/-- **Paterson (1975) / Mehlhorn–Galil (1976) exact AND-gate lower bound** [Paterson1975],
[MehlhornGalil1976]: every monotone Boolean circuit computing `m × p × q` Boolean matrix
multiplication (with Boolean constants allowed for free) contains at least `m * p * q` binary AND
gates (`n ^ 3` for `n × n`). -/
theorem le_andCost_of_computes_boolMatMul {m p q : ℕ}
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (boolMatMulFn m p q)) :
    m * p * q ≤ C.program.cost andCost := by
  rw [← partialFn_univ true] at hC
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Bool.cond_true] using
    potential_mul_le_gateCost_of_computes_partialFn true Finset.card (fun S => by
      by_cases hEmpty : S = ∅
      · exact Or.inl (hEmpty ▸ Finset.card_empty)
      · obtain ⟨⟨i₀, k₀⟩, hik⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
        refine Or.inr ⟨i₀, k₀, hik, (Finset.card_erase_add_one hik).symm, fun j => ?_⟩
        rw [partialFn_outIdx, Bool.not_true, decide_eq_false_iff_not]
        rintro ⟨k, _, hB⟩
        exact idxA_ne_idxB i₀ k₀ k j (of_decide_eq_true hB).symm) Finset.univ C hC

/-- Row-wise OR-gate potential `∑ i : Fin m, (|{k | (i, k) ∈ S}| - 1)`. -/
private def orPotential (S : Finset (Fin m × Fin p)) : ℕ :=
  ∑ i : Fin m, ((Finset.univ.filter fun k : Fin p => (i, k) ∈ S).card - 1)

private theorem orPotential_erase_of_two_le {S : Finset (Fin m × Fin p)}
    {i₀ : Fin m} {k₀ : Fin p} (hk₀ : (i₀, k₀) ∈ S)
    (hi₀ : 2 ≤ (Finset.univ.filter fun k : Fin p => (i₀, k) ∈ S).card) :
    orPotential S = orPotential (S.erase (i₀, k₀)) + 1 := by
  unfold orPotential
  have her : ∀ i ∈ Finset.univ.erase i₀,
      (Finset.univ.filter fun k : Fin p => (i, k) ∈ S.erase (i₀, k₀)) =
        Finset.univ.filter fun k : Fin p => (i, k) ∈ S := fun i hi => by
    ext k
    simp [Finset.mem_erase, (Finset.mem_erase.mp hi).1]
  have hi0_eq : (Finset.univ.filter fun k : Fin p => (i₀, k) ∈ S.erase (i₀, k₀)).card =
      (Finset.univ.filter fun k : Fin p => (i₀, k) ∈ S).card - 1 := by
    rw [← Finset.card_erase_of_mem (a := k₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩)]
    refine congrArg Finset.card ?_
    ext k
    simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      Finset.sum_congr rfl fun i hi => by rw [← her i hi], hi0_eq]
  omega

/-- **Paterson (1975) / Mehlhorn–Galil (1976) exact OR-gate lower bound** [Paterson1975],
[MehlhornGalil1976]: every monotone Boolean circuit computing `m × p × q` Boolean matrix
multiplication (with Boolean constants allowed for free) contains at least `m * q * (p - 1)` binary
OR gates (`n ^ 3 - n ^ 2` for `n × n`). -/
theorem le_orCost_of_computes_boolMatMul {m p q : ℕ}
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (boolMatMulFn m p q)) :
    m * q * (p - 1) ≤ C.program.cost orCost := by
  rw [← partialFn_univ false] at hC
  have h := potential_mul_le_gateCost_of_computes_partialFn false orPotential (fun S => by
    by_cases hrow : ∃ i₀ : Fin m, 2 ≤ (Finset.univ.filter fun k : Fin p => (i₀, k) ∈ S).card
    · obtain ⟨i₀, hi₀⟩ := hrow
      obtain ⟨k₀, hk₀, k₁, hk₁, hk01⟩ :=
        Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hi₀)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₀ hk₁
      refine Or.inr ⟨i₀, k₀, hk₀, orPotential_erase_of_two_le hk₀ hi₀, fun j => ?_⟩
      rw [partialFn_outIdx, Bool.not_false, decide_eq_true_eq]
      exact ⟨k₁, by
          simp only [hk₁, ↓reduceIte, auxInput, Bool.cond_false, ne_eq, decide_eq_true_eq]
          exact fun h => hk01 (idxA_injective h).2.symm,
        by simp [auxInput, (idxA_ne_idxB i₀ k₀ k₁ j).symm]⟩
    · push Not at hrow
      exact Or.inl (Finset.sum_eq_zero fun i _ =>
        Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ (hrow i))))
    Finset.univ C hC
  rw [show orPotential (Finset.univ : Finset (Fin m × Fin p)) = m * (p - 1) by simp [orPotential],
    ← Nat.mul_right_comm] at h
  exact h

end GateLowerBounds

/-! ### Part 3: Combined exact monotone circuit complexity `m * q * (2 * p - 1)` and `2 n³ - n²` -/

section ExactComplexity

/-- Every monotone circuit computing `m × p × q` Boolean matrix multiplication uses at least
`m * q * (2 * p - 1)` binary (`AND` + `OR`) gates, even when Boolean constants are free. -/
theorem le_binaryCost_of_computes_boolMatMul {m p q : ℕ}
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (boolMatMulFn m p q)) :
    m * q * (2 * p - 1) ≤ C.program.cost binaryCost := by
  rw [← Circuit.cost_andCost_add_cost_orCost]
  cases p with
  | zero => exact Nat.zero_le _
  | succ p' =>
    have := le_andCost_of_computes_boolMatMul C hC
    have := le_orCost_of_computes_boolMatMul C hC
    have : m * q * (2 * (p' + 1) - 1) = m * (p' + 1) * q + m * q * (p' + 1 - 1) := by
      rw [show 2 * (p' + 1) - 1 = (p' + 1) + p' by omega, Nat.add_sub_cancel]
      ring
    omega

/-- Every monotone circuit computing `m × p × q` Boolean matrix multiplication has total size at
least `m * q * (2 * p - 1)`. -/
theorem le_size_of_computes_boolMatMul {m p q : ℕ}
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (boolMatMulFn m p q)) :
    m * q * (2 * p - 1) ≤ C.size :=
  (le_binaryCost_of_computes_boolMatMul C hC).trans (Circuit.cost_binaryCost_le_size C)

/-- **Paterson (1975) / Mehlhorn–Galil (1976) exact monotone circuit complexity theorem**
[Paterson1975], [MehlhornGalil1976]: the exact monotone circuit complexity of `m × p × q` Boolean
matrix multiplication (`0 < p`) is `m * q * (2 * p - 1)`. -/
theorem ecomplexity_boolMatMulFn (m p q : ℕ) (hp : 0 < p) :
    ecomplexity interpretation (boolMatMulFn m p q) = (m * q * (2 * p - 1) : ℕ) :=
  le_antisymm (ecomplexity_boolMatMulFn_le m p q hp)
    (le_ecomplexity_iff.mpr fun C hC => by exact_mod_cast le_size_of_computes_boolMatMul C hC)

/-- **Square exact monotone circuit complexity:** the exact monotone circuit complexity of `n × n`
Boolean matrix multiplication (`0 < n`) is `2 * n ^ 3 - n ^ 2`. -/
theorem ecomplexity_boolMatMulFn_square (n : ℕ) (hn : 0 < n) :
    ecomplexity interpretation (boolMatMulFn n n n) = (2 * n ^ 3 - n ^ 2 : ℕ) := by
  rw [ecomplexity_boolMatMulFn n n n hn]
  congr 1
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k =>
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    exact (Nat.sub_eq_of_eq_add (by ring)).symm

end ExactComplexity

end Cslib.Circuits.Monotone.MatrixMult
