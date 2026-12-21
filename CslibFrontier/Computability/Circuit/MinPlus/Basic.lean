/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Pi
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Complexity
public import Cslib.Computability.Circuit.Program
public import Cslib.Computability.Circuit.Signature
public import Cslib.Computability.Circuit.Simulation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Computability.Circuit.CriticalPath
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Tropical `(min, +)` straight-line programs and syntactic linear-form semantics

This module instantiates the canonical `Cslib.Circuits` straight-line program and circuit framework
with the tropical `(min, +)` basis over `ℝ` (arbitrary real constants, binary `+`, and binary
`min`), following [Kerr1970].

1. **Basis and gate costs (`Cslib.Circuits.MinPlus`):**
   * `Op`, `signature`, and `interpretation`: real constants (`0`-ary), binary addition (`+`), and
     binary minimum (`min`).
   * `addCost`, `minCost`: operation cost functions for counting addition and minimum gates via
     upstream `Cslib.Circuits.Program.cost`.
2. **Tropical matrix multiplication and exact upper bound:**
   * `inputA`, `inputB`, `mkMatMulInput`, and `minPlusMatMulFn m p q hp`: the
     `m × p × q` `(min, +)` product `(A ⊗ B)_{i, j} = min_k (A_{i, k} + B_{k, j})` for `0 < p`
     (with outputs indexed directly by `finProdFinEquiv (i, j)`).
   * `minPlusMatMulCircuit`: explicit naive circuit computing `minPlusMatMulFn m p q hp` with
     exactly `m * p * q` addition gates (`minPlusMatMulCircuit_addCost`), `m * q * (p - 1)`
     minimum gates (`minPlusMatMulCircuit_minCost`), and total size `m * q * (2 * p - 1)`
     (`minPlusMatMulCircuit_size`, `ecomplexity_minPlusMatMulFn_le`).
3. **Syntactic linear-form semantics (`LinearForm`, `formsInterpretation`, `wireForms`):**
   * Every wire evaluates to the minimum of a finite nonempty set of affine linear forms with
     natural-number variable coefficients (`trace_eq_inf'_wireForms`), proved via a
     `Cslib.Circuits.Homomorphism` into `interpretation`.
   * `ConstReaches`: additive-constant reachability along `min` gates and `+ const` gates,
     preserving linear-form coefficients up to an additive constant shift
     (`ConstReaches.exists_shift`).
   * **Single-point triple extraction (`mem_wireForms_triple_of_computes`)** and **master support
     criterion (`exists_pair_mem_support_of_mem_output_wireForms`)**, yielding the forbidden-form
     lemmas (`not_constForm_mem_output_wireForms`, `not_single_mem_output_wireForms`,
     `not_twoA_mem_output_wireForms`, `not_twoB_mem_output_wireForms`,
     `eq_of_triple_mem_output_wireForms`) toward Kerr's [Kerr1970] exact `m * p * q` addition-gate
     and `m * q * (p - 1)` minimum-gate lower bounds (the matching gate-count lower bounds
     themselves are not yet proved here and are tracked in issue #3076).

## Main definitions

* `Cslib.Circuits.MinPlus.Op`, `Cslib.Circuits.MinPlus.signature`,
  `Cslib.Circuits.MinPlus.interpretation`
* `Cslib.Circuits.MinPlus.addCost`, `Cslib.Circuits.MinPlus.minCost`
* `Cslib.Circuits.MinPlus.inputA`, `Cslib.Circuits.MinPlus.inputB`,
  `Cslib.Circuits.MinPlus.mkMatMulInput`, `Cslib.Circuits.MinPlus.minPlusMatMulFn`,
  `Cslib.Circuits.MinPlus.minSumCircuit`, `Cslib.Circuits.MinPlus.minPlusMatMulCircuit`
* `Cslib.Circuits.MinPlus.LinearForm`, `Cslib.Circuits.MinPlus.NonemptyForms`,
  `Cslib.Circuits.MinPlus.formsInterpretation`, `Cslib.Circuits.MinPlus.wireForms`,
  `Cslib.Circuits.MinPlus.ConstReaches`

## Main results

* `Cslib.Circuits.MinPlus.minPlusMatMulCircuit_size`,
  `Cslib.Circuits.MinPlus.minPlusMatMulCircuit_addCost`,
  `Cslib.Circuits.MinPlus.minPlusMatMulCircuit_minCost`,
  `Cslib.Circuits.MinPlus.minPlusMatMulCircuit_computes`,
  `Cslib.Circuits.MinPlus.ecomplexity_minPlusMatMulFn_le`
* `Cslib.Circuits.MinPlus.trace_eq_inf'_wireForms`,
  `Cslib.Circuits.MinPlus.ConstReaches.exists_shift`,
  `Cslib.Circuits.MinPlus.ConstReaches.trans`,
  `Cslib.Circuits.MinPlus.exists_pairBirthAddGate`,
  `Cslib.Circuits.MinPlus.mem_wireForms_finSum_of_eval_eq`,
  `Cslib.Circuits.MinPlus.mem_wireForms_pairForm_of_eval_eq`
* `Cslib.Circuits.MinPlus.mem_wireForms_triple_of_computes`,
  `Cslib.Circuits.MinPlus.exists_pair_mem_support_of_mem_output_wireForms`,
  `Cslib.Circuits.MinPlus.not_constForm_mem_output_wireForms`,
  `Cslib.Circuits.MinPlus.not_single_mem_output_wireForms`,
  `Cslib.Circuits.MinPlus.not_twoA_mem_output_wireForms`,
  `Cslib.Circuits.MinPlus.not_twoB_mem_output_wireForms`,
  `Cslib.Circuits.MinPlus.eq_of_triple_mem_output_wireForms`

## References

* [L. R. Kerr, *The Effect of Algebraic Structure on the Computational Complexity of Matrix
  Multiplication*][Kerr1970]
-/

public section

namespace Cslib.Circuits.MinPlus

open Finset

/-! ### Tropical `(min, +)` signature, interpretation, and gate counts -/

/-- Operations of the tropical `(min, +)` basis over `ℝ`. -/
inductive Op where
  /-- An arbitrary real constant. -/
  | const (c : ℝ)
  /-- Binary addition. -/
  | add
  /-- Binary minimum. -/
  | min

/-- The tropical `(min, +)` signature: real constants (`0`-ary), binary `+`, and binary `min`. -/
abbrev signature : Signature where
  Op := Op
  Arity
    | .const _ => 0
    | .add | .min => 2

/-- Standard real-valued interpretation of the tropical `(min, +)` basis. -/
@[expose] noncomputable def interpretation : Interpretation signature ℝ
  | .const c, _ => c
  | .add, args => args 0 + args 1
  | .min, args => min (args 0) (args 1)

@[simp]
theorem interpretation_const (c : ℝ) (args : Fin 0 → ℝ) :
    interpretation (.const c) args = c :=
  rfl

@[simp]
theorem interpretation_add (args : Fin 2 → ℝ) :
    interpretation .add args = args 0 + args 1 :=
  rfl

@[simp]
theorem interpretation_min (args : Fin 2 → ℝ) :
    interpretation .min args = min (args 0) (args 1) :=
  rfl

/-- Count binary addition gates, with constants and minimum gates free (for `Program.cost`). -/
@[expose] def addCost : Op → ℕ
  | .add => 1
  | _ => 0

@[simp] theorem addCost_add : addCost .add = 1 := rfl
@[simp] theorem addCost_min : addCost .min = 0 := rfl
@[simp] theorem addCost_const (c : ℝ) : addCost (.const c) = 0 := rfl

/-- Count binary minimum gates, with constants and addition gates free (for `Program.cost`). -/
@[expose] def minCost : Op → ℕ
  | .min => 1
  | _ => 0

@[simp] theorem minCost_min : minCost .min = 1 := rfl
@[simp] theorem minCost_add : minCost .add = 0 := rfl
@[simp] theorem minCost_const (c : ℝ) : minCost (.const c) = 0 := rfl

/-! ### Matrix multiplication indexing and `(min, +)` product -/

/-- Input wire index of matrix entry `A_{i, k}` in an `m × p × q` matrix product. -/
@[expose] def inputA (m p q : ℕ) (i : Fin m) (k : Fin p) : Fin (m * p + p * q) :=
  finSumFinEquiv (Sum.inl (finProdFinEquiv (i, k)))

/-- Input wire index of matrix entry `B_{k, j}` in an `m × p × q` matrix product. -/
@[expose] def inputB (m p q : ℕ) (k : Fin p) (j : Fin q) : Fin (m * p + p * q) :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (k, j)))

theorem inputA_injective {m p q : ℕ} {i₁ i₂ : Fin m} {k₁ k₂ : Fin p}
    (h : inputA m p q i₁ k₁ = inputA m p q i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ :=
  Prod.mk.inj (finProdFinEquiv.injective (Sum.inl.inj (finSumFinEquiv.injective h)))

theorem inputB_injective {m p q : ℕ} {k₁ k₂ : Fin p} {j₁ j₂ : Fin q}
    (h : inputB m p q k₁ j₁ = inputB m p q k₂ j₂) : k₁ = k₂ ∧ j₁ = j₂ :=
  Prod.mk.inj (finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h)))

theorem inputA_ne_inputB {m p q : ℕ} (i : Fin m) (k₁ k₂ : Fin p) (j : Fin q) :
    inputA m p q i k₁ ≠ inputB m p q k₂ j :=
  fun h => nomatch finSumFinEquiv.injective h

/-- Pack two matrices `A : Fin m → Fin p → α` and `B : Fin p → Fin q → α` into an input vector
`Fin (m * p + p * q) → α`. -/
@[expose] def mkMatMulInput {α : Type*} {m p q : ℕ}
    (A : Fin m → Fin p → α) (B : Fin p → Fin q → α) : Fin (m * p + p * q) → α := fun v =>
  match finSumFinEquiv.symm v with
  | Sum.inl idx => let (i, k) := finProdFinEquiv.symm idx; A i k
  | Sum.inr idx => let (k, j) := finProdFinEquiv.symm idx; B k j

@[simp]
theorem mkMatMulInput_inputA {α : Type*} {m p q : ℕ}
    (A : Fin m → Fin p → α) (B : Fin p → Fin q → α) (i : Fin m) (k : Fin p) :
    mkMatMulInput A B (inputA m p q i k) = A i k := by
  simp [mkMatMulInput, inputA]

@[simp]
theorem mkMatMulInput_inputB {α : Type*} {m p q : ℕ}
    (A : Fin m → Fin p → α) (B : Fin p → Fin q → α) (k : Fin p) (j : Fin q) :
    mkMatMulInput A B (inputB m p q k j) = B k j := by
  simp [mkMatMulInput, inputB]

/-- The `m × p × q` tropical matrix product `(A ⊗ B)_{i, j} = min_k (A_{i, k} + B_{k, j})`
for `0 < p`, with output entry `(i, j)` at wire `finProdFinEquiv (i, j)`. -/
@[expose] noncomputable def minPlusMatMulFn (m p q : ℕ) (hp : 0 < p) :
    (Fin (m * p + p * q) → ℝ) → Fin (m * q) → ℝ := fun x out =>
  let (i, j) := finProdFinEquiv.symm out
  (Finset.univ : Finset (Fin p)).inf' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    fun k => x (inputA m p q i k) + x (inputB m p q k j)

@[simp]
theorem minPlusMatMulFn_apply {m p q : ℕ} (hp : 0 < p) (x : Fin (m * p + p * q) → ℝ)
    (i : Fin m) (j : Fin q) :
    minPlusMatMulFn m p q hp x (finProdFinEquiv (i, j)) =
      (Finset.univ : Finset (Fin p)).inf' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
        fun k => x (inputA m p q i k) + x (inputB m p q k j) := by
  simp [minPlusMatMulFn]

theorem minPlusMatMulFn_le {m p q : ℕ} (hp : 0 < p) (x : Fin (m * p + p * q) → ℝ)
    (i : Fin m) (k : Fin p) (j : Fin q) :
    minPlusMatMulFn m p q hp x (finProdFinEquiv (i, j)) ≤
      x (inputA m p q i k) + x (inputB m p q k j) := by
  rw [minPlusMatMulFn_apply]
  exact Finset.inf'_le (fun r => x (inputA m p q i r) + x (inputB m p q r j)) (Finset.mem_univ k)

theorem le_minPlusMatMulFn {m p q : ℕ} (hp : 0 < p) (x : Fin (m * p + p * q) → ℝ)
    (i : Fin m) (j : Fin q) {y : ℝ}
    (h : ∀ k : Fin p, y ≤ x (inputA m p q i k) + x (inputB m p q k j)) :
    y ≤ minPlusMatMulFn m p q hp x (finProdFinEquiv (i, j)) := by
  rw [minPlusMatMulFn_apply]
  exact Finset.le_inf' _ _ fun k _ => h k

/-! ### Exact matching naive upper bound -/

/-- Build a single-output tropical circuit computing `min_{k < r + 1} (x (a k) + x (b k))` with
exactly `2 * r + 1` gates (`r + 1` addition gates and `r` minimum gates). -/
@[expose] def minSumCircuit {N : ℕ} :
    (r : ℕ) → (Fin (r + 1) → Fin N) → (Fin (r + 1) → Fin N) → Circuit signature N 1
  | 0, a, b =>
      { size := 1
        program := Program.empty.gate ⟨.add, ![.input (a 0), .input (b 0)]⟩
        outputs := fun _ => .gate ⟨0, by omega⟩ }
  | r + 1, a, b =>
      let prev := minSumCircuit r (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
      let p1 := prev.program.gate ⟨.add, ![.input (a (Fin.last (r + 1))),
        .input (b (Fin.last (r + 1)))]⟩
      let p2 := p1.gate ⟨.min, ![(prev.outputs 0).castSucc,
        .gate (Fin.last prev.size)]⟩
      { size := prev.size + 2
        program := p2
        outputs := fun _ => .gate (Fin.last (prev.size + 1)) }

private theorem minSumCircuit_size {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N) :
    (minSumCircuit r a b).size = 2 * r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [minSumCircuit, ih]
    omega

private theorem minSumCircuit_addCost {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N) :
    (minSumCircuit r a b).program.cost addCost = r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [minSumCircuit, Program.cost_gate, ih]

private theorem minSumCircuit_minCost {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N) :
    (minSumCircuit r a b).program.cost minCost = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [minSumCircuit, Program.cost_gate, ih]

private theorem minSumCircuit_eval {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N)
    (x : Fin N → ℝ) :
    (minSumCircuit r a b).eval interpretation x 0 =
      (Finset.univ : Finset (Fin (r + 1))).inf' ⟨0, Finset.mem_univ _⟩
        fun k => x (a k) + x (b k) := by
  induction r with
  | zero =>
    change (Program.empty.gate _).eval interpretation x (Fin.last 0) = _
    rw [Program.eval_gate_last]
    simp [Line.eval]
  | succ r ih =>
    rw [show (minSumCircuit (r + 1) a b).eval interpretation x 0 =
        min ((minSumCircuit r (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).eval interpretation x 0)
          (x (a (Fin.last (r + 1))) + x (b (Fin.last (r + 1)))) from by
      dsimp only [minSumCircuit, Circuit.eval, Function.comp_apply]
      rw [Program.trace_gateWire, Program.gateFunction_gate_last]
      exact congrArg₂ min (Program.trace_gate_castSucc _ _ _ _ _) (by simp [Line.eval]), ih]
    exact le_antisymm
      (Finset.le_inf' _ _ fun k _ => Fin.lastCases (min_le_right _ _)
        (fun k₀ => (min_le_left _ _).trans (Finset.inf'_le (fun s : Fin (r + 1) =>
          x (a s.castSucc) + x (b s.castSucc)) (Finset.mem_univ k₀))) k)
      (le_min (Finset.le_inf' _ _ fun k₀ _ =>
          Finset.inf'_le (fun s : Fin (r + 2) => x (a s) + x (b s)) (Finset.mem_univ k₀.castSucc))
        (Finset.inf'_le (fun s : Fin (r + 2) => x (a s) + x (b s))
          (Finset.mem_univ (Fin.last (r + 1)))))

/-- Explicit naive `(min, +)` circuit computing `m × p × q` tropical matrix multiplication using
exactly `m * q * (2 * p - 1)` gates (`m * p * q` addition gates and `m * q * (p - 1)` minimum
gates). -/
@[expose] def minPlusMatMulCircuit (m p q : ℕ) (hp : 0 < p) :
    Circuit signature (m * p + p * q) (m * q) :=
  Circuit.pi fun out =>
    let (i, j) := finProdFinEquiv.symm out
    minSumCircuit (p - 1)
      (fun k => inputA m p q i ⟨k.val, by omega⟩)
      (fun k => inputB m p q ⟨k.val, by omega⟩ j)

theorem minPlusMatMulCircuit_size (m p q : ℕ) (hp : 0 < p) :
    (minPlusMatMulCircuit m p q hp).size = m * q * (2 * p - 1) := by
  rw [minPlusMatMulCircuit, Circuit.size_pi,
    Finset.sum_congr rfl (g := fun _ => 2 * p - 1) fun out _ => by
      rcases finProdFinEquiv.symm out with ⟨i, j⟩
      exact (minSumCircuit_size _ _ _).trans (by omega)]
  simp

/-- `minPlusMatMulCircuit m p q hp` uses exactly `m * p * q` addition gates. -/
theorem minPlusMatMulCircuit_addCost (m p q : ℕ) (hp : 0 < p) :
    (minPlusMatMulCircuit m p q hp).program.cost addCost = m * p * q := by
  rw [minPlusMatMulCircuit, Circuit.cost_program_pi,
    Finset.sum_congr rfl (g := fun _ => p) fun out _ => by
      rcases finProdFinEquiv.symm out with ⟨i, j⟩
      exact (minSumCircuit_addCost _ _ _).trans (by omega)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- `minPlusMatMulCircuit m p q hp` uses exactly `m * q * (p - 1)` minimum gates. -/
theorem minPlusMatMulCircuit_minCost (m p q : ℕ) (hp : 0 < p) :
    (minPlusMatMulCircuit m p q hp).program.cost minCost = m * q * (p - 1) := by
  rw [minPlusMatMulCircuit, Circuit.cost_program_pi, Finset.sum_congr rfl fun out _ => by
    rcases finProdFinEquiv.symm out with ⟨i, j⟩
    exact minSumCircuit_minCost _ _ _]
  simp

theorem minPlusMatMulCircuit_computes (m p q : ℕ) (hp : 0 < p) :
    (minPlusMatMulCircuit m p q hp).Computes interpretation (minPlusMatMulFn m p q hp) := by
  intro x
  funext out
  simp only [minPlusMatMulCircuit, minPlusMatMulFn, Circuit.eval_pi]
  rcases finProdFinEquiv.symm out with ⟨i, j⟩
  dsimp only
  rw [minSumCircuit_eval]
  exact le_antisymm
    (Finset.le_inf' _ _ fun k _ =>
      Finset.inf'_le _ (Finset.mem_univ (⟨k.val, by omega⟩ : Fin (p - 1 + 1))))
    (Finset.le_inf' _ _ fun r _ =>
      Finset.inf'_le _ (Finset.mem_univ (⟨r.val, by omega⟩ : Fin p)))

/-- Upper bound `ecomplexity interpretation (minPlusMatMulFn m p q hp) ≤ m * q * (2 * p - 1)`. -/
theorem ecomplexity_minPlusMatMulFn_le (m p q : ℕ) (hp : 0 < p) :
    ecomplexity interpretation (minPlusMatMulFn m p q hp) ≤ (m * q * (2 * p - 1) : ℕ) := by
  rw [ecomplexity]
  have hle := ecomplexityOn_le_of_computesOn (minPlusMatMulCircuit m p q hp)
    ((minPlusMatMulCircuit_computes m p q hp).computesOn Set.univ)
  rwa [minPlusMatMulCircuit_size] at hle

/-! ### Syntactic linear-form semantics via `Cslib.Circuits.Homomorphism` -/

/-- An affine linear form `∑ v, coeff v * x v + const` with natural-number variable coefficients
and an arbitrary real constant term. -/
structure LinearForm (N : ℕ) where
  /-- Nonnegative integer coefficient on each input variable. -/
  coeff : Fin N → ℕ
  /-- Additive real constant offset. -/
  const : ℝ

@[ext]
theorem LinearForm.ext {N : ℕ} {f g : LinearForm N}
    (hc : f.coeff = g.coeff) (hk : f.const = g.const) : f = g := by
  cases f; cases g; cases hc; cases hk; rfl

namespace LinearForm

variable {N : ℕ}

/-- Evaluate a linear form on an input vector `x : Fin N → ℝ`. -/
@[expose] def eval (f : LinearForm N) (x : Fin N → ℝ) : ℝ :=
  (∑ v : Fin N, (f.coeff v : ℝ) * x v) + f.const

/-- Constant linear form with zero variable coefficients and offset `c`. -/
@[expose] def constForm (c : ℝ) : LinearForm N :=
  ⟨fun _ => 0, c⟩

/-- Single-variable linear form `x v`. -/
@[expose] def single (v : Fin N) : LinearForm N :=
  ⟨Pi.single v (1 : ℕ), 0⟩

/-- Sum of two linear forms. -/
@[expose] def add (f g : LinearForm N) : LinearForm N :=
  ⟨fun v => f.coeff v + g.coeff v, f.const + g.const⟩

@[simp]
theorem eval_constForm (c : ℝ) (x : Fin N → ℝ) :
    (constForm (N := N) c).eval x = c := by
  simp [eval, constForm]

@[simp]
theorem eval_single (v : Fin N) (x : Fin N → ℝ) :
    (single v).eval x = x v := by
  simp [eval, single, Pi.single_apply]

@[simp]
theorem eval_add (f g : LinearForm N) (x : Fin N → ℝ) :
    (f.add g).eval x = f.eval x + g.eval x := by
  simp only [eval, add, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

@[simp]
theorem coeff_add (f g : LinearForm N) (v : Fin N) :
    (f.add g).coeff v = f.coeff v + g.coeff v :=
  rfl

@[simp]
theorem const_add (f g : LinearForm N) :
    (f.add g).const = f.const + g.const :=
  rfl

@[simp]
theorem add_constForm_zero (f : LinearForm N) :
    f.add (constForm 0) = f := by
  ext v <;> simp [add, constForm]

/-- Total variable-coefficient weight `∑ v, f.coeff v` of a linear form `f`. -/
@[expose] def weight (f : LinearForm N) : ℕ :=
  ∑ v : Fin N, f.coeff v

/-- Two-variable linear form `x v₁ + x v₂ + c`. -/
@[expose] def pairForm (v₁ v₂ : Fin N) (c : ℝ) : LinearForm N :=
  ⟨fun v => Pi.single (M := fun _ => ℕ) v₁ 1 v + Pi.single (M := fun _ => ℕ) v₂ 1 v, c⟩

@[simp]
theorem weight_constForm (c : ℝ) :
    (constForm (N := N) c).weight = 0 := by
  simp [weight, constForm]

@[simp]
theorem weight_single (v : Fin N) :
    (single v).weight = 1 := by
  simp [weight, single]

@[simp]
theorem weight_add (f g : LinearForm N) :
    (f.add g).weight = f.weight + g.weight := by
  simp [weight, add, Finset.sum_add_distrib]

@[simp]
theorem weight_pairForm (v₁ v₂ : Fin N) (c : ℝ) :
    (pairForm v₁ v₂ c).weight = 2 := by
  simp [weight, pairForm, Finset.sum_add_distrib]

/-- A linear form of weight `0` is a constant form `constForm f.const`. -/
theorem eq_constForm_of_weight_eq_zero {f : LinearForm N} (hw : f.weight = 0) :
    f = constForm f.const := by
  ext v
  · exact (Finset.sum_eq_zero_iff.mp hw) v (Finset.mem_univ v)
  · rfl

/-- A linear form of weight `1` has coefficient vector `Pi.single v 1` for some `v`. -/
theorem coeff_eq_single_of_weight_eq_one {f : LinearForm N} (hw : f.weight = 1) :
    ∃ v : Fin N, f.coeff = Pi.single v (1 : ℕ) := by
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.symm ▸ one_ne_zero)
  have hsum := (Finset.add_sum_erase Finset.univ f.coeff (Finset.mem_univ v₀)).trans hw
  have hrest : ∀ v ∈ Finset.univ.erase v₀, f.coeff v = 0 := Finset.sum_eq_zero_iff.mp (by omega)
  refine ⟨v₀, funext fun v => ?_⟩
  rcases eq_or_ne v v₀ with rfl | hne
  · simp [show f.coeff v = 1 by omega]
  · simp [hne, hrest v (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)]

private theorem eq_constForm_left_of_weight_zero {h f₀ f₁ : LinearForm N}
    (heq : h = f₀.add f₁) (hw0 : f₀.weight = 0) :
    f₀ = constForm f₀.const ∧ f₁ = ⟨h.coeff, h.const - f₀.const⟩ := by
  have hf0 := eq_constForm_of_weight_eq_zero hw0
  refine ⟨hf0, ?_⟩
  rw [hf0] at heq
  ext v
  · simpa [add, constForm] using (congrArg (fun u => u.coeff v) heq).symm
  · linarith [show h.const = f₀.const + f₁.const from congrArg const heq]

private theorem eq_constForm_right_of_weight_zero {h f₀ f₁ : LinearForm N}
    (heq : h = f₀.add f₁) (hw1 : f₁.weight = 0) :
    f₁ = constForm f₁.const ∧ f₀ = ⟨h.coeff, h.const - f₁.const⟩ :=
  eq_constForm_left_of_weight_zero
    (heq.trans (LinearForm.ext (funext fun _ => Nat.add_comm _ _) (add_comm _ _))) hw1

/-- Decomposition of a sum equal to `pairForm v₁ v₂ c`. -/
theorem pairForm_eq_add_cases {v₁ v₂ : Fin N} {c : ℝ}
    {f₀ f₁ : LinearForm N} (heq : pairForm v₁ v₂ c = f₀.add f₁) :
    (f₀ = constForm f₀.const ∧ f₁ = pairForm v₁ v₂ (c - f₀.const)) ∨
    (f₁ = constForm f₁.const ∧ f₀ = pairForm v₁ v₂ (c - f₁.const)) ∨
    (f₀.coeff = Pi.single v₁ (1 : ℕ) ∧ f₁.coeff = Pi.single v₂ (1 : ℕ)) ∨
    (f₀.coeff = Pi.single v₂ (1 : ℕ) ∧ f₁.coeff = Pi.single v₁ (1 : ℕ)) := by
  have hwt : f₀.weight + f₁.weight = 2 := by rw [← weight_add, ← heq, weight_pairForm]
  have hcoeff (v : Fin N) : f₀.coeff v + f₁.coeff v = (pairForm v₁ v₂ c).coeff v :=
    (congrArg (fun u => u.coeff v) heq).symm
  by_cases hw0 : f₀.weight = 0
  · exact Or.inl (eq_constForm_left_of_weight_zero heq hw0)
  · by_cases hw1 : f₁.weight = 0
    · exact Or.inr (Or.inl (eq_constForm_right_of_weight_zero heq hw1))
    · obtain ⟨u₀, hu₀⟩ := coeff_eq_single_of_weight_eq_one (by omega : f₀.weight = 1)
      have hu0_mem : u₀ = v₁ ∨ u₀ = v₂ := by
        by_contra! hnot
        have h := hcoeff u₀
        simp [hu₀, pairForm, hnot.1, hnot.2] at h
      rcases hu0_mem with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨hu₀, funext fun v => Nat.add_left_cancel (hu₀ ▸ hcoeff v)⟩))
      · exact Or.inr (Or.inr (Or.inr
          ⟨hu₀, funext fun v => Nat.add_left_cancel ((hu₀ ▸ hcoeff v).trans (Nat.add_comm _ _))⟩))

end LinearForm

/-- Nonempty finite sets of linear forms, serving as the semantic carrier for syntactic `(min, +)`
evaluation. -/
abbrev NonemptyForms (N : ℕ) :=
  { S : Finset (LinearForm N) // S.Nonempty }

/-- Syntactic linear-form interpretation of the tropical `(min, +)` signature. -/
@[expose] noncomputable def formsInterpretation (N : ℕ) :
    Interpretation signature (NonemptyForms N)
  | .const c, _ => ⟨{LinearForm.constForm c}, Finset.singleton_nonempty _⟩
  | .min, args =>
      letI := Classical.decEq (LinearForm N)
      ⟨(args 0).val ∪ (args 1).val, (args 0).property.mono Finset.subset_union_left⟩
  | .add, args =>
      letI := Classical.decEq (LinearForm N)
      ⟨(args 0).val.biUnion fun f => (args 1).val.image (f.add ·), by
        obtain ⟨f, hf⟩ := (args 0).property
        obtain ⟨g, hg⟩ := (args 1).property
        exact ⟨f.add g, Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image_of_mem _ hg⟩⟩⟩

private theorem evalFormsHom_homomorphic (N : ℕ) (x : Fin N → ℝ)
    (op : signature.Op) (args : Fin (signature.Arity op) → NonemptyForms N) :
    (formsInterpretation N op args).val.inf' (formsInterpretation N op args).property
        (fun f => f.eval x) =
      interpretation op
        ((fun S : NonemptyForms N => S.val.inf' S.property (fun f => f.eval x)) ∘ args) := by
  cases op with
  | const c => simp [formsInterpretation, interpretation]
  | min =>
    classical
    simpa only [formsInterpretation, interpretation, Function.comp_apply] using
      Finset.inf'_union (args 0).property (args 1).property (fun f => f.eval x)
  | add =>
    classical
    simp only [formsInterpretation, interpretation, Function.comp_apply]
    obtain ⟨f₀, hf₀, hf₀eq⟩ := Finset.exists_mem_eq_inf' (args 0).property (LinearForm.eval · x)
    obtain ⟨g₀, hg₀, hg₀eq⟩ := Finset.exists_mem_eq_inf' (args 1).property (LinearForm.eval · x)
    exact le_antisymm
      (hf₀eq ▸ hg₀eq ▸ (LinearForm.eval_add f₀ g₀ x).symm ▸ Finset.inf'_le (LinearForm.eval · x)
        (Finset.mem_biUnion.mpr ⟨f₀, hf₀, Finset.mem_image_of_mem _ hg₀⟩))
      (Finset.le_inf' _ _ fun _ hh =>
        let ⟨f, hf, hmem⟩ := Finset.mem_biUnion.mp hh
        let ⟨g, hg, hfg⟩ := Finset.mem_image.mp hmem
        hfg ▸ (LinearForm.eval_add f g x).symm ▸
          add_le_add (Finset.inf'_le (LinearForm.eval · x) hf)
            (Finset.inf'_le (LinearForm.eval · x) hg))

/-- Pointwise minimum evaluation is a `Cslib.Circuits.Homomorphism` from `formsInterpretation N` to
`interpretation`. -/
private noncomputable def evalFormsHom (N : ℕ) (x : Fin N → ℝ) :
    Homomorphism (formsInterpretation N) interpretation where
  map S := S.val.inf' S.property (fun f => f.eval x)
  homomorphic := evalFormsHom_homomorphic N x

/-- The finite set of syntactic linear forms associated with wire `w` in program `P`. -/
@[expose] noncomputable def wireForms {N g : ℕ} (P : Program signature N g)
    (w : Wire N g) : Finset (LinearForm N) :=
  (P.trace (formsInterpretation N)
    (fun v => ⟨{LinearForm.single v}, Finset.singleton_nonempty _⟩) w).val

theorem wireForms_nonempty {N g : ℕ} (P : Program signature N g) (w : Wire N g) :
    (wireForms P w).Nonempty :=
  (P.trace (formsInterpretation N)
    (fun v => ⟨{LinearForm.single v}, Finset.singleton_nonempty _⟩) w).property

/-- **Fundamental linear-form evaluation identity:** every wire of a `(min, +)` program evaluates
to the exact minimum of its syntactic linear forms `wireForms P w`. -/
theorem trace_eq_inf'_wireForms {N g : ℕ} (P : Program signature N g) (x : Fin N → ℝ)
    (w : Wire N g) :
    P.trace interpretation x w =
      (wireForms P w).inf' (wireForms_nonempty P w) (fun f => f.eval x) := by
  have h := congrFun (P.map_trace (evalFormsHom N x)
    (fun v => ⟨{LinearForm.single v}, Finset.singleton_nonempty _⟩)) w
  simpa [evalFormsHom, Function.comp_def, wireForms] using h.symm

/-- Every linear form in `wireForms P w` upper-bounds `P.trace interpretation x w`. -/
theorem trace_le_eval_of_mem_wireForms {N g : ℕ} (P : Program signature N g)
    (x : Fin N → ℝ) {w : Wire N g} {f : LinearForm N} (hf : f ∈ wireForms P w) :
    P.trace interpretation x w ≤ f.eval x := by
  rw [trace_eq_inf'_wireForms]
  exact Finset.inf'_le (fun u => u.eval x) hf

@[simp]
theorem wireForms_input {N g : ℕ} (P : Program signature N g) (v : Fin N) :
    wireForms P (.input v) = {LinearForm.single v} :=
  rfl

private theorem wireForms_gate_eq {N g : ℕ} (P : Program signature N g) (j : Fin g)
    {op : signature.Op} (hop : (P.lines j).op = op) :
    wireForms P (.gate j) =
      (formsInterpretation N op fun a =>
        ⟨wireForms P ((P.lines j).wires (hop ▸ a)), wireForms_nonempty P _⟩).val := by
  have hev := P.lines_eval (formsInterpretation N)
    (fun v => ⟨{LinearForm.single v}, Finset.singleton_nonempty _⟩) j
  change (P.eval (formsInterpretation N) _ j).val = _
  rw [← hev, Line.eval]
  generalize P.lines j = l at hop ⊢
  rcases l with ⟨op', wires⟩
  subst hop
  rfl

theorem mem_wireForms_gate_const {N g : ℕ} (P : Program signature N g) (j : Fin g)
    (c : ℝ) (hop : (P.lines j).op = .const c) (f : LinearForm N) :
    f ∈ wireForms P (.gate j) ↔ f = LinearForm.constForm c := by
  simp [wireForms_gate_eq P j hop, formsInterpretation]

theorem mem_wireForms_gate_min {N g : ℕ} (P : Program signature N g) (j : Fin g)
    (hop : (P.lines j).op = .min) (f : LinearForm N) :
    f ∈ wireForms P (.gate j) ↔
      f ∈ wireForms P ((P.lines j).wires (hop ▸ (0 : Fin 2))) ∨
        f ∈ wireForms P ((P.lines j).wires (hop ▸ (1 : Fin 2))) := by
  classical
  simp [wireForms_gate_eq P j hop, formsInterpretation]

theorem mem_wireForms_gate_add {N g : ℕ} (P : Program signature N g) (j : Fin g)
    (hop : (P.lines j).op = .add) (f : LinearForm N) :
    f ∈ wireForms P (.gate j) ↔
      ∃ f₀ ∈ wireForms P ((P.lines j).wires (hop ▸ (0 : Fin 2))),
        ∃ f₁ ∈ wireForms P ((P.lines j).wires (hop ▸ (1 : Fin 2))),
          f = f₀.add f₁ := by
  classical
  simp [wireForms_gate_eq P j hop, formsInterpretation, eq_comm]

/-! ### Additive-constant reachability -/

/-- `ConstReaches P src dst` holds when `src` reaches `dst` along a chain of `min` gates and `add`
gates whose other argument contains a constant form `(0, c)`. -/
inductive ConstReaches {N g : ℕ} (P : Program signature N g) :
    Wire N g → Wire N g → Prop where
  | refl (w : Wire N g) : ConstReaches P w w
  | min_left (j : Fin g) (hop : (P.lines j).op = .min) {dst : Wire N g}
      (hr : ConstReaches P (.gate j) dst) :
      ConstReaches P ((P.lines j).wires (hop ▸ (0 : Fin 2))) dst
  | min_right (j : Fin g) (hop : (P.lines j).op = .min) {dst : Wire N g}
      (hr : ConstReaches P (.gate j) dst) :
      ConstReaches P ((P.lines j).wires (hop ▸ (1 : Fin 2))) dst
  | add_left (j : Fin g) (hop : (P.lines j).op = .add) (c : ℝ)
      (hc : LinearForm.constForm c ∈ wireForms P ((P.lines j).wires (hop ▸ (1 : Fin 2))))
      {dst : Wire N g} (hr : ConstReaches P (.gate j) dst) :
      ConstReaches P ((P.lines j).wires (hop ▸ (0 : Fin 2))) dst
  | add_right (j : Fin g) (hop : (P.lines j).op = .add) (c : ℝ)
      (hc : LinearForm.constForm c ∈ wireForms P ((P.lines j).wires (hop ▸ (0 : Fin 2))))
      {dst : Wire N g} (hr : ConstReaches P (.gate j) dst) :
      ConstReaches P ((P.lines j).wires (hop ▸ (1 : Fin 2))) dst

/-- If `ConstReaches P src dst`, then every linear form in `wireForms P src` appears in
`wireForms P dst` shifted by a single real constant `c₀`. -/
theorem ConstReaches.exists_shift {N g : ℕ} {P : Program signature N g}
    {src dst : Wire N g} (h : ConstReaches P src dst) :
    ∃ c₀ : ℝ, ∀ f ∈ wireForms P src, f.add (LinearForm.constForm c₀) ∈ wireForms P dst := by
  induction h with
  | refl _ => exact ⟨0, fun f hf => by simpa only [LinearForm.add_constForm_zero] using hf⟩
  | min_left j hop _ ih =>
    exact ih.imp fun _ hc₀ f hf => hc₀ f ((mem_wireForms_gate_min P j hop f).mpr (Or.inl hf))
  | min_right j hop _ ih =>
    exact ih.imp fun _ hc₀ f hf => hc₀ f ((mem_wireForms_gate_min P j hop f).mpr (Or.inr hf))
  | add_left j hop c hc _ ih =>
    obtain ⟨c₀, hc₀⟩ := ih
    refine ⟨c + c₀, fun f hf => ?_⟩
    convert hc₀ _ ((mem_wireForms_gate_add P j hop _).mpr ⟨f, hf, LinearForm.constForm c, hc, rfl⟩)
      using 1
    ext v <;> simp [LinearForm.add, LinearForm.constForm, add_assoc]
  | add_right j hop c hc _ ih =>
    obtain ⟨c₀, hc₀⟩ := ih
    refine ⟨c + c₀, fun f hf => ?_⟩
    convert hc₀ _ ((mem_wireForms_gate_add P j hop _).mpr ⟨LinearForm.constForm c, hc, f, hf, rfl⟩)
      using 1
    ext v <;> simp [LinearForm.add, LinearForm.constForm, add_left_comm, add_comm]

/-- Transitivity of additive-constant reachability. -/
theorem ConstReaches.trans {N g : ℕ} {P : Program signature N g}
    {a b c : Wire N g} (h₁ : ConstReaches P a b) (h₂ : ConstReaches P b c) :
    ConstReaches P a c := by
  induction h₁ with
  | refl _ => exact h₂
  | min_left j hop _ ih => exact ConstReaches.min_left j hop (ih h₂)
  | min_right j hop _ ih => exact ConstReaches.min_right j hop (ih h₂)
  | add_left j hop c₀ hc _ ih => exact ConstReaches.add_left j hop c₀ hc (ih h₂)
  | add_right j hop c₀ hc _ ih => exact ConstReaches.add_right j hop c₀ hc (ih h₂)

/-! ### Generic birth-gate localization and positive multi-scale linear-form extraction -/

private theorem exists_birthAddGate_aux {N g : ℕ} (P : Program signature N g)
    (F : ℝ → LinearForm N) (hw : ∀ c, 2 ≤ (F c).weight)
    (hshift : ∀ c d, (⟨(F c).coeff, (F c).const - d⟩ : LinearForm N) = F (c - d))
    (dst : Wire N g) :
    ∀ (r : ℕ) (w : Wire N g) (c : ℝ),
      w.rank ≤ r →
      ConstReaches P w dst →
      F c ∈ wireForms P w →
      ∃ (j : Fin g) (hop : (P.lines j).op = .add),
        ConstReaches P (.gate j) dst ∧
        ∃ c' f₀ f₁,
          f₀ ∈ wireForms P ((P.lines j).wires (hop ▸ (0 : Fin 2))) ∧
          f₁ ∈ wireForms P ((P.lines j).wires (hop ▸ (1 : Fin 2))) ∧
          F c' = f₀.add f₁ ∧ f₀.weight ≠ 0 ∧ f₁.weight ≠ 0
  | _, .input v, c, _, _, hmem =>
    absurd ((hw c).trans_eq <| (congrArg LinearForm.weight (Finset.mem_singleton.mp hmem)).trans
      (LinearForm.weight_single v)) (by decide)
  | 0, .gate j, _, hle, _, _ => by simp [Wire.rank_gate] at hle
  | r + 1, .gate j, c, hle, hreach, hmem => by
    have hlt (a) : ((P.lines j).wires a).rank ≤ r :=
      Nat.le_of_lt_succ ((P.rank_lt_of_lines_eq j rfl a).trans_le hle)
    cases hop : (P.lines j).op with
    | const c₀ =>
      exact absurd ((hw c).trans_eq <| (congrArg LinearForm.weight
        ((mem_wireForms_gate_const P j c₀ hop _).mp hmem)).trans (LinearForm.weight_constForm c₀))
        (by decide)
    | min =>
      rcases (mem_wireForms_gate_min P j hop _).mp hmem with h0 | h1
      · exact exists_birthAddGate_aux P F hw hshift dst r _ c (hlt _)
          (ConstReaches.min_left j hop hreach) h0
      · exact exists_birthAddGate_aux P F hw hshift dst r _ c (hlt _)
          (ConstReaches.min_right j hop hreach) h1
    | add =>
      obtain ⟨f₀, hf₀, f₁, hf₁, heq⟩ := (mem_wireForms_gate_add P j hop _).mp hmem
      by_cases hw0 : f₀.weight = 0
      · obtain ⟨hc₀, hf₁'⟩ := LinearForm.eq_constForm_left_of_weight_zero heq hw0
        exact exists_birthAddGate_aux P F hw hshift dst r _ (c - f₀.const) (hlt _)
          (ConstReaches.add_right j hop f₀.const (hc₀ ▸ hf₀) hreach)
          ((hshift c f₀.const ▸ hf₁') ▸ hf₁)
      · by_cases hw1 : f₁.weight = 0
        · obtain ⟨hc₁, hf₀'⟩ := LinearForm.eq_constForm_right_of_weight_zero heq hw1
          exact exists_birthAddGate_aux P F hw hshift dst r _ (c - f₁.const) (hlt _)
            (ConstReaches.add_left j hop f₁.const (hc₁ ▸ hf₁) hreach)
            ((hshift c f₁.const ▸ hf₀') ▸ hf₀)
        · exact ⟨j, hop, hreach, c, f₀, f₁, hf₀, hf₁, heq, hw0, hw1⟩

/-- Tracing a pair linear form `x v₁ + x v₂ + c` backwards from wire `w` locates an addition gate
`j` reaching `w` via `ConstReaches` whose two children supply single-variable forms for `v₁` and
`v₂` (in either order). -/
theorem exists_pairBirthAddGate {N g : ℕ} {P : Program signature N g}
    {w : Wire N g} {v₁ v₂ : Fin N} {c : ℝ}
    (hmem : LinearForm.pairForm v₁ v₂ c ∈ wireForms P w) :
    ∃ (j : Fin g) (hop : (P.lines j).op = .add),
      ConstReaches P (.gate j) w ∧
      ((∃ f₀ ∈ wireForms P ((P.lines j).wires (hop ▸ (0 : Fin 2))),
          f₀.coeff = Pi.single v₁ (1 : ℕ)) ∧
        (∃ f₁ ∈ wireForms P ((P.lines j).wires (hop ▸ (1 : Fin 2))),
          f₁.coeff = Pi.single v₂ (1 : ℕ)) ∨
      (∃ f₀ ∈ wireForms P ((P.lines j).wires (hop ▸ (0 : Fin 2))),
          f₀.coeff = Pi.single v₂ (1 : ℕ)) ∧
        (∃ f₁ ∈ wireForms P ((P.lines j).wires (hop ▸ (1 : Fin 2))),
          f₁.coeff = Pi.single v₁ (1 : ℕ))) := by
  obtain ⟨j, hop, hreach, c', f₀, f₁, hf₀, hf₁, heq, hw0, hw1⟩ :=
    exists_birthAddGate_aux P (LinearForm.pairForm v₁ v₂)
      (fun _ => by rw [LinearForm.weight_pairForm]) (fun _ _ => rfl)
      w w.rank w c le_rfl (ConstReaches.refl w) hmem
  rcases LinearForm.pairForm_eq_add_cases heq with
    ⟨hc₀, _⟩ | ⟨hc₁, _⟩ | ⟨hA, hB⟩ | ⟨hB, hA⟩
  · exact absurd (hc₀ ▸ LinearForm.weight_constForm _) hw0
  · exact absurd (hc₁ ▸ LinearForm.weight_constForm _) hw1
  · exact ⟨j, hop, hreach, Or.inl ⟨⟨f₀, hf₀, hA⟩, ⟨f₁, hf₁, hB⟩⟩⟩
  · exact ⟨j, hop, hreach, Or.inr ⟨⟨f₀, hf₀, hB⟩, ⟨f₁, hf₁, hA⟩⟩⟩

private noncomputable def scaleSeq (K : ℝ) (i : ℕ) : ℝ :=
  (2 * K + 1) * (K + 2) ^ i

private theorem scaleSeq_pos {K : ℝ} (hK : 1 ≤ K) (i : ℕ) : 0 < scaleSeq K i :=
  mul_pos (by linarith) (pow_pos (by linarith) i)

private theorem scaleSeq_eq (K : ℝ) :
    ∀ i, scaleSeq K i = (K + 1) * (∑ j ∈ Finset.range i, scaleSeq K j) + 2 * K + 1
  | 0 => by simp [scaleSeq]
  | i + 1 => by
    rw [Finset.sum_range_succ, mul_add]
    have hpow : scaleSeq K (i + 1) = (K + 2) * scaleSeq K i := by
      simp only [scaleSeq, pow_succ]
      ring
    linarith [scaleSeq_eq K i]

/-- Unique natural-coefficient representation in the super-increasing base `scaleSeq K`: if
`∑ i, (c i - 1) * scaleSeq K i + c₀ = 0` with `c i ≤ K` and `|c₀| ≤ K - 1`, then `∀ i, c i = 1`. -/
private theorem scaleSeq_coeff_eq_one_of_sum_eq_zero {k K : ℕ} (hK : 1 ≤ K)
    {c : Fin k → ℕ} (hc : ∀ i, (c i : ℝ) ≤ K) {c₀ : ℝ} (hc₀ : |c₀| ≤ (K : ℝ) - 1)
    (hsum : (∑ i : Fin k, ((c i : ℝ) - 1) * scaleSeq (K : ℝ) i.val) + c₀ = 0) :
    ∀ i : Fin k, c i = 1 := by
  by_contra! hne
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  let bad := Finset.univ.filter fun i : Fin k => c i ≠ 1
  obtain ⟨i₀, hi₀⟩ := hne
  let i := bad.max' ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hi_ne : c i ≠ 1 := (Finset.mem_filter.mp (bad.max'_mem _)).2
  have hsum_cut : ∑ j : Fin k, ((c j : ℝ) - 1) * scaleSeq (K : ℝ) j.val =
      ((c i : ℝ) - 1) * scaleSeq (K : ℝ) i.val +
        ∑ j ∈ Finset.Iio i, ((c j : ℝ) - 1) * scaleSeq (K : ℝ) j.val := by
    rw [← Finset.sum_insert (f := fun j : Fin k => ((c j : ℝ) - 1) * scaleSeq (K : ℝ) j.val)
      Finset.notMem_Iio_self]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    have hj1 : c j = 1 := by_contra fun hne =>
      hj (Finset.mem_insert.mpr <|
        (bad.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)).eq_or_lt.imp
          id Finset.mem_Iio.mpr)
    simp [hj1]
  have hLT_abs : |∑ j ∈ Finset.Iio i, ((c j : ℝ) - 1) * scaleSeq (K : ℝ) j.val| ≤
      (K : ℝ) * ∑ r ∈ Finset.range i.val, scaleSeq (K : ℝ) r := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun j => (K : ℝ) * scaleSeq (K : ℝ) j.val) fun j _ => ?_).trans ?_
    · rw [abs_mul, abs_of_pos (scaleSeq_pos hK1 j.val)]
      have : |(c j : ℝ) - 1| ≤ K :=
        abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (c j)], by linarith [hc j]⟩
      nlinarith [scaleSeq_pos hK1 j.val]
    · rw [← Finset.mul_sum,
        ← Finset.sum_image (f := scaleSeq (K : ℝ)) (g := Fin.val) fun _ _ _ _ h => Fin.ext h]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr fun _ hj =>
          Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hj)))
        fun r _ _ => (scaleSeq_pos hK1 r).le) (by linarith)
  have hge : (1 : ℝ) ≤ |(c i : ℝ) - 1| := by
    exact_mod_cast (le_abs.mpr (by omega) : (1 : ℤ) ≤ |(c i : ℤ) - 1|)
  have hti : scaleSeq (K : ℝ) i.val ≤
      |∑ j ∈ Finset.Iio i, ((c j : ℝ) - 1) * scaleSeq (K : ℝ) j.val| + |c₀| :=
    (le_mul_of_one_le_left (scaleSeq_pos hK1 i.val).le hge).trans <|
      (by rw [abs_mul, abs_of_pos (scaleSeq_pos hK1 i.val)] :
        |(c i : ℝ) - 1| * scaleSeq (K : ℝ) i.val =
          |((c i : ℝ) - 1) * scaleSeq (K : ℝ) i.val|).trans_le <|
      (show ((c i : ℝ) - 1) * scaleSeq (K : ℝ) i.val =
        -(∑ j ∈ Finset.Iio i, ((c j : ℝ) - 1) * scaleSeq (K : ℝ) j.val + c₀) by linarith) ▸
      (abs_neg _).trans_le (abs_add_le _ c₀)
  linarith [scaleSeq_eq (K : ℝ) i.val,
    Finset.sum_nonneg fun r (_ : r ∈ Finset.range i.val) => (scaleSeq_pos hK1 r).le]

private theorem fin_injective_of_extend_trace_eq {N g k : ℕ} {P : Program signature N g}
    {w : Wire N g} {vs : Fin k → Fin N}
    (heq : ∀ (ws : Fin k → ℝ) (M : ℝ),
      (∀ i, 0 < ws i) → StrictMono ws → (∑ i, ws i) < M →
      P.trace interpretation (Function.extend vs ws (fun _ => M)) w = ∑ i, ws i) :
    Function.Injective vs := by
  classical
  intro i j hij
  by_contra hne
  obtain ⟨r, hr_ne, hr_eq⟩ :
      ∃ r : Fin k, r ≠ Classical.choose (⟨i, rfl⟩ : ∃ a, vs a = vs i) ∧ vs r = vs i :=
    if h : i = Classical.choose (⟨i, rfl⟩ : ∃ a, vs a = vs i) then
      ⟨j, fun h' => hne (h.trans h'.symm), hij.symm⟩
    else ⟨i, h, rfl⟩
  let ws (c : ℝ) : Fin k → ℝ := fun t => (t.val : ℝ) + 1 + if t = r then c else 0
  have hpos (c : ℝ) (hc : 0 ≤ c) (t : Fin k) : 0 < ws c t :=
    add_pos_of_pos_of_nonneg (by positivity) (by split_ifs <;> linarith)
  have hmono (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) : StrictMono (ws c) := fun a b hab => by
    have : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast Nat.succ_le_of_lt hab
    dsimp only [ws]
    split_ifs <;> linarith
  have hsum₁ : ∑ t : Fin k, ws (1 / 2) t = (∑ t : Fin k, ws 0 t) + 1 / 2 := by
    simp [ws, Finset.sum_add_distrib]
  let M : ℝ := (∑ t : Fin k, ws (1 / 2) t) + 1
  have hext : Function.extend vs (ws 0) (fun _ => M) =
      Function.extend vs (ws (1 / 2)) (fun _ => M) := funext fun v => by
    by_cases hv : ∃ a : Fin k, vs a = v
    · have hch : Classical.choose hv ≠ r := fun heqr => by
        have hv0 : v = vs i := (Classical.choose_spec hv).symm.trans (heqr ▸ hr_eq)
        subst hv0
        exact hr_ne heqr.symm
      simp [Function.extend, hv, ws, hch]
    · simp [Function.extend, hv]
  have h0 := heq (ws 0) M (hpos 0 le_rfl) (hmono 0 le_rfl zero_lt_one) (by linarith)
  rw [hext, heq (ws (1 / 2)) M (hpos _ (by norm_num)) (hmono _ (by norm_num) (by norm_num))
    (lt_add_one _)] at h0
  linarith

/-- Generic positive multi-scale linear-form extraction for any `k` variables `vs`: if wire
`w` evaluates to `∑ i, ws i` on every strictly increasing positive weight vector `ws` extended with
background `M > ∑ i, ws i`, then the exact zero-offset sum form belongs to `wireForms P w` (and
`vs` is forced to be injective). -/
theorem mem_wireForms_finSum_of_eval_eq {N g k : ℕ} {P : Program signature N g}
    {w : Wire N g} {vs : Fin k → Fin N}
    (heq : ∀ (ws : Fin k → ℝ) (M : ℝ),
      (∀ i, 0 < ws i) → StrictMono ws → (∑ i, ws i) < M →
      P.trace interpretation (Function.extend vs ws (fun _ => M)) w = ∑ i, ws i) :
    ⟨fun v => ∑ i : Fin k, Pi.single (M := fun _ => ℕ) (vs i) 1 v, 0⟩ ∈ wireForms P w := by
  classical
  have hvs := fin_injective_of_extend_trace_eq heq
  let K : ℕ := max ((wireForms P w).sup LinearForm.weight)
    ((wireForms P w).sup fun f => Nat.ceil |f.const|) + 1
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  let ws : Fin k → ℝ := fun i => scaleSeq (K : ℝ) i.val
  have hws_pos (i : Fin k) : 0 < ws i := scaleSeq_pos hK1 i.val
  have hsum_nn : 0 ≤ ∑ i : Fin k, ws i := Finset.sum_nonneg fun i _ => (hws_pos i).le
  let M : ℝ := ((K : ℝ) + 1) * ((∑ i : Fin k, ws i) + 1)
  have hM : (∑ i : Fin k, ws i) < M := by nlinarith
  let x : Fin N → ℝ := Function.extend vs ws (fun _ => M)
  have hx_nn (v : Fin N) : 0 ≤ x v := by
    by_cases hv : ∃ i, vs i = v
    · rcases hv with ⟨i, rfl⟩
      exact (hws_pos i).le.trans_eq (hvs.extend_apply ws (fun _ => M) i).symm
    · linarith [Function.extend_apply' ws (fun _ => M) v hv]
  obtain ⟨f, hfS, hfeq⟩ := Finset.exists_mem_eq_inf' (wireForms_nonempty P w) (LinearForm.eval · x)
  have hf_val : f.eval x = ∑ i : Fin k, ws i :=
    hfeq.symm.trans ((trace_eq_inf'_wireForms P x w).symm.trans
      (heq ws M hws_pos (fun _ _ hab =>
        ((pow_right_strictMono₀ (by linarith : (1 : ℝ) < K + 2)).const_mul
          (by linarith : (0 : ℝ) < 2 * K + 1)) hab) hM))
  have hf_coeff_le (v : Fin N) : (f.coeff v : ℝ) ≤ K := Nat.cast_le.mpr <|
    ((Finset.single_le_sum (f := f.coeff) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans
      (Finset.le_sup (f := LinearForm.weight) hfS)).trans ((le_max_left _ _).trans (Nat.le_succ _))
  have hf_const : |f.const| ≤ (K : ℝ) - 1 := by
    have : Nat.ceil |f.const| + 1 ≤ K :=
      Nat.add_le_add_right ((le_sup (f := fun u : LinearForm N => Nat.ceil |u.const|) hfS).trans
        (le_max_right _ _)) 1
    have := Nat.le_ceil |f.const|
    cast_linarith
  have hzero_other (v : Fin N) (hv : ∀ i, vs i ≠ v) : f.coeff v = 0 := by
    by_contra hnz
    have : x v = M := Function.extend_apply' ws _ v fun ⟨i, hi⟩ => hv i hi
    have : (1 : ℝ) ≤ f.coeff v := by exact_mod_cast Nat.pos_of_ne_zero hnz
    have := Finset.single_le_sum (fun u _ => mul_nonneg (Nat.cast_nonneg (f.coeff u)) (hx_nn u))
      (Finset.mem_univ v)
    nlinarith [abs_le.mp hf_const,
      show f.eval x = (∑ u : Fin N, (f.coeff u : ℝ) * x u) + f.const from rfl]
  have hdiff_zero : (∑ i : Fin k, ((f.coeff (vs i) : ℝ) - 1) * ws i) + f.const = 0 := by
    rw [← sub_eq_zero.mpr hf_val, LinearForm.eval,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image vs)) fun u _ hu => by
        simp [hzero_other u fun i hi => hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)],
      Finset.sum_image fun _ _ _ _ h => hvs h]
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, x, hvs.extend_apply]
    ring
  have hc1 : ∀ i : Fin k, f.coeff (vs i) = 1 :=
    scaleSeq_coeff_eq_one_of_sum_eq_zero (by omega) (fun i => hf_coeff_le (vs i)) hf_const
      hdiff_zero
  convert hfS using 1
  ext v
  · by_cases hv : ∃ i : Fin k, vs i = v
    · rcases hv with ⟨i, rfl⟩
      simp [hc1 i, Pi.single_apply, hvs.eq_iff]
    · simp [hzero_other v (not_exists.mp hv), fun i => Ne.symm (not_exists.mp hv i)]
  · simpa [hc1] using hdiff_zero.symm

/-- Positive multi-scale `k = 2` linear-form extraction (distinctness `v₁ ≠ v₂` follows from
`heq`). -/
theorem mem_wireForms_pairForm_of_eval_eq {N g : ℕ} {P : Program signature N g}
    {w : Wire N g} {v₁ v₂ : Fin N}
    (heq : ∀ (w₁ w₂ M : ℝ), 0 < w₁ → w₁ < w₂ → w₁ + w₂ < M →
      P.trace interpretation (fun v => if v = v₁ then w₁ else if v = v₂ then w₂ else M) w =
        w₁ + w₂) :
    LinearForm.pairForm v₁ v₂ 0 ∈ wireForms P w := by
  have h12 : v₁ ≠ v₂ := by
    rintro rfl
    have hfun : (fun v => if v = v₁ then (1 : ℝ) else if v = v₁ then 2 else 10) =
        (fun v => if v = v₁ then (1 : ℝ) else if v = v₁ then 3 else 10) :=
      funext fun v => by split_ifs <;> rfl
    linarith [hfun ▸ heq 1 2 10 zero_lt_one (by norm_num) (by norm_num),
      heq 1 3 10 zero_lt_one (by norm_num) (by norm_num)]
  have hvs : Function.Injective ![v₁, v₂] := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all [h12.symm]
  convert mem_wireForms_finSum_of_eval_eq (P := P) (w := w) (vs := ![v₁, v₂])
    fun ws M hpos hmono hM => ?_ using 1
  · ext v <;> simp [LinearForm.pairForm, Fin.sum_univ_two]
  · rw [show Function.extend ![v₁, v₂] ws (fun _ => M) =
        fun v => if v = v₁ then ws 0 else if v = v₂ then ws 1 else M from funext fun v => by
      split_ifs with hv1 hv2
      · simpa [hv1] using hvs.extend_apply ws (fun _ => M) 0
      · simpa [hv2] using hvs.extend_apply ws (fun _ => M) 1
      · exact Function.extend_apply' ws _ v fun ⟨i, hi⟩ => by fin_cases i <;> simp_all]
    simpa [Fin.sum_univ_two] using heq (ws 0) (ws 1) M (hpos 0)
      (hmono (by decide : (0 : Fin 2) < 1)) (by simpa [Fin.sum_univ_two] using hM)

/-! ### Single-point triple extraction and master support criterion -/

/-- **Single-point triple extraction:** if a `(min, +)` circuit `C` computes `minPlusMatMulFn`,
then for every triple `(i, k, j)` the exact linear form `A_{i, k} + B_{k, j}` (with constant `0`)
belongs to `wireForms C.program (C.outputs (finProdFinEquiv (i, j)))`. -/
theorem mem_wireForms_triple_of_computes {m p q : ℕ} (hp : 0 < p)
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (minPlusMatMulFn m p q hp))
    (i : Fin m) (k : Fin p) (j : Fin q) :
    LinearForm.pairForm (inputA m p q i k) (inputB m p q k j) 0 ∈
      wireForms C.program (C.outputs (finProdFinEquiv (i, j))) := by
  refine mem_wireForms_pairForm_of_eval_eq fun w₁ w₂ M hw1 _ hwM => ?_
  let x : Fin (m * p + p * q) → ℝ :=
    fun v => if v = inputA m p q i k then w₁ else if v = inputB m p q k j then w₂ else M
  rw [show C.program.trace interpretation x (C.outputs (finProdFinEquiv (i, j))) =
    minPlusMatMulFn m p q hp x (finProdFinEquiv (i, j)) from congrFun (hC x) _]
  refine le_antisymm
    ((minPlusMatMulFn_le hp x i k j).trans_eq (by simp [x, (inputA_ne_inputB i k k j).symm]))
    (le_minPlusMatMulFn hp x i j fun r => ?_)
  rcases eq_or_ne r k with rfl | hrk
  · simp [x, (inputA_ne_inputB i r r j).symm]
  · simp only [x,
      show inputA m p q i r ≠ inputA m p q i k from fun h => hrk (inputA_injective h).2,
      show inputB m p q r j ≠ inputB m p q k j from fun h => hrk (inputB_injective h).1,
      inputA_ne_inputB, (inputA_ne_inputB i k r j).symm, ↓reduceIte]
    linarith

/-- **Master support criterion:** every linear form `f` in the syntactic set of output `(i, j)` of
a `(min, +)` circuit computing `minPlusMatMulFn` must have positive coefficient on BOTH `A_{i, k}`
and `B_{k, j}` for some `k : Fin p`. -/
theorem exists_pair_mem_support_of_mem_output_wireForms {m p q : ℕ} (hp : 0 < p)
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (minPlusMatMulFn m p q hp))
    {i : Fin m} {j : Fin q} {f : LinearForm (m * p + p * q)}
    (hf : f ∈ wireForms C.program (C.outputs (finProdFinEquiv (i, j)))) :
    ∃ k : Fin p, f.coeff (inputA m p q i k) ≠ 0 ∧ f.coeff (inputB m p q k j) ≠ 0 := by
  by_contra! hall
  let M : ℝ := |f.const| + 1
  let x : Fin (m * p + p * q) → ℝ := fun v => if f.coeff v ≠ 0 then -M else 2 * M
  have hlow : M ≤ f.eval x :=
    (le_minPlusMatMulFn hp x i j fun k => by
      dsimp only [x]
      split_ifs with hA hB
      · exact (hB (hall k hA)).elim
      all_goals linarith [abs_nonneg f.const]).trans
      (congrFun (hC x) (finProdFinEquiv (i, j)) ▸ trace_le_eval_of_mem_wireForms C.program x hf)
  have hsum : ∑ v : Fin (m * p + p * q), (f.coeff v : ℝ) * x v ≤ 0 :=
    Finset.sum_nonpos fun v _ => by
      dsimp only [x]
      split_ifs with hv
      · nlinarith [Nat.cast_nonneg (α := ℝ) (f.coeff v), abs_nonneg f.const]
      · simp [not_not.mp hv]
  linarith [le_abs_self f.const,
    show f.eval x = (∑ v, (f.coeff v : ℝ) * x v) + f.const from rfl]

/-- No constant linear form can belong to any output's syntactic linear-form set. -/
theorem not_constForm_mem_output_wireForms {m p q : ℕ} (hp : 0 < p)
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (minPlusMatMulFn m p q hp))
    {i : Fin m} {j : Fin q} (c : ℝ) :
    LinearForm.constForm c ∉ wireForms C.program (C.outputs (finProdFinEquiv (i, j))) := fun hf =>
  let ⟨_, hA, _⟩ := exists_pair_mem_support_of_mem_output_wireForms hp C hC hf
  hA rfl

/-- No single-variable linear form can belong to any output's syntactic linear-form set. -/
theorem not_single_mem_output_wireForms {m p q : ℕ} (hp : 0 < p)
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (minPlusMatMulFn m p q hp))
    {i : Fin m} {j : Fin q} {f : LinearForm (m * p + p * q)}
    (hf : f ∈ wireForms C.program (C.outputs (finProdFinEquiv (i, j))))
    (v : Fin (m * p + p * q)) (hcoeff : f.coeff = Pi.single v (1 : ℕ)) : False := by
  obtain ⟨k, hA, hB⟩ := exists_pair_mem_support_of_mem_output_wireForms hp C hC hf
  rw [hcoeff, Pi.single_apply] at hA hB
  split_ifs at hA hB with h1 h2
  · exact inputA_ne_inputB i k k j (h1.trans h2.symm)
  all_goals simp at hA hB

/-- No sum of two `A`-variables can belong to any output's syntactic linear-form set. -/
theorem not_twoA_mem_output_wireForms {m p q : ℕ} (hp : 0 < p)
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (minPlusMatMulFn m p q hp))
    {i : Fin m} {j : Fin q} {f : LinearForm (m * p + p * q)}
    (hf : f ∈ wireForms C.program (C.outputs (finProdFinEquiv (i, j))))
    (i₁ i₂ : Fin m) (k₁ k₂ : Fin p)
    (hcoeff : f.coeff = fun v =>
      Pi.single (inputA m p q i₁ k₁) (1 : ℕ) v + Pi.single (inputA m p q i₂ k₂) (1 : ℕ) v) :
    False := by
  obtain ⟨k, _, hB⟩ := exists_pair_mem_support_of_mem_output_wireForms hp C hC hf
  rw [hcoeff] at hB
  simp only [Pi.single_eq_of_ne (inputA_ne_inputB i₁ k₁ k j).symm,
    Pi.single_eq_of_ne (inputA_ne_inputB i₂ k₂ k j).symm, add_zero, ne_eq, not_true_eq_false] at hB

/-- No sum of two `B`-variables can belong to any output's syntactic linear-form set. -/
theorem not_twoB_mem_output_wireForms {m p q : ℕ} (hp : 0 < p)
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (minPlusMatMulFn m p q hp))
    {i : Fin m} {j : Fin q} {f : LinearForm (m * p + p * q)}
    (hf : f ∈ wireForms C.program (C.outputs (finProdFinEquiv (i, j))))
    (k₁ k₂ : Fin p) (j₁ j₂ : Fin q)
    (hcoeff : f.coeff = fun v =>
      Pi.single (inputB m p q k₁ j₁) (1 : ℕ) v + Pi.single (inputB m p q k₂ j₂) (1 : ℕ) v) :
    False := by
  obtain ⟨k, hA, _⟩ := exists_pair_mem_support_of_mem_output_wireForms hp C hC hf
  rw [hcoeff] at hA
  simp only [Pi.single_eq_of_ne (inputA_ne_inputB i k k₁ j₁),
    Pi.single_eq_of_ne (inputA_ne_inputB i k k₂ j₂), add_zero, ne_eq, not_true_eq_false] at hA

/-- **Triple-exclusivity criterion:** any `A_{i', k₁} + B_{k₂, j'}` form appearing in output
`(i, j)` must satisfy `i' = i`, `k₁ = k₂`, and `j' = j`. -/
theorem eq_of_triple_mem_output_wireForms {m p q : ℕ} (hp : 0 < p)
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (minPlusMatMulFn m p q hp))
    {i i' : Fin m} {k₁ k₂ : Fin p} {j j' : Fin q} {f : LinearForm (m * p + p * q)}
    (hf : f ∈ wireForms C.program (C.outputs (finProdFinEquiv (i, j))))
    (hcoeff : f.coeff = fun v =>
      Pi.single (inputA m p q i' k₁) (1 : ℕ) v + Pi.single (inputB m p q k₂ j') (1 : ℕ) v) :
    i' = i ∧ k₁ = k₂ ∧ j' = j := by
  obtain ⟨k, hA, hB⟩ := exists_pair_mem_support_of_mem_output_wireForms hp C hC hf
  rw [hcoeff] at hA hB
  simp only [Pi.single_eq_of_ne (inputA_ne_inputB i k k₂ j'),
    Pi.single_eq_of_ne (inputA_ne_inputB i' k₁ k j).symm, add_zero, zero_add,
    Pi.single_apply] at hA hB
  split_ifs at hA hB with h1 h2
  · exact ⟨(inputA_injective h1).1.symm, (inputA_injective h1).2.symm.trans (inputB_injective h2).1,
      (inputB_injective h2).2.symm⟩
  all_goals simp at hA hB

end Cslib.Circuits.MinPlus
