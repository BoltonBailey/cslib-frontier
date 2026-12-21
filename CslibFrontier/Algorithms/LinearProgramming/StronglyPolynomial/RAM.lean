/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Matrix.Mul

/-!
# Rational Scalar/Address RAM and Strongly Polynomial LP Specification

This module defines the finite scalar/address RAM model (`Instr`, `Program`, `State`, `execInstr`,
`step`, `Trace`), rational bit-length accounting (`ratBits`, `totalBits`, `scalarBound`), and the
formal specifications for strongly polynomial linear-programming feasibility and optimization over
`ℚ` and arbitrary linearly ordered fields (`StronglyPolynomialFeasibility`,
`StronglyPolynomialOptimization`, `StronglyPolynomialOrderedFieldFeasibility`), following
[OpenAI2026StronglyPolynomialLP] (Theorem 1.1, Corollary 1.2, and Section 2).

This module provides machine-model definitions and formal problem specifications only; the Layer-B
algorithmic constructions and theorems are tracked under #18393.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RAM.Instr`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RAM.Program`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RAM.State`: scalar/address RAM with
  disjoint scalar (`K`) and index (`ℕ`) register banks.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RAM.execInstr`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RAM.step`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RAM.Trace`: deterministic step semantics
  and finite execution traces.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RAM.polyBound`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RAM.ratBits`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RAM.totalBits`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RAM.scalarBound`: polynomial envelopes
  and canonical reduced-fraction bit-length bounds.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.lpInput`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Feasible`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.FeasibilityOutput`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.OptimizationOutput`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.StronglyPolynomialFeasibility`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.StronglyPolynomialOptimization`:
  strongly polynomial LP problem statements (Smale's 9th problem), reusing
  `Cslib.ForMathlib.Matrix.SparseFarkasCertificate` from
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Theorem 1.1, Corollary 1.2, and Section 2
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.RAM.Basic` and
  `OAI.Optimization.LinearProgramming.RAM.Specification`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

namespace RAM

variable {K : Type*}

/-- Primitive instructions of the scalar/address RAM. Direct register indices and branch targets
are fixed constants inside the program; indirect addresses come exclusively from the index bank. -/
inductive Instr where
  /-- Load a rational constant `q` into scalar register `dst`. -/
  | const (dst : ℕ) (q : ℚ)
  /-- Copy scalar register `src` into `dst`. -/
  | copy (dst src : ℕ)
  /-- Store `data[left] + data[right]` in scalar register `dst`. -/
  | add (dst left right : ℕ)
  /-- Store `data[left] - data[right]` in scalar register `dst`. -/
  | sub (dst left right : ℕ)
  /-- Store `data[left] * data[right]` in scalar register `dst`. -/
  | mul (dst left right : ℕ)
  /-- Store `data[left] / data[right]` in scalar register `dst` (faults on zero divisor). -/
  | div (dst left right : ℕ)
  /-- Indirect scalar load `data[dst] := data[index[addr]]`. -/
  | load (dst addr : ℕ)
  /-- Indirect scalar store `data[index[addr]] := data[src]`. -/
  | store (addr src : ℕ)
  /-- Load natural constant `n` into address register `dst`. -/
  | addrConst (dst n : ℕ)
  /-- Copy address register `src` into `dst`. -/
  | addrCopy (dst src : ℕ)
  /-- Store `index[src] + 1` in address register `dst`. -/
  | incr (dst src : ℕ)
  /-- Store `index[src] - 1` in address register `dst`. -/
  | decr (dst src : ℕ)
  /-- Indirect address load `index[dst] := index[index[addr]]`. -/
  | addrLoad (dst addr : ℕ)
  /-- Indirect address store `index[index[addr]] := index[src]`. -/
  | addrStore (addr src : ℕ)
  /-- Branch to `yes` if `data[left] < data[right]`, otherwise to `no`. -/
  | branchLT (left right yes no : ℕ)
  /-- Branch to `yes` if `index[left] < index[right]`, otherwise to `no`. -/
  | branchAddrLT (left right yes no : ℕ)
  /-- Unconditional jump to instruction address `target`. -/
  | jump (target : ℕ)
  /-- Halt execution and record output tag `tag`. -/
  | halt (tag : ℕ)
  deriving DecidableEq, Repr

/-- A finite scalar/address RAM program. -/
abbrev Program := List Instr

/-- Machine state with disjoint scalar (`data`) and address (`index`) register banks. -/
@[ext]
structure State (K : Type*) where
  /-- Current program counter. -/
  pc : ℕ
  /-- Scalar register file over the ordered field `K`. -/
  data : ℕ → K
  /-- Nonnegative integer address register file. -/
  index : ℕ → ℕ
  /-- Optional halting tag (`none` while running). -/
  output : Option ℕ

/-- Initial machine state loading `dims` into `index` and `input` into `data`, zero-padded. -/
@[expose] def start [Zero K] (dims : List ℕ) (input : List K) : State K where
  pc := 0
  data i := input[i]?.getD 0
  index i := dims[i]?.getD 0
  output := none

/-- Update scalar register `dst` to `x` and advance the program counter by one. -/
@[expose] def State.putData (s : State K) (dst : ℕ) (x : K) : State K :=
  { s with pc := s.pc + 1, data := Function.update s.data dst x }

/-- Update address register `dst` to `x` and advance the program counter by one. -/
@[expose] def State.putIndex (s : State K) (dst x : ℕ) : State K :=
  { s with pc := s.pc + 1, index := Function.update s.index dst x }

@[simp, scoped grind =]
theorem start_pc [Zero K] (dims : List ℕ) (input : List K) :
    (start dims input).pc = 0 := rfl

@[simp, scoped grind =]
theorem start_output [Zero K] (dims : List ℕ) (input : List K) :
    (start dims input).output = none := rfl

@[simp, scoped grind =]
theorem start_data [Zero K] (dims : List ℕ) (input : List K) (i : ℕ) :
    (start dims input).data i = input[i]?.getD 0 := rfl

@[simp, scoped grind =]
theorem start_index [Zero K] (dims : List ℕ) (input : List K) (i : ℕ) :
    (start dims input).index i = dims[i]?.getD 0 := rfl

@[simp, scoped grind =]
theorem State.putData_pc (s : State K) (dst : ℕ) (x : K) :
    (s.putData dst x).pc = s.pc + 1 := rfl

@[simp, scoped grind =]
theorem State.putData_output (s : State K) (dst : ℕ) (x : K) :
    (s.putData dst x).output = s.output := rfl

@[simp, scoped grind =]
theorem State.putData_index (s : State K) (dst : ℕ) (x : K) :
    (s.putData dst x).index = s.index := rfl

@[simp, scoped grind =]
theorem State.putData_data (s : State K) (dst : ℕ) (x : K) :
    (s.putData dst x).data = Function.update s.data dst x := rfl

@[simp, scoped grind =]
theorem State.putIndex_pc (s : State K) (dst x : ℕ) :
    (s.putIndex dst x).pc = s.pc + 1 := rfl

@[simp, scoped grind =]
theorem State.putIndex_output (s : State K) (dst x : ℕ) :
    (s.putIndex dst x).output = s.output := rfl

@[simp, scoped grind =]
theorem State.putIndex_data (s : State K) (dst x : ℕ) :
    (s.putIndex dst x).data = s.data := rfl

@[simp, scoped grind =]
theorem State.putIndex_index (s : State K) (dst x : ℕ) :
    (s.putIndex dst x).index = Function.update s.index dst x := rfl

/-- Single-instruction transition function over any linearly ordered field `K`.
Division by zero returns `none`. -/
@[expose] def execInstr [Field K] [LinearOrder K]
    (i : Instr) (s : State K) : Option (State K) :=
  match i with
  | .const d q => some (s.putData d (q : K))
  | .copy d a => some (s.putData d (s.data a))
  | .add d a b => some (s.putData d (s.data a + s.data b))
  | .sub d a b => some (s.putData d (s.data a - s.data b))
  | .mul d a b => some (s.putData d (s.data a * s.data b))
  | .div d a b => if s.data b = 0 then none else some (s.putData d (s.data a / s.data b))
  | .load d a => some (s.putData d (s.data (s.index a)))
  | .store a d => some (s.putData (s.index a) (s.data d))
  | .addrConst d n => some (s.putIndex d n)
  | .addrCopy d a => some (s.putIndex d (s.index a))
  | .incr d a => some (s.putIndex d (s.index a + 1))
  | .decr d a => some (s.putIndex d (s.index a - 1))
  | .addrLoad d a => some (s.putIndex d (s.index (s.index a)))
  | .addrStore a d => some (s.putIndex (s.index a) (s.index d))
  | .branchLT a b yes no => some { s with pc := if s.data a < s.data b then yes else no }
  | .branchAddrLT a b yes no => some { s with pc := if s.index a < s.index b then yes else no }
  | .jump target => some { s with pc := target }
  | .halt tag => some { s with output := some tag }

/-- One execution step of program `p` from state `s`. Halted states, out-of-range program counters,
and zero divisions have no successor. -/
@[expose] def step [Field K] [LinearOrder K]
    (p : Program) (s : State K) : Option (State K) :=
  match s.output, p[s.pc]? with
  | none, some i => execInstr i s
  | _, _ => none

/-- A halted machine cannot step further. -/
@[simp]
theorem step_of_output_some [Field K] [LinearOrder K]
    (p : Program) (s : State K) {tag : ℕ} (h : s.output = some tag) :
    step p s = none := by
  simp [step, h]

/-- Full `k`-step execution trace starting from `s`. -/
@[expose] def Trace [Field K] [LinearOrder K]
    (p : Program) (s : State K) (k : ℕ) (t : Fin (k + 1) → State K) : Prop :=
  t 0 = s ∧ ∀ i : Fin k, step p (t i.castSucc) = some (t i.succ)

/-- Polynomial envelope `c * (n + 1) ^ e` for step and bit-length bounds. -/
@[expose] def polyBound (c e n : ℕ) : ℕ := c * (n + 1) ^ e

/-- Monotonicity of `polyBound` in its argument `n`. -/
theorem polyBound_mono (c e : ℕ) {m n : ℕ} (h : m ≤ n) :
    polyBound c e m ≤ polyBound c e n :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) e)

/-- Bit-length of a reduced rational: one sign bit, one or more numerator bits, and one or more
denominator bits. -/
@[expose] def ratBits (q : ℚ) : ℕ := 3 + q.num.natAbs.log2 + q.den.log2

@[simp, scoped grind =]
theorem ratBits_zero : ratBits 0 = 3 := by
  decide

/-- Every rational has bit-length at least `3`. -/
theorem three_le_ratBits (q : ℚ) : 3 ≤ ratBits q :=
  Nat.le_add_right_of_le (Nat.le_add_right 3 _)

/-- Total bit-length of a list of rational inputs. -/
@[expose] def totalBits (xs : List ℚ) : ℕ := (xs.map ratBits).sum

@[simp, scoped grind =]
theorem totalBits_nil : totalBits [] = 0 := rfl

@[simp, scoped grind =]
theorem totalBits_cons (q : ℚ) (xs : List ℚ) :
    totalBits (q :: xs) = ratBits q + totalBits xs := rfl

@[simp, scoped grind =]
theorem totalBits_append (xs ys : List ℚ) :
    totalBits (xs ++ ys) = totalBits xs + totalBits ys := by
  simp [totalBits]

/-- Uniform upper bound `B` on the bit-length of every scalar register in state `s`. -/
@[expose] def scalarBound (B : ℕ) (s : State ℚ) : Prop := ∀ j, ratBits (s.data j) ≤ B

/-- Widening a `scalarBound` preserves validity. -/
theorem scalarBound_mono {B₁ B₂ : ℕ} {s : State ℚ} (h : scalarBound B₁ s) (hle : B₁ ≤ B₂) :
    scalarBound B₂ s := fun j => (h j).trans hle

end RAM

open RAM Matrix

variable {K : Type*}

/-- Row-major scalar tape encoding of `A` followed by `b`. -/
@[expose] def lpInput {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) : List K :=
  (List.ofFn fun i => List.ofFn (A i)).flatten ++ List.ofFn b

@[simp, scoped grind =]
theorem lpInput_length {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    (lpInput A b).length = m * d + m := by
  simp [lpInput, List.length_flatten, Function.comp_def]

/-- Read a contiguous length-`n` vector starting at scalar register `offset`. -/
@[expose] def readVector (s : State K) (offset n : ℕ) : Fin n → K :=
  fun i => s.data (offset + i.val)

/-- Primal feasibility predicate `A *ᵥ x ≤ b`. -/
@[expose] def Feasible [Field K] [LinearOrder K] {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (x : Fin d → K) : Prop :=
  A *ᵥ x ≤ b

/-- Output convention for feasibility: tag `0` returns a feasible primal point; tag `1` returns
a sparse Farkas certificate. -/
@[expose] def FeasibilityOutput [Field K] [LinearOrder K] {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (s : State K) : Prop :=
  (s.output = some 0 ∧ Feasible A b (readVector s 0 d)) ∨
  (s.output = some 1 ∧ Cslib.ForMathlib.Matrix.SparseFarkasCertificate A b (readVector s 0 m))

/-- Normalized output convention for ordered-field feasibility, fixing `b ⬝ᵥ y = -1`. -/
@[expose] def NormalizedFeasibilityOutput [Field K] [LinearOrder K] {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (s : State K) : Prop :=
  (s.output = some 0 ∧ Feasible A b (readVector s 0 d)) ∨
  (s.output = some 1 ∧ Cslib.ForMathlib.Matrix.SparseFarkasCertificate A b (readVector s 0 m) ∧
    b ⬝ᵥ readVector s 0 m = -1)

/-- Output convention for optimization: tag `0` certifies infeasibility, tag `1` returns an optimal
primal-dual pair and shared objective value, and tag `2` returns a feasible base point and
unit-gain recession ray. -/
@[expose] def OptimizationOutput {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (c : Fin d → ℚ) (s : State ℚ) : Prop :=
  let x := readVector s 0 d
  let y := readVector s d m
  let value := s.data (d + m)
  let v := readVector s d d
  (s.output = some 0 ∧ Cslib.ForMathlib.Matrix.SparseFarkasCertificate A b (readVector s 0 m)) ∨
  (s.output = some 1 ∧ Feasible A b x ∧ 0 ≤ y ∧ A.transpose *ᵥ y = c ∧
    c ⬝ᵥ x = value ∧ b ⬝ᵥ y = value ∧ ∀ z, Feasible A b z → c ⬝ᵥ z ≤ value) ∨
  (s.output = some 2 ∧ Feasible A b x ∧ A *ᵥ v ≤ 0 ∧ c ⬝ᵥ v = 1)

/-- Strongly polynomial rational linear-programming feasibility on a fixed scalar/address RAM
(Theorem 1.1 of [OpenAI2026StronglyPolynomialLP]). -/
@[expose] def StronglyPolynomialFeasibility : Prop :=
  ∃ (p : Program) (c e bC bE : ℕ), ∀ (m d : ℕ), 0 < m → 0 < d →
    ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    ∃ (k : ℕ) (t : Fin (k + 1) → State ℚ),
      Trace p (start [m, d] (lpInput A b)) k t ∧ k ≤ polyBound c e (m + d) ∧
      (∀ i, scalarBound (polyBound bC bE (totalBits (lpInput A b))) (t i)) ∧
      FeasibilityOutput A b (t (Fin.last k))

/-- Strongly polynomial rational linear-programming optimization on a fixed scalar/address RAM
(Corollary 1.2 of [OpenAI2026StronglyPolynomialLP]). -/
@[expose] def StronglyPolynomialOptimization : Prop :=
  ∃ (p : Program) (c e bC bE : ℕ), ∀ (m d : ℕ), 0 < m → 0 < d →
    ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (obj : Fin d → ℚ),
    let input := lpInput A b ++ List.ofFn obj
    ∃ (k : ℕ) (t : Fin (k + 1) → State ℚ),
      Trace p (start [m, d] input) k t ∧ k ≤ polyBound c e (m + d) ∧
      (∀ i, scalarBound (polyBound bC bE (totalBits input)) (t i)) ∧
      OptimizationOutput A b obj (t (Fin.last k))

universe u

/-- Uniform strongly polynomial ordered-field feasibility: one finite rational-constant program
decides `A *ᵥ x ≤ b` over every linearly ordered field `K` in dimension-polynomial steps. -/
@[expose] def StronglyPolynomialOrderedFieldFeasibility : Prop :=
  ∃ (p : Program) (c e : ℕ),
    ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
    ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K),
    ∃ (k : ℕ) (t : Fin (k + 1) → State K),
      Trace p (start [m, d] (lpInput A b)) k t ∧ k ≤ polyBound c e (m + d) ∧
      NormalizedFeasibilityOutput A b (t (Fin.last k))

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
