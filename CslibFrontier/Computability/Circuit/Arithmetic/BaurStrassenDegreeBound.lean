/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.Gradient
public import CslibFrontier.Computability.Circuit.Arithmetic.NonscalarCost
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.MapOp
public import CslibFrontier.Foundations.Data.MvPolynomial.PowerSum
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import CslibFrontier.Foundations.Data.MvPolynomial.TotalDegreeDimension
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Fixed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strassen and Baur–Strassen degree bounds for unrestricted algebraic circuits

This file formalizes Strassen's degree method [Strassen1973] and composes it with the
reverse-mode differentiation theorem of Baur and Strassen [BaurStrassen1983] from
`CslibFrontier.Computability.Circuit.Arithmetic.Gradient`, closing the open gap noted there.

## Main definitions

The nonscalar gate predicate and cost are defined in
`CslibFrontier.Computability.Circuit.Arithmetic.NonscalarCost`.

* `Cslib.Circuits.Program.graphPiece`: the degree-`t` slice of Strassen's graded subalgebra
  inside `K[X][T]` generated in degree `1` by `1`, the inputs `X i`, and the nonscalar
  multiplication gate polynomials of a program.

## Main results

* `Cslib.Circuits.Circuit.exists_gradient_nonscalarMulCost`: reverse-mode differentiation
  preserving both total size `≤ 5 * c.size + 2` and nonscalar multiplication count
  `≤ 3 * c.nonscalarMulCost` (and `mulCost ≤ 3 * c.program.cost ArithOp.mulCost`).
* `Cslib.Circuits.Program.graphPiece_finrank_le`: Strassen's subalgebra dimension bound
  `Module.finrank K (p.graphPiece t) ≤ 2 ^ p.nonscalarMulCost * Nat.choose (t + n) n`.
* `Cslib.Circuits.Circuit.two_pow_nonscalarMulCost_ge_of_linearIndependent`: Strassen's general
  degree lower bound (`D ≤ 2 ^ c.nonscalarMulCost`), plus smooth-fibre Bézout specialization
  `Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost` and base-change to
  `AlgebraicClosure K`.
* `Cslib.Circuits.Circuit.pow_le_two_pow_three_mul_nonscalarMulCost_of_psum` and
  `Circuit.pow_le_two_pow_three_mul_mulCost_of_psum`: Baur–Strassen's `Ω(n log d)` lower bound
  `d ^ n ≤ 2 ^ (3 * cost)` for a single power sum `∑ i, X i ^ (d + 1)`.
* `Cslib.Circuits.Circuit.factorial_le_two_pow_nonscalarMulCost_of_esymmTuple` and
  `Circuit.factorial_le_two_pow_nonscalarMulCost_of_prodSubEval`: `Ω(n log n)` lower bounds
  (`n! ≤ 2 ^ c.nonscalarMulCost`) for `(e_1, …, e_n)` and multipoint evaluation of
  `∏ i, (a j - X i)`.
* `Cslib.Circuits.Circuit.factorial_min_le_two_pow_three_mul_nonscalarMulCost_of_esymm` and
  `Circuit.half_min_mul_log_le_three_mul_nonscalarMulCost_of_esymm`: standalone division-free
  `Ω(m log m)` lower bounds (`m! ≤ 2 ^ (3 * c.nonscalarMulCost)` and
  `(m / 2) * Nat.log 2 (m / 2) ≤ 3 * c.nonscalarMulCost`, which is `0` for `m ≤ 3`, where
  `m = min k (n - k)`) for a single elementary symmetric polynomial `e_k` (`1 ≤ k < n`);
  Corollary 2 of [BaurStrassen1983] (`Ω(n log m)`) is out of scope of this module.

## References

* [V. Strassen, *Die Berechnungskomplexität von elementarsymmetrischen Funktionen und von
  Interpolationskoeffizienten*][Strassen1973]
* [W. Baur and V. Strassen, *The complexity of partial derivatives*][BaurStrassen1983]
* [P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*,
  Chapter 8][BurgisserClausenShokrollahi1997]
-/

public section

namespace Cslib.Circuits

open MvPolynomial

section NonscalarCost

variable {K : Type*} [CommSemiring K] {n g m : ℕ}

/-- The formal polynomial carried by wire `w` of an arithmetic program `p`. -/
private noncomputable def wirePoly (p : Program (arithSignature K) n g) (w : Wire n g) :
    MvPolynomial (Fin n) K :=
  p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w

private theorem wirePoly_gate_castSucc (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (w : Wire n g) :
    wirePoly (p.gate line) w.castSucc = wirePoly p w :=
  Program.trace_gate_castSucc p line _ _ w

private theorem wirePoly_gate_last (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) :
    wirePoly (p.gate line) (.gate (Fin.last g)) =
      arithInterpretationWith K MvPolynomial.C line.op fun a => wirePoly p (line.wires a) :=
  Program.trace_gate_last p line _ _

omit [CommSemiring K] in
private theorem mulWire_mapWires {n₁ n₂ g₁ g₂ : ℕ} (line : Line (arithSignature K) n₁ g₁)
    (wmap : Wire n₁ g₁ → Wire n₂ g₂) (h : line.op = .mul) (idx : Fin 2) :
    Line.mulWire (line.mapWires wmap) (by simpa using h) idx = wmap (Line.mulWire line h idx) := by
  dsimp only [Line.mulWire, Line.mapWires]
  exact congrArg (wmap ∘ line.wires) (Fin.ext rfl)

omit [CommSemiring K] in
private theorem mulWire_congr {l₁ l₂ : Line (arithSignature K) n g} (heq : l₁ = l₂)
    (h₁ : l₁.op = .mul) (h₂ : l₂.op = .mul) (idx : Fin 2) :
    Line.mulWire l₁ h₁ idx = Line.mulWire l₂ h₂ idx := by
  subst heq
  rfl

private theorem isNonscalarMulGate_gate_last_iff (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) :
    (p.gate line).IsNonscalarMulGate (Fin.last g) ↔
      ∃ hop : line.op = .mul,
        wirePoly p (Line.mulWire line hop 0) ∉
          Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K) ∧
        wirePoly p (Line.mulWire line hop 1) ∉
          Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K) := by
  unfold Program.IsNonscalarMulGate
  rw [Program.lines_gate_last]
  simp only [Line.mapWires, Wire.Renaming.castSucc_apply, Function.comp_apply,
    Program.trace_gate_castSucc, wirePoly, Line.mulWire]

private theorem wirePoly_mapOp {L : Type*} [CommSemiring L] (φ : K →+* L)
    (p : Program (arithSignature K) n g) (w : Wire n g) :
    wirePoly (p.mapOp (ArithOp.map φ)) w = MvPolynomial.map φ (wirePoly p w) := by
  let c : Circuit (arithSignature K) n 1 := ⟨p, fun _ => w⟩
  have hc : wirePoly (p.mapOp (ArithOp.map φ)) w =
      (c.mapOp (ArithOp.map φ)).polynomial 0 := rfl
  have hc0 : wirePoly p w = c.polynomial 0 := rfl
  rw [hc, hc0, Circuit.polynomial_mapOp_ringHom]

private theorem mem_range_C_map {L : Type*} [CommSemiring L] (φ : K →+* L)
    {f : MvPolynomial (Fin n) K}
    (hf : f ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)) :
    MvPolynomial.map φ f ∈ Set.range (MvPolynomial.C : L → MvPolynomial (Fin n) L) := by
  rcases hf with ⟨a, rfl⟩
  exact ⟨φ a, (map_C φ a).symm⟩

theorem Program.nonscalarMulCost_mapOp_le {L : Type*} [CommSemiring L] (φ : K →+* L)
    (p : Program (arithSignature K) n g) :
    (p.mapOp (ArithOp.map φ)).nonscalarMulCost ≤ p.nonscalarMulCost := by
  classical
  induction p with
  | empty => rfl
  | gate p line ih =>
    change ((p.mapOp (ArithOp.map φ)).gate (line.mapOp (ArithOp.map φ))).nonscalarMulCost ≤ _
    rw [Program.nonscalarMulCost_gate, Program.nonscalarMulCost_gate]
    refine Nat.add_le_add ih ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      rw [isNonscalarMulGate_gate_last_iff] at h1 ⊢
      obtain ⟨hop, hw0, hw1⟩ := h1
      have hop0 : line.op = .mul := by
        rcases line with ⟨op, wires⟩
        cases op <;> simp [Line.mapOp, ArithOp.map] at hop
        rfl
      refine ⟨hop0, ?_, ?_⟩
      · intro hc
        apply hw0
        have heq : Line.mulWire (line.mapOp (ArithOp.map φ)) hop 0 = Line.mulWire line hop0 0 := by
          dsimp only [Line.mulWire, Line.mapOp]
          exact congrArg line.wires (Fin.ext rfl)
        rw [heq, wirePoly_mapOp]
        exact mem_range_C_map φ hc
      · intro hc
        apply hw1
        have heq : Line.mulWire (line.mapOp (ArithOp.map φ)) hop 1 = Line.mulWire line hop0 1 := by
          dsimp only [Line.mulWire, Line.mapOp]
          exact congrArg line.wires (Fin.ext rfl)
        rw [heq, wirePoly_mapOp]
        exact mem_range_C_map φ hc
    · exact Nat.zero_le _
    · exact le_rfl

/-- Mapping constants along a ring homomorphism cannot increase `nonscalarMulCost`. -/
theorem Circuit.nonscalarMulCost_mapOp_le {L : Type*} [CommSemiring L] (φ : K →+* L)
    (c : Circuit (arithSignature K) n m) :
    (c.mapOp (ArithOp.map φ)).nonscalarMulCost ≤ c.nonscalarMulCost :=
  c.program.nonscalarMulCost_mapOp_le φ

omit [CommSemiring K] in
private theorem mulCost_projectionCircuit (ρ : Fin m → Fin n ⊕ K) :
    (Arithmetic.projectionCircuit ρ).program.cost ArithOp.mulCost = 0 := by
  have hp : ∀ {r : ℕ} (f : Fin r → Circuit (arithSignature K) n 1),
      (∀ i, (f i).program.cost ArithOp.mulCost = 0) →
      (Circuit.pi f).program.cost ArithOp.mulCost = 0 := by
    intro r f hf
    induction r with
    | zero => simp [Circuit.pi]
    | succ r ih =>
      rw [Circuit.pi, Circuit.append, Program.cost_append, ih _ fun _ => hf _, hf]
  refine hp _ fun i => ?_
  rcases ρ i with _ | a
  · simp
  · rfl

private theorem nonscalarMulCost_eq_zero_of_mulCost_eq_zero (p : Program (arithSignature K) n g)
    (hp : p.cost ArithOp.mulCost = 0) : p.nonscalarMulCost = 0 :=
  Nat.eq_zero_of_le_zero (hp ▸ p.nonscalarMulCost_le_mulCost)

private theorem wirePoly_append_appendedWire (p : Program (arithSignature K) n g)
    (feed : Fin m → Wire n g) {g₂ : ℕ} (q : Program (arithSignature K) m g₂)
    (w : Wire m g₂) :
    wirePoly (p.append feed q) (Program.appendedWire feed w) =
      MvPolynomial.aeval (fun i => wirePoly p (feed i)) (wirePoly q w) := by
  rw [wirePoly, Program.trace_append_appendedWire]
  let h : Homomorphism (arithInterpretationWith K MvPolynomial.C)
      (arithInterpretationWith K MvPolynomial.C) :=
    ⟨MvPolynomial.aeval (fun i => wirePoly p (feed i)), fun op args => by
      cases op <;> simp [arithInterpretationWith]⟩
  simpa [h, wirePoly, Function.comp_def] using (congrFun (q.map_trace h MvPolynomial.X) w).symm

private theorem nonscalarMulCost_append_le {g₁ g₂ : ℕ}
    (p : Program (arithSignature K) n g₁) (hp : p.cost ArithOp.mulCost = 0)
    (feed : Fin m → Wire n g₁) (q : Program (arithSignature K) m g₂) :
    (p.append feed q).nonscalarMulCost ≤ q.nonscalarMulCost := by
  classical
  induction q with
  | empty => simp [Program.append, nonscalarMulCost_eq_zero_of_mulCost_eq_zero p hp]
  | gate q line ih =>
    rw [Program.append, Program.nonscalarMulCost_gate, Program.nonscalarMulCost_gate]
    refine Nat.add_le_add ih ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      rw [isNonscalarMulGate_gate_last_iff] at h1 ⊢
      obtain ⟨hop, hw0, hw1⟩ := h1
      have hop0 : line.op = .mul := hop
      have hwire (idx : Fin 2)
          (hw : wirePoly (p.append feed q)
            (Line.mulWire (line.mapWires (Program.appendedWire feed)) hop idx) ∉
            Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)) :
          wirePoly q (Line.mulWire line hop0 idx) ∉
            Set.range (MvPolynomial.C : K → MvPolynomial (Fin m) K) := by
        rintro ⟨a, ha⟩
        apply hw
        rw [mulWire_mapWires line (Program.appendedWire feed) hop0 idx,
          wirePoly_append_appendedWire]
        exact ⟨a, by rw [← ha, aeval_C, MvPolynomial.algebraMap_eq]⟩
      exact ⟨hop0, hwire 0 hw0, hwire 1 hw1⟩
    · exact Nat.zero_le _
    · exact le_rfl

/-- Composing with a projection specialization cannot increase `nonscalarMulCost`. -/
theorem Circuit.nonscalarMulCost_comp_projectionCircuit_le {r : ℕ}
    (c : Circuit (arithSignature K) m r) (ρ : Fin m → Fin n ⊕ K) :
    (c.comp (Arithmetic.projectionCircuit ρ)).nonscalarMulCost ≤ c.nonscalarMulCost :=
  nonscalarMulCost_append_le _ (mulCost_projectionCircuit ρ) _ c.program

end NonscalarCost

section NonscalarGradient

open ReverseMode

variable {K : Type*} [CommSemiring K] {n g m : ℕ}

private noncomputable def nsStep (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (s : State K n (g + 1) m) : State K n g m :=
  open Classical in
  match line with
  | ⟨.add, wires⟩ =>
    let r := s.restrict
    let a := s.adjoint (.gate (Fin.last g))
    (r.accumulate (wires 0) a).accumulate (wires 1) (Wire.castSucc a)
  | ⟨.mul, wires⟩ =>
    let r := s.restrict
    let a := s.adjoint (.gate (Fin.last g))
    let w0 := wires 0
    let w1 := wires 1
    if wirePoly p w0 ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K) then
      let r₁ := r.push .mul ![a, r.value w0]
      r₁.accumulate w1 r.last
    else if wirePoly p w1 ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K) then
      let r₁ := r.push .mul ![a, r.value w1]
      r₁.accumulate w0 r.last
    else
      let r₁ := r.push .mul ![a, r.value w1]
      let r₂ := r₁.accumulate w0 r.last
      let r₃ := r₂.push .mul ![Wire.castSucc (Wire.castSucc a), r₂.value w0]
      r₃.accumulate w1 r₂.last
  | ⟨.const _, _⟩ => s.restrict

private noncomputable def nsBackward :
    {g : ℕ} → (p : Program (arithSignature K) n g) → State K n g m → State K n 0 m
  | _, .empty, s => s
  | _, .gate p line, s => nsBackward p (nsStep p line s)

/-- Reverse-mode differentiation keeping scalar multiplications scalar when emitting adjoints. -/
private noncomputable def Circuit.withNonscalarGradient (c : Circuit (arithSignature K) n m)
    (j : Fin m) (seed zero : K) : Circuit (arithSignature K) n (m + n) :=
  let s := nsBackward c.program (init c j seed zero)
  ⟨s.program, Fin.append s.kept fun i => s.adjoint (.input i)⟩

private theorem nsStep_represents (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (s : State K n (g + 1) m)
    (out : Fin m → MvPolynomial (Fin n) K)
    (h : s.Represents MvPolynomial.C MvPolynomial.X (wirePoly (p.gate line)) out) :
    (nsStep p line s).Represents MvPolynomial.C MvPolynomial.X (wirePoly p) out := by
  have hv : wirePoly (p.gate line) ∘ Wire.castSucc = wirePoly p :=
    funext (wirePoly_gate_castSucc p line)
  have hr : s.restrict.Represents MvPolynomial.C MvPolynomial.X (wirePoly p) out :=
    hv ▸ State.represents_restrict h
  rcases line with ⟨op, wires⟩
  cases op with
  | add =>
    exact State.represents_accumulate (State.represents_accumulate hr _ _) _ _
  | mul =>
    dsimp only [nsStep]
    split_ifs
    · exact State.represents_accumulate (State.represents_push hr _ _) _ _
    · exact State.represents_accumulate (State.represents_push hr _ _) _ _
    · exact State.represents_accumulate
        (State.represents_push (State.represents_accumulate (State.represents_push hr _ _) _ _) _ _)
        _ _
  | const _ => exact hr

private theorem trace_push_mul_last (p : Program (arithSignature K) n g)
    (st : State K n g m) (out : Fin m → MvPolynomial (Fin n) K)
    (hrep : st.Represents MvPolynomial.C MvPolynomial.X (wirePoly p) out)
    (a0 : Wire n st.size) (w : Wire n g) :
    (st.push .mul ![a0, st.value w]).program.trace
        (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X st.last =
      st.program.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X a0 *
        wirePoly p w := by
  have hw : st.program.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X
      (st.value w) = wirePoly p w := congrFun hrep.1 w
  dsimp only [State.push, State.last]
  rw [Program.trace_gate_last]
  simp only [arithInterpretationWith_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hw]

private theorem adjointSum_push_mul_accumulate {M : Type*} [AddCommMonoid M]
    [Module (MvPolynomial (Fin n) K) M] (D : MvPolynomial (Fin n) K → M)
    (p : Program (arithSignature K) n g) (st : State K n g m)
    (out : Fin m → MvPolynomial (Fin n) K)
    (hrep : st.Represents MvPolynomial.C MvPolynomial.X (wirePoly p) out)
    (a0 : Wire n st.size) (wc wt : Wire n g) :
    ((st.push .mul ![a0, st.value wc]).accumulate wt st.last).adjointSum
        MvPolynomial.C MvPolynomial.X D (wirePoly p) =
      st.adjointSum MvPolynomial.C MvPolynomial.X D (wirePoly p) +
        st.program.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X a0 •
          (wirePoly p wc • D (wirePoly p wt)) := by
  rw [State.adjointSum_accumulate, State.adjointSum_push,
    trace_push_mul_last p st out hrep a0 wc, mul_smul]

private theorem nsStep_mul_eq_of_const_left (p : Program (arithSignature K) n g)
    (wires : Fin 2 → Wire n g) (s : State K n (g + 1) m)
    (hc0 : wirePoly p (wires 0) ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)) :
    nsStep p ⟨.mul, wires⟩ s =
      (s.restrict.push .mul ![s.adjoint (.gate (Fin.last g)),
        s.restrict.value (wires 0)]).accumulate (wires 1) s.restrict.last := by
  simp only [nsStep, hc0, ↓reduceIte]

private theorem nsStep_mul_eq_of_const_right (p : Program (arithSignature K) n g)
    (wires : Fin 2 → Wire n g) (s : State K n (g + 1) m)
    (hc0 : wirePoly p (wires 0) ∉ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K))
    (hc1 : wirePoly p (wires 1) ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)) :
    nsStep p ⟨.mul, wires⟩ s =
      (s.restrict.push .mul ![s.adjoint (.gate (Fin.last g)),
        s.restrict.value (wires 1)]).accumulate (wires 0) s.restrict.last := by
  simp only [nsStep, hc0, hc1, ↓reduceIte]

private theorem nsStep_adjointSum {M : Type*} [AddCommMonoid M]
    [Module (MvPolynomial (Fin n) K) M] (D : MvPolynomial (Fin n) K → M)
    (hadd : ∀ a b, D (a + b) = D a + D b)
    (hmul : ∀ a b, D (a * b) = a • D b + b • D a)
    (hconst : ∀ c : K, D (C c) = 0)
    (p : Program (arithSignature K) n g) :
    ∀ (line : Line (arithSignature K) n g) (s : State K n (g + 1) m)
      (out : Fin m → MvPolynomial (Fin n) K),
      s.Represents MvPolynomial.C MvPolynomial.X (wirePoly (p.gate line)) out →
      (nsStep p line s).adjointSum MvPolynomial.C MvPolynomial.X D (wirePoly p) =
        s.adjointSum MvPolynomial.C MvPolynomial.X D (wirePoly (p.gate line))
  | ⟨.const c, wires⟩, s, _, _ => by
    have hv : wirePoly (p.gate ⟨.const c, wires⟩) ∘ Wire.castSucc = wirePoly p :=
      funext (wirePoly_gate_castSucc p ⟨.const c, wires⟩)
    rw [s.adjointSum_restrict (wirePoly (p.gate ⟨.const c, wires⟩)), hv, wirePoly_gate_last]
    simp only [nsStep, arithInterpretationWith_const, hconst c, smul_zero, add_zero]
  | ⟨.add, wires⟩, s, _, _ => by
    have hv : wirePoly (p.gate ⟨.add, wires⟩) ∘ Wire.castSucc = wirePoly p :=
      funext (wirePoly_gate_castSucc p ⟨.add, wires⟩)
    rw [s.adjointSum_restrict (wirePoly (p.gate ⟨.add, wires⟩)), hv, wirePoly_gate_last]
    simp only [nsStep, arithInterpretationWith_add, hadd, smul_add]
    rw [State.adjointSum_accumulate, State.adjointSum_accumulate, State.trace_accumulate_castSucc]
    abel
  | ⟨.mul, wires⟩, s, out, h => by
    have hv : wirePoly (p.gate ⟨.mul, wires⟩) ∘ Wire.castSucc = wirePoly p :=
      funext (wirePoly_gate_castSucc p ⟨.mul, wires⟩)
    have hr : s.restrict.Represents MvPolynomial.C MvPolynomial.X (wirePoly p) out :=
      hv ▸ State.represents_restrict h
    rw [s.adjointSum_restrict (wirePoly (p.gate ⟨.mul, wires⟩)), hv, wirePoly_gate_last]
    simp only [arithInterpretationWith_mul, hmul, smul_add]
    by_cases hc0 : wirePoly p (wires 0) ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)
    · rw [nsStep_mul_eq_of_const_left p wires s hc0,
        adjointSum_push_mul_accumulate D p s.restrict out hr]
      rcases hc0 with ⟨a0, ha0⟩
      rw [← ha0, hconst a0, smul_zero, smul_zero, add_zero]
    · by_cases hc1 : wirePoly p (wires 1) ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)
      · rw [nsStep_mul_eq_of_const_right p wires s hc0 hc1,
          adjointSum_push_mul_accumulate D p s.restrict out hr]
        rcases hc1 with ⟨a1, ha1⟩
        rw [← ha1, hconst a1, smul_zero, smul_zero, zero_add]
      · set r₁ := s.restrict.push .mul
          ![s.adjoint (.gate (Fin.last g)), s.restrict.value (wires 1)]
        set r₂ := r₁.accumulate (wires 0) s.restrict.last
        have hstep_eq : nsStep p ⟨.mul, wires⟩ s =
            (r₂.push .mul ![Wire.castSucc (Wire.castSucc (s.adjoint (.gate (Fin.last g)))),
              r₂.value (wires 0)]).accumulate (wires 1) r₂.last := by
          simp only [nsStep, hc0, hc1, ↓reduceIte]
          rfl
        have hr2 : r₂.Represents MvPolynomial.C MvPolynomial.X (wirePoly p) out :=
          State.represents_accumulate (State.represents_push hr _ _) _ _
        rw [hstep_eq, adjointSum_push_mul_accumulate D p r₂ out hr2,
          adjointSum_push_mul_accumulate D p s.restrict out hr]
        have ha : r₂.program.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X
            (Wire.castSucc (Wire.castSucc (s.adjoint (.gate (Fin.last g))))) =
            s.program.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X
              (s.adjoint (.gate (Fin.last g))) :=
          (Program.trace_gate_castSucc _ _ _ _ _).trans (Program.trace_gate_castSucc _ _ _ _ _)
        rw [ha]
        abel_nf

private theorem nonscalarMulCost_gate_add {g₀ : ℕ} (pr : Program (arithSignature K) n g₀)
    (args : Fin 2 → Wire n g₀) :
    (pr.gate ⟨.add, args⟩).nonscalarMulCost = pr.nonscalarMulCost := by
  classical
  rw [Program.nonscalarMulCost_gate]
  have hfalse : ¬ (pr.gate ⟨.add, args⟩).IsNonscalarMulGate (Fin.last g₀) := by
    rw [isNonscalarMulGate_gate_last_iff]
    rintro ⟨hop, -⟩
    cases hop
  simp only [hfalse, ↓reduceIte, add_zero]

private theorem nonscalarMulCost_gate_mul_le {g₀ : ℕ} (pr : Program (arithSignature K) n g₀)
    (args : Fin 2 → Wire n g₀) :
    (pr.gate ⟨.mul, args⟩).nonscalarMulCost ≤ pr.nonscalarMulCost + 1 := by
  classical
  rw [Program.nonscalarMulCost_gate]
  split_ifs <;> omega

private theorem nonscalarMulCost_push_mul_const (p : Program (arithSignature K) n g)
    (st : State K n g m) (out : Fin m → MvPolynomial (Fin n) K)
    (hrep : st.Represents MvPolynomial.C MvPolynomial.X (wirePoly p) out)
    (a0 : Wire n st.size) (w : Wire n g)
    (hc : wirePoly p w ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)) :
    (st.push .mul ![a0, st.value w]).program.nonscalarMulCost = st.program.nonscalarMulCost := by
  classical
  rw [State.push, Program.nonscalarMulCost_gate]
  have hfalse : ¬ (st.program.gate ⟨.mul, ![a0, st.value w]⟩).IsNonscalarMulGate
      (Fin.last st.size) := by
    rw [isNonscalarMulGate_gate_last_iff]
    rintro ⟨hop, -, h1⟩
    have hw : wirePoly st.program (st.value w) = wirePoly p w := congrFun hrep.1 w
    exact h1 (by simpa [Line.mulWire, hw] using hc)
  simp only [hfalse, ↓reduceIte, add_zero]

private theorem nsStep_costs_const_branch (p : Program (arithSignature K) n g)
    (wires : Fin 2 → Wire n g) (s : State K n (g + 1) m)
    (out : Fin m → MvPolynomial (Fin n) K)
    (hr : s.restrict.Represents MvPolynomial.C MvPolynomial.X (wirePoly p) out)
    (wc wt : Wire n g)
    (hc : wirePoly p wc ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)) :
    let st := (s.restrict.push .mul
      ![s.adjoint (.gate (Fin.last g)), s.restrict.value wc]).accumulate wt s.restrict.last
    st.size ≤ s.size + 4 ∧
      st.program.cost ArithOp.mulCost ≤
        s.program.cost ArithOp.mulCost + 2 * (ArithOp.mul : ArithOp K).mulCost ∧
      st.program.nonscalarMulCost ≤ s.program.nonscalarMulCost +
        (letI := Classical.propDecidable;
          if (p.gate ⟨.mul, wires⟩).IsNonscalarMulGate (Fin.last g) then 2 else 0) := by
  refine ⟨by dsimp [State.accumulate, State.push]; omega, ?_, ?_⟩
  · simp [State.accumulate, State.push, Program.cost_gate, ArithOp.mulCost]
  · change ((s.restrict.push .mul _).program.gate ⟨.add, _⟩).nonscalarMulCost ≤ _
    rw [nonscalarMulCost_gate_add, nonscalarMulCost_push_mul_const p s.restrict out hr _ _ hc]
    exact Nat.le_add_right _ _

private theorem nsStep_costs (p : Program (arithSignature K) n g) :
    ∀ (line : Line (arithSignature K) n g) (s : State K n (g + 1) m)
      (out : Fin m → MvPolynomial (Fin n) K),
      s.Represents MvPolynomial.C MvPolynomial.X (wirePoly (p.gate line)) out →
      (nsStep p line s).size ≤ s.size + 4 ∧
        (nsStep p line s).program.cost ArithOp.mulCost ≤
          s.program.cost ArithOp.mulCost + 2 * line.op.mulCost ∧
        (nsStep p line s).program.nonscalarMulCost ≤
          s.program.nonscalarMulCost +
            (letI := Classical.propDecidable;
              if (p.gate line).IsNonscalarMulGate (Fin.last g) then 2 else 0)
  | line, s, out, h => by
    classical
    have hv : wirePoly (p.gate line) ∘ Wire.castSucc = wirePoly p :=
      funext (wirePoly_gate_castSucc p line)
    have hr : s.restrict.Represents MvPolynomial.C MvPolynomial.X (wirePoly p) out :=
      hv ▸ State.represents_restrict h
    rcases line with ⟨op, wires⟩
    cases op with
    | const c =>
      exact ⟨by simp [nsStep, State.restrict], by simp [nsStep, State.restrict],
        by simp [nsStep, State.restrict]⟩
    | add =>
      refine ⟨by dsimp [nsStep, State.restrict, State.accumulate]; omega,
        by simp [nsStep, State.restrict, State.accumulate, Program.cost_gate, ArithOp.mulCost], ?_⟩
      dsimp only [nsStep, State.accumulate, State.restrict]
      rw [nonscalarMulCost_gate_add, nonscalarMulCost_gate_add]
      exact Nat.le_add_right _ _
    | mul =>
      by_cases hc0 : wirePoly p (wires 0) ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)
      · rw [nsStep_mul_eq_of_const_left p wires s hc0]
        exact nsStep_costs_const_branch p wires s out hr (wires 0) (wires 1) hc0
      · by_cases hc1 : wirePoly p (wires 1) ∈
            Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)
        · rw [nsStep_mul_eq_of_const_right p wires s hc0 hc1]
          exact nsStep_costs_const_branch p wires s out hr (wires 1) (wires 0) hc1
        · have hstep_eq : nsStep p ⟨.mul, wires⟩ s =
              let r₁ := s.restrict.push .mul ![s.adjoint (.gate (Fin.last g)),
                s.restrict.value (wires 1)]
              let r₂ := r₁.accumulate (wires 0) s.restrict.last
              let r₃ := r₂.push .mul
                ![Wire.castSucc (Wire.castSucc (s.adjoint (.gate (Fin.last g)))),
                  r₂.value (wires 0)]
              r₃.accumulate (wires 1) r₂.last := by
            simp only [nsStep, hc0, hc1, ↓reduceIte]
          rw [hstep_eq]
          refine ⟨by dsimp [State.accumulate, State.push]; omega,
            by simp [State.accumulate, State.push, Program.cost_gate, ArithOp.mulCost], ?_⟩
          have htrue : (p.gate ⟨.mul, wires⟩).IsNonscalarMulGate (Fin.last g) :=
            (isNonscalarMulGate_gate_last_iff _ _).mpr ⟨rfl, hc0, hc1⟩
          simp only [htrue, ↓reduceIte]
          dsimp only [State.accumulate, State.push, State.restrict]
          rw [nonscalarMulCost_gate_add]
          calc _ ≤ _ + 1 := nonscalarMulCost_gate_mul_le _ _
            _ = _ + 1 := by rw [nonscalarMulCost_gate_add]
            _ ≤ s.program.nonscalarMulCost + 1 + 1 :=
              Nat.add_le_add_right (nonscalarMulCost_gate_mul_le _ _) 1
            _ = s.program.nonscalarMulCost + 2 := rfl

private theorem nsBackward_spec :
    ∀ {g : ℕ} (p : Program (arithSignature K) n g) (s : State K n g m)
      (out : Fin m → MvPolynomial (Fin n) K),
      s.Represents MvPolynomial.C MvPolynomial.X (wirePoly p) out →
      let r := nsBackward p s
      (∀ k, wirePoly r.program (r.kept k) = out k) ∧
        (∀ {M : Type*} [AddCommMonoid M] [Module (MvPolynomial (Fin n) K) M]
          (D : MvPolynomial (Fin n) K → M),
          (∀ a b, D (a + b) = D a + D b) → (∀ a b, D (a * b) = a • D b + b • D a) →
          (∀ c : K, D (C c) = 0) →
          ∑ i : Fin n, wirePoly r.program (r.adjoint (.input i)) • D (X i) =
            s.adjointSum MvPolynomial.C MvPolynomial.X D (wirePoly p)) ∧
        r.size ≤ s.size + 4 * g ∧
        r.program.cost ArithOp.mulCost ≤
          s.program.cost ArithOp.mulCost + 2 * p.cost ArithOp.mulCost ∧
        r.program.nonscalarMulCost ≤ s.program.nonscalarMulCost + 2 * p.nonscalarMulCost
  | 0, .empty, s, out, h => by
    refine ⟨fun k => congrFun h.2 k, fun D _ _ _ => ?_, by simp [nsBackward], by simp [nsBackward],
      by simp [nsBackward]⟩
    simp only [nsBackward, State.adjointSum, ReverseMode.sum_wire_zero]
    rfl
  | g + 1, .gate p line, s, out, h => by
    obtain ⟨hkept, hadj, hsize, hmul, hns⟩ :=
      nsBackward_spec p (nsStep p line s) out (nsStep_represents p line s out h)
    obtain ⟨hc1, hc2, hc3⟩ := nsStep_costs p line s out h
    refine ⟨hkept, fun D hadd hmulD hconst => ?_, ?_, ?_, ?_⟩
    · dsimp only [nsBackward]
      rw [hadj D hadd hmulD hconst, nsStep_adjointSum D hadd hmulD hconst p line s out h]
    · exact hsize.trans (by omega)
    · rw [Program.cost_gate]
      exact hmul.trans (by omega)
    · dsimp only [nsBackward] at hns ⊢
      rw [Program.nonscalarMulCost_gate]
      by_cases hgate : (p.gate line).IsNonscalarMulGate (Fin.last g)
      · simp only [hgate, ↓reduceIte] at hc3 ⊢
        omega
      · simp only [hgate, ↓reduceIte, add_zero] at hc3 ⊢
        omega

private theorem withNonscalarGradient_spec (c : Circuit (arithSignature K) n m) (j : Fin m)
    (seed : K) :
    let gc := c.withNonscalarGradient j seed 0
    gc.size ≤ 5 * c.size + 2 ∧
      gc.nonscalarMulCost ≤ 3 * c.nonscalarMulCost ∧
      gc.program.cost ArithOp.mulCost ≤ 3 * c.program.cost ArithOp.mulCost ∧
      (∀ k, gc.polynomial (Fin.castAdd n k) = c.polynomial k) ∧
      ∀ i : Fin n, gc.polynomial (Fin.natAdd m i) = C seed * pderiv i (c.polynomial j) := by
  classical
  let gc := c.withNonscalarGradient j seed 0
  let s0 := init c j seed 0
  have hrep : s0.Represents MvPolynomial.C MvPolynomial.X (wirePoly c.program) c.polynomial :=
    init_represents c j seed 0
  obtain ⟨hkept, hadj, hsize, hmul, hns⟩ := nsBackward_spec c.program s0 c.polynomial hrep
  have hs0_size : s0.size = c.size + 2 := rfl
  have hs0_mul : s0.program.cost ArithOp.mulCost = c.program.cost ArithOp.mulCost := by
    simp [s0, init, Program.cost_gate, ArithOp.mulCost]
  have hs0_ns : s0.program.nonscalarMulCost = c.nonscalarMulCost := by
    have hconst_ns {g₀ : ℕ} (p : Program (arithSignature K) n g₀) (a : K) :
        (p.gate ⟨.const a, Fin.elim0⟩).nonscalarMulCost = p.nonscalarMulCost := by
      rw [Program.nonscalarMulCost_gate]
      have hfalse : ¬ (p.gate ⟨.const a, Fin.elim0⟩).IsNonscalarMulGate (Fin.last g₀) := by
        rw [isNonscalarMulGate_gate_last_iff]
        rintro ⟨hop, -⟩
        cases hop
      simp only [hfalse, ↓reduceIte, add_zero]
    dsimp only [s0, init, Circuit.nonscalarMulCost]
    rw [hconst_ns, hconst_ns]
  have hs0_adj (i : Fin n) :
      s0.adjointSum MvPolynomial.C MvPolynomial.X (fun P => pderiv i P) (wirePoly c.program) =
        C seed * pderiv i (c.polynomial j) := by
    change (init c j seed 0).adjointSum MvPolynomial.C MvPolynomial.X (fun P => pderiv i P)
        (c.program.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X) =
      (MvPolynomial.C seed : MvPolynomial (Fin n) K) •
        pderiv i (c.eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X j)
    exact init_adjointSum c j seed 0 (map_zero MvPolynomial.C)
  refine ⟨?_, ?_, ?_, fun k => ?_, fun i => ?_⟩
  · simpa [gc, Circuit.withNonscalarGradient, hs0_size] using hsize.trans (by omega)
  · have hns' : gc.nonscalarMulCost ≤ c.nonscalarMulCost + 2 * c.nonscalarMulCost := by
      simpa [gc, Circuit.withNonscalarGradient, Circuit.nonscalarMulCost, hs0_ns] using hns
    change gc.nonscalarMulCost ≤ 3 * c.nonscalarMulCost
    exact hns'.trans (by omega)
  · simpa [gc, Circuit.withNonscalarGradient, hs0_mul] using hmul.trans (by omega)
  · simpa [gc, Circuit.withNonscalarGradient, Fin.append_left, Circuit.polynomial, Circuit.eval,
      wirePoly] using hkept k
  · have hD := hadj (fun P => pderiv i P) (fun a b => map_add _ a b)
      (fun a b => by rw [pderiv_mul]; simp [smul_eq_mul, add_comm, mul_comm])
      (fun a => pderiv_C (R := K) (i := i))
    rw [hs0_adj i] at hD
    have hsum : ∑ r : Fin n, wirePoly (nsBackward c.program s0).program
        ((nsBackward c.program s0).adjoint (.input r)) • pderiv i (X r) =
        wirePoly (nsBackward c.program s0).program
          ((nsBackward c.program s0).adjoint (.input i)) := by
      rw [Finset.sum_eq_single i]
      · simp [pderiv_X]
      · intro r _ hri
        simp [pderiv_X, Ne.symm hri]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum] at hD
    simpa [gc, Circuit.withNonscalarGradient, Fin.append_right, Circuit.polynomial, Circuit.eval,
      wirePoly] using hD

/-- Reverse-mode differentiation preserving nonscalar multiplication cost up to a factor of `3`,
alongside `size ≤ 5 * c.size + 2` and `mulCost ≤ 3 * c.program.cost ArithOp.mulCost`. -/
theorem Circuit.exists_gradient_nonscalarMulCost (c : Circuit (arithSignature K) n m) (j : Fin m) :
    ∃ d : Circuit (arithSignature K) n (n + 1),
      d.size ≤ 5 * c.size + 2 ∧
      d.nonscalarMulCost ≤ 3 * c.nonscalarMulCost ∧
      d.program.cost ArithOp.mulCost ≤ 3 * c.program.cost ArithOp.mulCost ∧
      d.polynomial 0 = c.polynomial j ∧
      ∀ i, d.polynomial i.succ = pderiv i (c.polynomial j) := by
  obtain ⟨hsize, hns, hmul, hkept, hgrad⟩ := withNonscalarGradient_spec c j 1
  let gc := c.withNonscalarGradient j 1 0
  let d : Circuit (arithSignature K) n (n + 1) :=
    gc.comapOutputs (Fin.cases (Fin.castAdd n j) (Fin.natAdd m))
  refine ⟨d, hsize, hns, hmul, hkept j, fun i => ?_⟩
  change gc.polynomial (Fin.natAdd m i) = pderiv i (c.polynomial j)
  simpa using (hgrad i).trans (by simp)

/-- Differentiating a power sum `∑ i, X i ^ (d + 1)` and scaling by `u` with `u * (d + 1) = 1`
produces the power map `(X 0 ^ d, …, X (n - 1) ^ d)` within `3 * c.nonscalarMulCost` nonscalar
multiplications. -/
theorem Circuit.exists_pow_of_psum_nonscalarMulCost {d : ℕ} {u : K} (hu : u * (d + 1) = 1)
    (c : Circuit (arithSignature K) n m) (j : Fin m)
    (hc : c.polynomial j = psum (Fin n) K (d + 1)) :
    ∃ e : Circuit (arithSignature K) n n,
      e.size ≤ 5 * c.size + 2 ∧
      e.nonscalarMulCost ≤ 3 * c.nonscalarMulCost ∧
      e.program.cost ArithOp.mulCost ≤ 3 * c.program.cost ArithOp.mulCost ∧
      ∀ i, e.polynomial i = X i ^ d := by
  obtain ⟨hsize, hns, hmul, -, hgrad⟩ := withNonscalarGradient_spec c j u
  let gc := c.withNonscalarGradient j u 0
  let e : Circuit (arithSignature K) n n := gc.comapOutputs (Fin.natAdd m)
  refine ⟨e, hsize, hns, hmul, fun i => ?_⟩
  change gc.polynomial (Fin.natAdd m i) = X i ^ d
  rw [hgrad i, hc, pderiv_psum_succ, ← mul_assoc, ← map_natCast MvPolynomial.C d,
    ← map_one MvPolynomial.C, ← map_add, ← map_mul, hu, map_one, one_mul]

end NonscalarGradient

section StrassenDegreeBound

variable {K : Type*} [CommRing K] {n g m : ℕ}

/-- The generating set of degree-`1` elements in Strassen's graded subalgebra for program `p`:
`1`, the inputs `X i`, and the polynomials of all nonscalar multiplication gates. -/
private def Program.nonscalarMulSet (p : Program (arithSignature K) n g) :
    Set (MvPolynomial (Fin n) K) :=
  { f | f = 1 ∨ (∃ i : Fin n, f = X i) ∨
    ∃ k : Fin g, p.IsNonscalarMulGate k ∧ f = wirePoly p (.gate k) }

/-- Strassen's graded subalgebra `S_p ⊆ K[X][T]`, generated over `K` in `T`-degree `1` by `1`,
the inputs `X i`, and the nonscalar multiplication gate polynomials of `p`. -/
private noncomputable def Program.graphSubalgebra (p : Program (arithSignature K) n g) :
    Subalgebra K (Polynomial (MvPolynomial (Fin n) K)) :=
  Algebra.adjoin K (Polynomial.monomial 1 '' p.nonscalarMulSet)

private noncomputable def setGraphSubalgebra (G : Set (MvPolynomial (Fin n) K)) :
    Subalgebra K (Polynomial (MvPolynomial (Fin n) K)) :=
  Algebra.adjoin K (Polynomial.monomial 1 '' G)

private noncomputable def setGraphPiece (G : Set (MvPolynomial (Fin n) K)) (t : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) where
  carrier := { f | Polynomial.monomial t f ∈ setGraphSubalgebra G }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change Polynomial.monomial t (a + b) ∈ setGraphSubalgebra G
    rw [map_add (Polynomial.monomial t)]
    exact Subalgebra.add_mem _ ha hb
  smul_mem' a {f} hf := by
    change Polynomial.monomial t (a • f) ∈ setGraphSubalgebra G
    have hsm : Polynomial.monomial t (a • f) = a • Polynomial.monomial t f := by
      ext k
      simp [Polynomial.coeff_monomial]
    rw [hsm]
    exact Subalgebra.smul_mem _ hf a

/-- The `T`-degree-`t` slice of Strassen's graded subalgebra for `p`, as a `K`-submodule of
`MvPolynomial (Fin n) K`. -/
noncomputable def Program.graphPiece (p : Program (arithSignature K) n g) (t : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) :=
  setGraphPiece p.nonscalarMulSet t

private theorem setGraphPiece_mono {G₁ G₂ : Set (MvPolynomial (Fin n) K)} (h : G₁ ⊆ G₂) (t : ℕ) :
    setGraphPiece G₁ t ≤ setGraphPiece G₂ t := fun _ hf =>
  Algebra.adjoin_mono (Set.image_mono h) hf

private theorem one_mem_setGraphPiece_one {G : Set (MvPolynomial (Fin n) K)} (h1 : (1 : _) ∈ G) :
    (1 : MvPolynomial (Fin n) K) ∈ setGraphPiece G 1 :=
  Algebra.subset_adjoin ⟨1, h1, rfl⟩

private theorem mul_mem_setGraphPiece {G : Set (MvPolynomial (Fin n) K)} {a b : ℕ}
    {f g : MvPolynomial (Fin n) K} (hf : f ∈ setGraphPiece G a) (hg : g ∈ setGraphPiece G b) :
    f * g ∈ setGraphPiece G (a + b) := by
  change Polynomial.monomial (a + b) (f * g) ∈ setGraphSubalgebra G
  rw [← Polynomial.monomial_mul_monomial]
  exact Subalgebra.mul_mem _ hf hg

private theorem mem_setGraphPiece_succ {G : Set (MvPolynomial (Fin n) K)} (h1 : (1 : _) ∈ G)
    {t : ℕ} {f : MvPolynomial (Fin n) K} (hf : f ∈ setGraphPiece G t) :
    f ∈ setGraphPiece G (t + 1) := by
  simpa only [mul_one] using mul_mem_setGraphPiece hf (one_mem_setGraphPiece_one h1)

private theorem setGraphPiece_le_add {G : Set (MvPolynomial (Fin n) K)} (h1 : (1 : _) ∈ G)
    {a b : ℕ} (hab : a ≤ b) : setGraphPiece G a ≤ setGraphPiece G b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact fun f hf => mem_setGraphPiece_succ h1 (ih hf)

omit [CommRing K] in
private theorem line_wires_cast {op : ArithOp K} {wires : Fin op.arity → Wire n g}
    {l : Line (arithSignature K) n g} (h : l = ⟨op, wires⟩) (h_op : l.op = op) (a : Fin op.arity) :
    l.wires (Fin.cast (congrArg (arithSignature K).Arity h_op).symm a) = wires a := by
  subst h
  rfl

private theorem trace_gate_mem_graphPiece_one_aux (p : Program (arithSignature K) n g)
    (k : Fin g) (op : ArithOp K) (wires : Fin op.arity → Wire n g)
    (hline : p.lines k = ⟨op, wires⟩)
    (ih : ∀ a, wirePoly p ((p.lines k).wires a) ∈ p.graphPiece 1) :
    wirePoly p (.gate k) ∈ p.graphPiece 1 := by
  have hop_eq : (p.lines k).op = op := congrArg Line.op hline
  have ih_w : ∀ a : Fin op.arity, wirePoly p (wires a) ∈ p.graphPiece 1 := fun a => by
    have ha := ih (Fin.cast (congrArg (arithSignature K).Arity hop_eq).symm a)
    rwa [line_wires_cast hline hop_eq a] at ha
  rw [wirePoly, Program.trace_gate, hline]
  cases op with
  | const a =>
    have h1 : (1 : MvPolynomial (Fin n) K) ∈ p.graphPiece 1 :=
      Algebra.subset_adjoin ⟨1, Or.inl rfl, rfl⟩
    change arithInterpretationWith K MvPolynomial.C (.const a) (fun x => wirePoly p (wires x)) ∈
      p.graphPiece 1
    rw [arithInterpretationWith_const, ← mul_one (C a), ← smul_eq_C_mul]
    exact Submodule.smul_mem _ a h1
  | add =>
    change arithInterpretationWith K MvPolynomial.C .add (fun x => wirePoly p (wires x)) ∈
      p.graphPiece 1
    simpa only [arithInterpretationWith_add] using Submodule.add_mem _ (ih_w 0) (ih_w 1)
  | mul =>
    classical
    have hmw (i : Fin 2) : Line.mulWire (p.lines k) hop_eq i = wires i :=
      (mulWire_congr hline hop_eq rfl i).trans rfl
    change arithInterpretationWith K MvPolynomial.C .mul (fun x => wirePoly p (wires x)) ∈
      p.graphPiece 1
    by_cases hc0 : wirePoly p (Line.mulWire (p.lines k) hop_eq 0) ∈
        Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)
    · rcases hc0 with ⟨a0, ha0⟩
      rw [arithInterpretationWith_mul, ← hmw 0, ← ha0, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ a0 (ih_w 1)
    · by_cases hc1 : wirePoly p (Line.mulWire (p.lines k) hop_eq 1) ∈
          Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)
      · rcases hc1 with ⟨a1, ha1⟩
        rw [arithInterpretationWith_mul, mul_comm, ← hmw 1, ← ha1, ← smul_eq_C_mul]
        exact Submodule.smul_mem _ a1 (ih_w 0)
      · have hns : p.IsNonscalarMulGate k := ⟨hop_eq, hc0, hc1⟩
        have heq_gate : arithInterpretationWith K MvPolynomial.C ArithOp.mul
            (fun a => wirePoly p (wires a)) = wirePoly p (.gate k) := by
          rw [wirePoly, Program.trace_gate, hline]
          rfl
        rw [heq_gate]
        exact Algebra.subset_adjoin ⟨wirePoly p (.gate k), Or.inr (Or.inr ⟨k, hns, rfl⟩), rfl⟩

/-- Every wire of an arithmetic program computes a polynomial in `p.graphPiece 1`. -/
theorem Program.trace_mem_graphPiece_one (p : Program (arithSignature K) n g) (w : Wire n g) :
    p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w ∈ p.graphPiece 1 := by
  change wirePoly p w ∈ p.graphPiece 1
  refine p.wire_induction (P := fun w => wirePoly p w ∈ p.graphPiece 1) (fun i => ?_)
    (fun k ih => ?_) w
  · exact Algebra.subset_adjoin ⟨X i, Or.inr (Or.inl ⟨i, rfl⟩), rfl⟩
  · exact trace_gate_mem_graphPiece_one_aux p k (p.lines k).op (p.lines k).wires rfl ih

/-- Every output polynomial of a circuit `c` lies in `c.program.graphPiece 1`. -/
theorem Circuit.polynomial_mem_graphPiece_one (c : Circuit (arithSignature K) n m) (j : Fin m) :
    c.polynomial j ∈ c.program.graphPiece 1 :=
  c.program.trace_mem_graphPiece_one (c.outputs j)

/-- Multiplying an element of `p.graphPiece a` by an element of `p.graphPiece b` lands in
`p.graphPiece (a + b)`. -/
theorem Program.graphPiece_mul_mem (p : Program (arithSignature K) n g) {a b : ℕ}
    {f h : MvPolynomial (Fin n) K} (hf : f ∈ p.graphPiece a) (hh : h ∈ p.graphPiece b) :
    f * h ∈ p.graphPiece (a + b) :=
  mul_mem_setGraphPiece hf hh

private theorem prod_pow_mem_graphPiece (p : Program (arithSignature K) n g)
    (f : Fin n → MvPolynomial (Fin n) K) (hf : ∀ i, f i ∈ p.graphPiece 1) (β : Fin n → ℕ) :
    (∏ i : Fin n, f i ^ β i) ∈ p.graphPiece (∑ i : Fin n, β i) := by
  suffices hsub : ∀ s : Finset (Fin n),
      (∏ i ∈ s, f i ^ β i) ∈ p.graphPiece (∑ i ∈ s, β i) from hsub Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    change Polynomial.monomial 0 (1 : MvPolynomial (Fin n) K) ∈ p.graphSubalgebra
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hpow : f i ^ β i ∈ p.graphPiece (β i) := by
      induction β i with
      | zero =>
        change Polynomial.monomial 0 (1 : MvPolynomial (Fin n) K) ∈ p.graphSubalgebra
        simp
      | succ k ihk =>
        rw [pow_succ]
        exact mul_mem_setGraphPiece ihk (hf i)
    exact mul_mem_setGraphPiece hpow ih

/-- Every polynomial of total degree at most `t` lies in `p.graphPiece t`. -/
theorem MvPolynomial.restrictTotalDegree_le_graphPiece (p : Program (arithSignature K) n g)
    (t : ℕ) : MvPolynomial.restrictTotalDegree (Fin n) K t ≤ p.graphPiece t := by
  have h1 : (1 : MvPolynomial (Fin n) K) ∈ p.nonscalarMulSet := Or.inl rfl
  have hX (i : Fin n) : X i ∈ p.graphPiece 1 :=
    Algebra.subset_adjoin ⟨X i, Or.inr (Or.inl ⟨i, rfl⟩), rfl⟩
  rw [MvPolynomial.restrictTotalDegree, MvPolynomial.restrictSupport_eq_span, Submodule.span_le,
    Set.image_subset_iff]
  rintro d (hd : (d.sum fun _ e => e) ≤ t)
  have hsum : (d.sum fun _ e => e) = ∑ i : Fin n, d i :=
    Finsupp.sum_fintype d _ (fun _ => rfl)
  have hmon : monomial d (1 : K) = ∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ d i := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  change monomial d (1 : K) ∈ p.graphPiece t
  rw [hmon]
  exact setGraphPiece_le_add h1 (hsum ▸ hd) (prod_pow_mem_graphPiece p X hX d)

end StrassenDegreeBound

section FinrankBounds

variable {K : Type*} {n g m : ℕ}

private theorem coeff_finset_sum {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi]

private theorem mem_setGraphPiece_of_mem_setGraphSubalgebra {K : Type*} [CommRing K]
    {G : Set (MvPolynomial (Fin n) K)}
    {q : Polynomial (MvPolynomial (Fin n) K)} (hq : q ∈ setGraphSubalgebra G) (t : ℕ) :
    q.coeff t ∈ setGraphPiece G t := by
  change Polynomial.monomial t (q.coeff t) ∈ setGraphSubalgebra G
  revert t
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩
    intro t
    by_cases ht : t = 1
    · subst ht
      have hmem : Polynomial.monomial 1 g ∈ setGraphSubalgebra G :=
        Algebra.subset_adjoin ⟨g, hg, rfl⟩
      simpa using hmem
    · have hc : (Polynomial.monomial 1 g).coeff t = 0 := by simp [Ne.symm ht]
      rw [hc, Polynomial.monomial_zero_right]
      exact (setGraphSubalgebra G).zero_mem
  | algebraMap a =>
    intro t
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
        (Polynomial (MvPolynomial (Fin n) K)), Polynomial.algebraMap_eq]
    by_cases ht : t = 0
    · subst ht
      simp only [Polynomial.coeff_C_zero, Polynomial.monomial_zero_left]
      exact (setGraphSubalgebra G).algebraMap_mem a
    · simp [Polynomial.coeff_C_of_ne_zero ht]
  | add p q _ _ ihp ihq =>
    intro t
    rw [Polynomial.coeff_add, map_add (Polynomial.monomial t)]
    exact Subalgebra.add_mem _ (ihp t) (ihq t)
  | mul p q _ _ ihp ihq =>
    intro t
    rw [Polynomial.coeff_mul, map_sum (Polynomial.monomial t)]
    refine Subalgebra.sum_mem _ fun ab hab => ?_
    have hsum : ab.1 + ab.2 = t := Finset.mem_antidiagonal.mp hab
    rw [← hsum, ← Polynomial.monomial_mul_monomial]
    exact Subalgebra.mul_mem _ (ihp ab.1) (ihq ab.2)

private theorem baseSetGraphPiece_le_restrictTotalDegree {K : Type*} [CommRing K] (n t : ℕ) :
    setGraphPiece (insert (1 : MvPolynomial (Fin n) K) (Set.range X)) t ≤
      MvPolynomial.restrictTotalDegree (Fin n) K t := by
  intro f hf
  rw [MvPolynomial.mem_restrictTotalDegree]
  change Polynomial.monomial t f ∈
    setGraphSubalgebra (insert (1 : MvPolynomial (Fin n) K) (Set.range X)) at hf
  suffices h : ∀ q ∈ setGraphSubalgebra (insert (1 : MvPolynomial (Fin n) K) (Set.range X)),
      ∀ r : ℕ, (q.coeff r).totalDegree ≤ r by
    simpa using h _ hf t
  intro q hq
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩
    intro r
    by_cases hr : r = 1
    · subst hr
      rw [Polynomial.coeff_monomial_same]
      rcases hg with rfl | ⟨i, rfl⟩
      · simp
      · total_degree
    · simp [Polynomial.coeff_monomial, hr]
  | algebraMap a =>
    intro r
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
        (Polynomial (MvPolynomial (Fin n) K)), Polynomial.algebraMap_eq]
    by_cases hr : r = 0
    · subst hr
      simp [MvPolynomial.algebraMap_eq]
    · simp [Polynomial.coeff_C_of_ne_zero hr]
  | add p₁ p₂ _ _ ih1 ih2 =>
    intro r
    rw [Polynomial.coeff_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (ih1 r) (ih2 r))
  | mul p₁ p₂ _ _ ih1 ih2 =>
    intro r
    rw [Polynomial.coeff_mul]
    total_degree

private theorem setGraphPiece_base_finrank_le (K : Type*) [Field K] (n t : ℕ) :
    FiniteDimensional K (setGraphPiece (insert (1 : MvPolynomial (Fin n) K) (Set.range X)) t) ∧
      Module.finrank K (setGraphPiece (insert (1 : MvPolynomial (Fin n) K) (Set.range X)) t) ≤
        Nat.choose (t + n) n := by
  have hle := (MvPolynomial.finrank_restrictTotalDegree (Fin n) K t).le
  rw [Fintype.card_fin] at hle
  have hsub := baseSetGraphPiece_le_restrictTotalDegree (K := K) n t
  exact ⟨Submodule.finiteDimensional_of_le hsub,
    (Submodule.finrank_mono hsub).trans hle⟩

private theorem mem_setGraphSubalgebra_insert_iff {K : Type*} [CommRing K]
    {G : Set (MvPolynomial (Fin n) K)}
    (v : MvPolynomial (Fin n) K) (q : Polynomial (MvPolynomial (Fin n) K)) :
    q ∈ setGraphSubalgebra (insert v G) ↔
      ∃ (N : ℕ) (p : Fin (N + 1) → setGraphSubalgebra G),
        q = ∑ j : Fin (N + 1), (p j : Polynomial (MvPolynomial (Fin n) K)) *
          (Polynomial.monomial 1 v) ^ (j : ℕ) := by
  constructor
  · intro hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨g, hg, rfl⟩
      rcases hg with rfl | hg
      · refine ⟨1, ![0, 1], ?_⟩
        simp [Fin.sum_univ_two]
      · refine ⟨0, fun _ => ⟨Polynomial.monomial 1 g, Algebra.subset_adjoin ⟨g, hg, rfl⟩⟩, ?_⟩
        simp
    | algebraMap a =>
      refine ⟨0, fun _ => algebraMap K (setGraphSubalgebra G) a, ?_⟩
      simp
    | add _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨N₁, p₁, rfl⟩
      rcases ih2 with ⟨N₂, p₂, rfl⟩
      refine ⟨max N₁ N₂, fun j =>
        (if hj : (j : ℕ) ≤ N₁ then p₁ ⟨j, Nat.lt_succ_of_le hj⟩ else 0) +
          if hj : (j : ℕ) ≤ N₂ then p₂ ⟨j, Nat.lt_succ_of_le hj⟩ else 0, ?_⟩
      simp only [Subalgebra.coe_add, add_mul, Finset.sum_add_distrib]
      have hpad (N : ℕ) (hN : N ≤ max N₁ N₂) (p : Fin (N + 1) → setGraphSubalgebra G) :
          (∑ j : Fin (N + 1), (p j : Polynomial _) * Polynomial.monomial 1 v ^ (j : ℕ)) =
            ∑ j : Fin (max N₁ N₂ + 1),
              ((if hj : (j : ℕ) ≤ N then p ⟨j, Nat.lt_succ_of_le hj⟩ else 0 :
                  setGraphSubalgebra G) : Polynomial _) *
                Polynomial.monomial 1 v ^ (j : ℕ) := by
        rw [← Finset.sum_subset
          (s₁ := Finset.univ.image (Fin.castLE (Nat.succ_le_succ hN))) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Nat.le_of_lt_succ j.isLt]
        · intro j _ hj
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
          have hnot : ¬ (j : ℕ) ≤ N := fun hle => hj ⟨j, Nat.lt_succ_of_le hle⟩ (Fin.ext rfl)
          simp [hnot]
      congr 1
      · exact hpad N₁ (le_max_left _ _) p₁
      · exact hpad N₂ (le_max_right _ _) p₂
    | mul _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨N₁, p₁, rfl⟩
      rcases ih2 with ⟨N₂, p₂, rfl⟩
      refine ⟨N₁ + N₂, fun k =>
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin (N₁ + 1) × Fin (N₂ + 1) =>
          (ij.1 : ℕ) + (ij.2 : ℕ) = k), p₁ ij.1 * p₂ ij.2, ?_⟩
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      have hrewrite :
          (∑ xy : Fin (N₁ + 1) × Fin (N₂ + 1),
            ((p₁ xy.1 : Polynomial _) * Polynomial.monomial 1 v ^ (xy.1 : ℕ)) *
              ((p₂ xy.2 : Polynomial _) * Polynomial.monomial 1 v ^ (xy.2 : ℕ))) =
          ∑ xy : Fin (N₁ + 1) × Fin (N₂ + 1),
            ((p₁ xy.1 : Polynomial _) * (p₂ xy.2 : Polynomial _)) *
              Polynomial.monomial 1 v ^ ((xy.1 : ℕ) + (xy.2 : ℕ)) := by
        sum_ring [pow_add]
      rw [hrewrite]
      trans ∑ x : Fin (N₁ + N₂ + 1),
          ∑ xy : Fin (N₁ + 1) × Fin (N₂ + 1),
            if (xy.1 : ℕ) + (xy.2 : ℕ) = (x : ℕ) then
              ((p₁ xy.1 : Polynomial _) * (p₂ xy.2 : Polynomial _)) *
                Polynomial.monomial 1 v ^ (x : ℕ)
            else 0
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xy _ => ?_
        have hklt : (xy.1 : ℕ) + (xy.2 : ℕ) < N₁ + N₂ + 1 := by omega
        rw [Finset.sum_eq_single ⟨(xy.1 : ℕ) + (xy.2 : ℕ), hklt⟩]
        · simp
        · intro k _ hk
          have hne : (xy.1 : ℕ) + (xy.2 : ℕ) ≠ k := fun h => hk (Fin.ext h.symm)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only
        push_cast
        rw [Finset.sum_mul, Finset.sum_filter]
  · rintro ⟨N, p, rfl⟩
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ ?_
    · exact Algebra.adjoin_mono (Set.image_mono (Set.subset_insert v G)) (p j).property
    · exact (setGraphSubalgebra (insert v G)).pow_mem
        (Algebra.subset_adjoin ⟨v, Set.mem_insert v G, rfl⟩) _

private abbrev SetGraphSlice {K : Type*} [CommRing K] {n : ℕ}
    (G : Set (MvPolynomial (Fin n) K)) (r : ℕ) :=
  Π j : Fin (r + 1), setGraphPiece G (r - j)

private theorem pow_mem_setGraphPiece_insert {K : Type*} [CommRing K] {n : ℕ}
    {G : Set (MvPolynomial (Fin n) K)} (v : MvPolynomial (Fin n) K) (r : ℕ) :
    v ^ r ∈ setGraphPiece (insert v G) r := by
  induction r with
  | zero =>
    change Polynomial.monomial 0 (1 : MvPolynomial (Fin n) K) ∈ setGraphSubalgebra (insert v G)
    simp
  | succ r ih =>
    rw [pow_succ]
    exact mul_mem_setGraphPiece ih (Algebra.subset_adjoin ⟨v, Set.mem_insert v G, rfl⟩)

private noncomputable def setGraphEvalMap (K : Type*) [Field K] {n : ℕ}
    (G : Set (MvPolynomial (Fin n) K)) (v : MvPolynomial (Fin n) K) (t : ℕ) :
    SetGraphSlice G t →ₗ[K] setGraphPiece (insert v G) t where
  toFun a :=
    ⟨∑ j : Fin (t + 1), (a j : MvPolynomial (Fin n) K) * v ^ (j : ℕ), by
      refine Submodule.sum_mem _ fun j _ => ?_
      have haj : (a j : MvPolynomial (Fin n) K) ∈ setGraphPiece (insert v G) (t - j) :=
        setGraphPiece_mono (Set.subset_insert v G) _ (a j).property
      have hmul := mul_mem_setGraphPiece haj (pow_mem_setGraphPiece_insert v j)
      rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)] at hmul⟩
  map_add' a b := Subtype.ext <| by
    change ∑ j : Fin (t + 1), ↑((a + b) j) * v ^ (j : ℕ) =
      (∑ j : Fin (t + 1), ↑(a j) * v ^ (j : ℕ)) +
        ∑ j : Fin (t + 1), ↑(b j) * v ^ (j : ℕ)
    sum_ring [Pi.add_apply, Submodule.coe_add]
  map_smul' r a := Subtype.ext <| by
    change ∑ j : Fin (t + 1), ↑((r • a) j) * v ^ (j : ℕ) =
      r • ∑ j : Fin (t + 1), ↑(a j) * v ^ (j : ℕ)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, SetLike.val_smul, smul_mul_assoc]

private theorem setGraphEvalMap_surjective (K : Type*) [Field K] {n : ℕ}
    (G : Set (MvPolynomial (Fin n) K)) (v : MvPolynomial (Fin n) K) (t : ℕ) :
    Function.Surjective (setGraphEvalMap K G v t) := by
  rintro ⟨h, hh⟩
  change Polynomial.monomial t h ∈ setGraphSubalgebra (insert v G) at hh
  obtain ⟨N, p, hp⟩ := (mem_setGraphSubalgebra_insert_iff v (Polynomial.monomial t h)).mp hh
  have hcoeff : h = (∑ j : Fin (N + 1), (p j : Polynomial _) *
      (Polynomial.monomial 1 v) ^ (j : ℕ)).coeff t := by
    have hc := congrArg (fun q : Polynomial (MvPolynomial (Fin n) K) => q.coeff t) hp
    simpa using hc
  let a : SetGraphSlice G t := fun j =>
    if hj : (j : ℕ) ≤ N then
      ⟨(p ⟨j, Nat.lt_succ_of_le hj⟩ : Polynomial _).coeff (t - j),
        mem_setGraphPiece_of_mem_setGraphSubalgebra (p _).property _⟩
    else 0
  refine ⟨a, Subtype.ext ?_⟩
  change ∑ j : Fin (t + 1), (a j : MvPolynomial (Fin n) K) * v ^ (j : ℕ) = h
  rw [hcoeff, coeff_finset_sum]
  have hterm (j : Fin (N + 1)) :
      ((p j : Polynomial (MvPolynomial (Fin n) K)) *
          Polynomial.monomial 1 v ^ (j : ℕ)).coeff t =
        if (j : ℕ) ≤ t then (p j : Polynomial _).coeff (t - j) * v ^ (j : ℕ) else 0 := by
    have hpow : Polynomial.monomial 1 v ^ (j : ℕ) =
        Polynomial.C (v ^ (j : ℕ)) * Polynomial.X ^ (j : ℕ) := by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
      induction (j : ℕ) with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, Polynomial.monomial_mul_monomial, pow_succ]
    rw [hpow, ← mul_assoc, Polynomial.coeff_mul_X_pow']
    split_ifs with hjt
    · rw [Polynomial.coeff_mul_C]
    · rfl
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  let f (k : ℕ) : MvPolynomial (Fin n) K :=
    if hkN : k ≤ N then
      (p ⟨k, Nat.lt_succ_of_le hkN⟩ : Polynomial _).coeff (t - k) * v ^ k
    else 0
  have hlhs : (∑ j : Fin (t + 1), (a j : MvPolynomial (Fin n) K) * v ^ (j : ℕ)) =
      ∑ k ∈ Finset.range (max t N + 1), if k ≤ t then f k else 0 := by
    have ha_eq : ∀ j : Fin (t + 1), (a j : MvPolynomial (Fin n) K) * v ^ (j : ℕ) = f j := by
      intro j
      by_cases hjN : (j : ℕ) ≤ N <;> simp [a, f, hjN]
    have h0 : (∑ j : Fin (t + 1), (a j : MvPolynomial (Fin n) K) * v ^ (j : ℕ)) =
        ∑ k ∈ Finset.range (t + 1), f k := by
      rw [Finset.sum_congr rfl fun j _ => ha_eq j, Fin.sum_univ_eq_sum_range f]
    have h_eq : ∑ k ∈ Finset.range (t + 1), f k =
        ∑ k ∈ Finset.range (t + 1), if k ≤ t then f k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      simp [Nat.le_of_lt_succ hk]
    rw [h0, h_eq]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left t N))) ?_
    intro k _ hknot
    simp only [Finset.mem_range, not_lt] at hknot
    simp [show ¬ k ≤ t by omega]
  have hrhs : (∑ j : Fin (N + 1),
        if (j : ℕ) ≤ t then (p j : Polynomial _).coeff (t - j) * v ^ (j : ℕ) else 0) =
      ∑ k ∈ Finset.range (max t N + 1), if k ≤ t then f k else 0 := by
    have hp_eq : ∀ j : Fin (N + 1),
        (if (j : ℕ) ≤ t then (p j : Polynomial _).coeff (t - j) * v ^ (j : ℕ) else 0) =
          if (j : ℕ) ≤ t then f j else 0 := fun j => by
      simp [f, Nat.le_of_lt_succ j.isLt]
    rw [Finset.sum_congr rfl fun j _ => hp_eq j,
      Fin.sum_univ_eq_sum_range (fun k => if k ≤ t then f k else 0)]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right t N))) ?_
    intro k _ hknot
    simp only [Finset.mem_range, not_lt] at hknot
    simp [f, show ¬ k ≤ N by omega]
  rw [hlhs, hrhs]

private noncomputable def setGraphShiftT1 {K : Type*} [CommRing K] {n : ℕ}
    {G : Set (MvPolynomial (Fin n) K)} (h1 : (1 : _) ∈ G) (t : ℕ)
    (b : SetGraphSlice G t) (k : Fin (t + 3)) : setGraphPiece G ((t + 2) - k) :=
  if hk1 : 1 ≤ (k : ℕ) ∧ (k : ℕ) - 1 < t + 1 then
    ⟨(b ⟨k - 1, hk1.2⟩ : MvPolynomial (Fin n) K),
      setGraphPiece_le_add h1 (by dsimp only; omega) (b ⟨k - 1, hk1.2⟩).property⟩
  else 0

private noncomputable def setGraphShiftT2 {K : Type*} [CommRing K] {n : ℕ}
    {G : Set (MvPolynomial (Fin n) K)} {v : MvPolynomial (Fin n) K}
    (hv : v ∈ setGraphPiece G 2) (t : ℕ)
    (b : SetGraphSlice G t) (k : Fin (t + 3)) : setGraphPiece G ((t + 2) - k) :=
  if hk2 : (k : ℕ) < t + 1 then
    ⟨(b ⟨k, hk2⟩ : MvPolynomial (Fin n) K) * v, by
      have := mul_mem_setGraphPiece (b ⟨k, hk2⟩).property hv
      rwa [show t - (k : ℕ) + 2 = (t + 2) - (k : ℕ) by omega] at this⟩
  else 0

private theorem setGraphShiftT1_coe {K : Type*} [CommRing K] {n : ℕ}
    {G : Set (MvPolynomial (Fin n) K)} (h1 : (1 : _) ∈ G) (t : ℕ)
    (b : SetGraphSlice G t) (k : Fin (t + 3)) :
    (setGraphShiftT1 h1 t b k : MvPolynomial (Fin n) K) =
      if hk1 : 1 ≤ (k : ℕ) ∧ (k : ℕ) - 1 < t + 1 then
        (b ⟨k - 1, hk1.2⟩ : MvPolynomial (Fin n) K)
      else 0 := by
  dsimp only [setGraphShiftT1]
  split_ifs <;> rfl

private theorem setGraphShiftT2_coe {K : Type*} [CommRing K] {n : ℕ}
    {G : Set (MvPolynomial (Fin n) K)} {v : MvPolynomial (Fin n) K}
    (hv : v ∈ setGraphPiece G 2) (t : ℕ)
    (b : SetGraphSlice G t) (k : Fin (t + 3)) :
    (setGraphShiftT2 hv t b k : MvPolynomial (Fin n) K) =
      if hk2 : (k : ℕ) < t + 1 then (b ⟨k, hk2⟩ : MvPolynomial (Fin n) K) * v else 0 := by
  dsimp only [setGraphShiftT2]
  split_ifs <;> rfl

private noncomputable def setGraphShiftMap (K : Type*) [Field K] {n : ℕ}
    {G : Set (MvPolynomial (Fin n) K)} (h1 : (1 : _) ∈ G) {v : MvPolynomial (Fin n) K}
    (hv : v ∈ setGraphPiece G 2) (t : ℕ) :
    SetGraphSlice G t →ₗ[K] SetGraphSlice G (t + 2) where
  toFun b k := setGraphShiftT1 h1 t b k - setGraphShiftT2 hv t b k
  map_add' b₁ b₂ := funext fun k => Subtype.ext <| by
    simp only [Pi.add_apply, Submodule.coe_add, Submodule.coe_sub, setGraphShiftT1_coe,
      setGraphShiftT2_coe]
    split_ifs <;> ring
  map_smul' r b := funext fun k => Subtype.ext <| by
    simp only [Pi.smul_apply, SetLike.val_smul, Submodule.coe_sub, RingHom.id_apply,
      setGraphShiftT1_coe, setGraphShiftT2_coe]
    split_ifs <;> simp [smul_sub]

private noncomputable def setGraphShiftPoly {K : Type*} [CommRing K] {n : ℕ}
    {G : Set (MvPolynomial (Fin n) K)} {t : ℕ} (b : SetGraphSlice G t) :
    Polynomial (MvPolynomial (Fin n) K) :=
  ∑ j : Fin (t + 1), Polynomial.C (b j : MvPolynomial (Fin n) K) * Polynomial.X ^ (j : ℕ)

private theorem setGraphShiftPoly_coeff {K : Type*} [CommRing K] {n : ℕ}
    {G : Set (MvPolynomial (Fin n) K)} {t : ℕ} (b : SetGraphSlice G t) (r : ℕ) :
    (setGraphShiftPoly b).coeff r =
      if hr : r < t + 1 then (b ⟨r, hr⟩ : MvPolynomial (Fin n) K) else 0 := by
  simp only [setGraphShiftPoly, coeff_finset_sum, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hr
  · rw [Finset.sum_eq_single ⟨r, hr⟩]
    · simp
    · intro j _ hj
      have hne : r ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · exact fun hmem => absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hne : r ≠ (j : ℕ) := fun h => hr (h ▸ j.isLt)
    simp [hne]

private theorem setGraphShiftPoly_mul_coeff (K : Type*) [Field K] {n : ℕ}
    {G : Set (MvPolynomial (Fin n) K)} (h1 : (1 : _) ∈ G) {v : MvPolynomial (Fin n) K}
    (hv : v ∈ setGraphPiece G 2) (t : ℕ) (b : SetGraphSlice G t) (k : ℕ) :
    (setGraphShiftPoly b * (Polynomial.X - Polynomial.C v)).coeff k =
      if hk : k < t + 3 then
        (setGraphShiftMap K h1 hv t b ⟨k, hk⟩ : MvPolynomial (Fin n) K)
      else 0 := by
  rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
  cases k with
  | zero =>
    simp only [Polynomial.coeff_mul_X_zero, zero_sub, setGraphShiftPoly_coeff, Nat.zero_lt_succ,
      ↓reduceDIte]
    dsimp only [setGraphShiftMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.coe_sub, setGraphShiftT1_coe, setGraphShiftT2_coe]
    simp
  | succ k =>
    rw [Polynomial.coeff_mul_X, setGraphShiftPoly_coeff, setGraphShiftPoly_coeff]
    by_cases hk : k + 1 < t + 3
    · simp only [hk, ↓reduceDIte]
      dsimp only [setGraphShiftMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Submodule.coe_sub, setGraphShiftT1_coe, setGraphShiftT2_coe]
      by_cases hk0 : k < t + 1 <;> by_cases hk1 : k + 1 < t + 1
      · simp [hk0, hk1]
      · simp [hk0, hk1]
      · omega
      · simp [hk0, hk1]
    · have hn0 : ¬ k < t + 1 := by omega
      have hn1 : ¬ k + 1 < t + 1 := by omega
      simp only [hk, hn0, hn1, ↓reduceDIte, sub_zero, zero_mul]

private theorem setGraphShiftMap_spec (K : Type*) [Field K] {n : ℕ}
    {G : Set (MvPolynomial (Fin n) K)} (h1 : (1 : _) ∈ G) {v : MvPolynomial (Fin n) K}
    (hv : v ∈ setGraphPiece G 2) (t : ℕ) :
    LinearMap.range (setGraphShiftMap K h1 hv t) ≤
        LinearMap.ker (setGraphEvalMap K G v (t + 2)) ∧
      Function.Injective (setGraphShiftMap K h1 hv t) := by
  constructor
  · rintro _ ⟨b, rfl⟩
    rw [LinearMap.mem_ker]
    ext1
    simp only [setGraphEvalMap, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero]
    have hev : (setGraphShiftPoly b * (Polynomial.X - Polynomial.C v)).eval v = 0 := by simp
    have hdeg : (setGraphShiftPoly b * (Polynomial.X - Polynomial.C v)).natDegree < t + 3 := by
      by_cases hp0 : setGraphShiftPoly b * (Polynomial.X - Polynomial.C v) = 0
      · simp [hp0]
      · rw [Polynomial.natDegree_lt_iff_degree_lt hp0, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        have hn : ¬ m < t + 3 := by omega
        simp only [setGraphShiftPoly_mul_coeff K h1 hv t b m, hn, ↓reduceDIte]
    rw [← hev, Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [setGraphShiftPoly_mul_coeff K h1 hv t b k, k.isLt, ↓reduceDIte]
  · rw [injective_iff_map_eq_zero]
    intro b hb
    have hzero : setGraphShiftPoly b * (Polynomial.X - Polynomial.C v) = 0 := by
      ext k
      rw [setGraphShiftPoly_mul_coeff K h1 hv t b k]
      split_ifs with hk
      · have hbk : setGraphShiftMap K h1 hv t b ⟨k, hk⟩ = 0 := congrFun hb ⟨k, hk⟩
        simp [hbk]
      · simp
    have hP0 : setGraphShiftPoly b = 0 :=
      (mul_eq_zero.mp hzero).resolve_right (Polynomial.X_sub_C_ne_zero v)
    funext j
    have hc := congrArg (fun p : Polynomial (MvPolynomial (Fin n) K) => p.coeff j) hP0
    simp only [Polynomial.coeff_zero, setGraphShiftPoly_coeff, j.isLt, ↓reduceDIte, Fin.eta] at hc
    exact Subtype.ext (hc.trans Submodule.coe_zero.symm)

private theorem setGraphPiece_insert_finrank_le (K : Type*) [Field K]
    {G : Set (MvPolynomial (Fin n) K)} (h1 : (1 : _) ∈ G) {v : MvPolynomial (Fin n) K}
    (hv : v ∈ setGraphPiece G 2)
    (hG : ∀ t, FiniteDimensional K (setGraphPiece G t)) (t : ℕ) :
    FiniteDimensional K (setGraphPiece (insert v G) t) ∧
      Module.finrank K (setGraphPiece (insert v G) t) ≤
        Module.finrank K (setGraphPiece G t) +
          if t = 0 then 0 else Module.finrank K (setGraphPiece G (t - 1)) := by
  let Φ := setGraphEvalMap K G v t
  have hsurj : Function.Surjective Φ := setGraphEvalMap_surjective K G v t
  have _ (r : ℕ) : FiniteDimensional K (setGraphPiece G r) := hG r
  have _ (r : ℕ) : FiniteDimensional K (SetGraphSlice G r) := Module.Finite.pi
  refine ⟨Module.Finite.of_surjective Φ hsurj, ?_⟩
  have hfin_W (r : ℕ) : Module.finrank K (SetGraphSlice G r) = ∑ j : Fin (r + 1),
      Module.finrank K (setGraphPiece G (r - j)) :=
    Module.finrank_pi_fintype (R := K)
  have hrn : Module.finrank K (setGraphPiece (insert v G) t) + Module.finrank K (LinearMap.ker Φ) =
      Module.finrank K (SetGraphSlice G t) := by
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker Φ)
    have heq1 : Module.finrank K (SetGraphSlice G t ⧸ LinearMap.ker Φ) =
        Module.finrank K (LinearMap.range Φ) :=
      (LinearMap.quotKerEquivRange Φ).finrank_eq
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at heq1
    omega
  cases t with
  | zero =>
    have hW0 : Module.finrank K (SetGraphSlice G 0) = Module.finrank K (setGraphPiece G 0) := by
      simp [hfin_W]
    omega
  | succ t =>
    cases t with
    | zero =>
      have hW1 : Module.finrank K (SetGraphSlice G 1) =
          Module.finrank K (setGraphPiece G 1) + Module.finrank K (setGraphPiece G 0) := by
        rw [hfin_W, Fin.sum_univ_two]
        simp [add_comm]
      simp only [zero_add, one_ne_zero, ↓reduceIte]
      change Module.finrank K (setGraphPiece (insert v G) 1) ≤
        Module.finrank K (setGraphPiece G 1) + Module.finrank K (setGraphPiece G 0)
      change Module.finrank K (setGraphPiece (insert v G) 1) +
        Module.finrank K (LinearMap.ker Φ) = Module.finrank K (SetGraphSlice G 1) at hrn
      omega
    | succ t =>
      obtain ⟨hΨ_ker, hΨ_inj⟩ := setGraphShiftMap_spec K h1 hv t
      have hker : Module.finrank K (SetGraphSlice G t) ≤ Module.finrank K (LinearMap.ker Φ) := by
        calc
          Module.finrank K (SetGraphSlice G t) =
              Module.finrank K (LinearMap.range (setGraphShiftMap K h1 hv t)) :=
            (LinearEquiv.ofInjective _ hΨ_inj).finrank_eq
          _ ≤ Module.finrank K (LinearMap.ker Φ) := Submodule.finrank_mono hΨ_ker
      have hfr_eq {a b : ℕ} (h : a = b) :
          Module.finrank K (setGraphPiece G a) = Module.finrank K (setGraphPiece G b) := by
        subst h
        rfl
      have hWt : Module.finrank K (SetGraphSlice G (t + 2)) =
          Module.finrank K (setGraphPiece G (t + 2)) + Module.finrank K (setGraphPiece G (t + 1)) +
            Module.finrank K (SetGraphSlice G t) := by
        rw [hfin_W (t + 2), Fin.sum_univ_succ, Fin.sum_univ_succ, hfin_W t]
        have h0 : Module.finrank K (setGraphPiece G (t + 2 - ((0 : Fin (t + 3)) : ℕ))) =
            Module.finrank K (setGraphPiece G (t + 2)) := rfl
        have h1' : Module.finrank K (setGraphPiece G (t + 2 - ((Fin.succ 0 : Fin (t + 3)) : ℕ))) =
            Module.finrank K (setGraphPiece G (t + 1)) := hfr_eq (by simp)
        have hsum_eq : ∑ j : Fin (t + 1),
            Module.finrank K (setGraphPiece G (t + 2 - (j.succ.succ : ℕ))) =
            ∑ j : Fin (t + 1), Module.finrank K (setGraphPiece G (t - j)) :=
          Finset.sum_congr rfl fun j _ => hfr_eq (by simp)
        rw [h0, h1', hsum_eq]
        omega
      have hite :
          (if t + 1 + 1 = 0 then 0 else Module.finrank K (setGraphPiece G (t + 1 + 1 - 1))) =
            Module.finrank K (setGraphPiece G (t + 1)) := by
        rw [ite_eq_right (by omega)]
        exact hfr_eq (by omega)
      rw [hite]
      change Module.finrank K (setGraphPiece (insert v G) (t + 2)) ≤
        Module.finrank K (setGraphPiece G (t + 2)) + Module.finrank K (setGraphPiece G (t + 1))
      change Module.finrank K (setGraphPiece (insert v G) (t + 2)) +
        Module.finrank K (LinearMap.ker Φ) = Module.finrank K (SetGraphSlice G (t + 2)) at hrn
      omega

private theorem graphPiece_finite_and_finrank_le (K : Type*) [Field K] :
    ∀ {g : ℕ} (p : Program (arithSignature K) n g) (t : ℕ),
      FiniteDimensional K (p.graphPiece t) ∧
        Module.finrank K (p.graphPiece t) ≤ 2 ^ p.nonscalarMulCost * Nat.choose (t + n) n := by
  intro g p
  induction p with
  | empty =>
    intro t
    have hG : (Program.empty : Program (arithSignature K) n 0).nonscalarMulSet =
        insert (1 : MvPolynomial (Fin n) K) (Set.range X) := by
      ext f
      simp only [Program.nonscalarMulSet, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_range]
      constructor
      · rintro (rfl | ⟨i, rfl⟩ | ⟨k, -⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨i, rfl⟩
        · exact k.elim0
      · rintro (rfl | ⟨i, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
    rw [Program.graphPiece, hG, Program.nonscalarMulCost_empty, pow_zero, one_mul]
    exact setGraphPiece_base_finrank_le K n t
  | @gate g p line ih =>
    intro t
    have hmem_gate (f : MvPolynomial (Fin n) K) :
        f ∈ (p.gate line).nonscalarMulSet ↔
          ((p.gate line).IsNonscalarMulGate (Fin.last g) ∧
            f = wirePoly (p.gate line) (.gate (Fin.last g))) ∨ f ∈ p.nonscalarMulSet := by
      simp only [Program.nonscalarMulSet, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | ⟨i, rfl⟩ | ⟨k, hk, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
        · refine k.lastCases (fun hk => Or.inl ⟨hk, rfl⟩) (fun k hk => ?_) hk
          have heq : wirePoly (p.gate line) (.gate k.castSucc) = wirePoly p (.gate k) :=
            wirePoly_gate_castSucc p line (.gate k)
          exact Or.inr (Or.inr (Or.inr ⟨k,
            (p.isNonscalarMulGate_gate_castSucc line k).mp hk, heq⟩))
      · rintro (⟨hns, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨k, hk, rfl⟩)
        · exact Or.inr (Or.inr ⟨Fin.last g, hns, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
        · have heq : wirePoly p (.gate k) = wirePoly (p.gate line) (.gate k.castSucc) :=
            (wirePoly_gate_castSucc p line (.gate k)).symm
          exact Or.inr (Or.inr ⟨k.castSucc,
            (p.isNonscalarMulGate_gate_castSucc line k).mpr hk, heq⟩)
    by_cases hns : (p.gate line).IsNonscalarMulGate (Fin.last g)
    · have hex := (isNonscalarMulGate_gate_last_iff p line).mp hns
      rcases hex with ⟨hop, -, -⟩
      set v := wirePoly (p.gate line) (.gate (Fin.last g))
      have hv_mul : v = wirePoly p (line.mulWire hop 0) * wirePoly p (line.mulWire hop 1) := by
        dsimp only [v]
        rw [wirePoly_gate_last]
        rcases line with ⟨op, wires⟩
        cases op <;> simp at hop
        rfl
      have hv2 : v ∈ p.graphPiece 2 := by
        rw [hv_mul]
        exact p.graphPiece_mul_mem (p.trace_mem_graphPiece_one _) (p.trace_mem_graphPiece_one _)
      have hG_eq : (p.gate line).nonscalarMulSet = insert v p.nonscalarMulSet := by
        ext f
        simp [hmem_gate, hns, v]
      have h1 : (1 : MvPolynomial (Fin n) K) ∈ p.nonscalarMulSet := Or.inl rfl
      have hstep := setGraphPiece_insert_finrank_le K h1 hv2 (fun r => (ih r).1) t
      rw [Program.graphPiece, hG_eq]
      refine ⟨hstep.1, hstep.2.trans ?_⟩
      have hns_val : (p.gate line).nonscalarMulCost = p.nonscalarMulCost + 1 := by
        rw [Program.nonscalarMulCost_gate]
        simp [hns]
      rw [hns_val, pow_succ']
      cases t with
      | zero =>
        have h0 := (ih 0).2
        simp only [↓reduceIte, add_zero] at h0 ⊢
        calc
          Module.finrank K (p.graphPiece 0) ≤ 2 ^ p.nonscalarMulCost * Nat.choose (0 + n) n := h0
          _ ≤ 2 * (2 ^ p.nonscalarMulCost * Nat.choose (0 + n) n) :=
              Nat.le_mul_of_pos_left _ (by omega)
          _ = 2 * 2 ^ p.nonscalarMulCost * Nat.choose (0 + n) n := (mul_assoc _ _ _).symm
      | succ t =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have ht1 := (ih (t + 1)).2
        have ht0 := (ih t).2
        have hmono : Nat.choose (t + n) n ≤ Nat.choose (t + 1 + n) n :=
          Nat.choose_le_choose n (by omega)
        calc
          Module.finrank K (p.graphPiece (t + 1)) + Module.finrank K (p.graphPiece t)
            ≤ 2 ^ p.nonscalarMulCost * Nat.choose (t + 1 + n) n +
                2 ^ p.nonscalarMulCost * Nat.choose (t + n) n := Nat.add_le_add ht1 ht0
          _ ≤ 2 ^ p.nonscalarMulCost * Nat.choose (t + 1 + n) n +
                2 ^ p.nonscalarMulCost * Nat.choose (t + 1 + n) n :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hmono) _
          _ = 2 * 2 ^ p.nonscalarMulCost * Nat.choose (t + 1 + n) n := by ring
    · have hG_eq : (p.gate line).nonscalarMulSet = p.nonscalarMulSet := by
        ext f
        simp [hmem_gate, hns]
      rw [Program.graphPiece, hG_eq]
      have hns_val : (p.gate line).nonscalarMulCost = p.nonscalarMulCost := by
        rw [Program.nonscalarMulCost_gate]
        simp [hns]
      rw [hns_val]
      exact ih t

/-- Every degree-`t` slice `p.graphPiece t` is finite-dimensional over a field `K`. -/
theorem Program.graphPiece_finiteDimensional [Field K] (p : Program (arithSignature K) n g)
    (t : ℕ) : FiniteDimensional K (p.graphPiece t) :=
  (graphPiece_finite_and_finrank_le K p t).1

/-- **Strassen's subalgebra dimension bound** [Strassen1973]: the degree-`t` slice of the
subalgebra generated by `p`'s nonscalar multiplications has dimension at most
`2 ^ p.nonscalarMulCost * Nat.choose (t + n) n`. -/
theorem Program.graphPiece_finrank_le [Field K] (p : Program (arithSignature K) n g) (t : ℕ) :
    Module.finrank K (p.graphPiece t) ≤ 2 ^ p.nonscalarMulCost * Nat.choose (t + n) n :=
  (graphPiece_finite_and_finrank_le K p t).2

/-- Circuit form of `Program.graphPiece_finrank_le`. -/
theorem Circuit.graphPiece_finrank_le [Field K] (c : Circuit (arithSignature K) n m) (t : ℕ) :
    Module.finrank K (c.program.graphPiece t) ≤ 2 ^ c.nonscalarMulCost * Nat.choose (t + n) n :=
  c.program.graphPiece_finrank_le t

private theorem succ_mul_choose_succ (a : ℕ) :
    ∀ k : ℕ, (k + 1) * Nat.choose (a + 1) (k + 1) = (a + 1) * Nat.choose a k := by
  induction a with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ a ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [Nat.choose_succ_succ (a + 1) (k + 1)]
      calc
        (k + 2) * (Nat.choose (a + 1) (k + 1) + Nat.choose (a + 1) (k + 2))
          = (k + 1) * Nat.choose (a + 1) (k + 1) + Nat.choose (a + 1) (k + 1) +
              (k + 2) * Nat.choose (a + 1) (k + 2) := by ring
        _ = (a + 1) * Nat.choose a k + Nat.choose (a + 1) (k + 1) +
              (a + 1) * Nat.choose a (k + 1) := by rw [h1, h2]
        _ = (a + 1) * (Nat.choose a k + Nat.choose a (k + 1)) + Nat.choose (a + 1) (k + 1) := by
              ring
        _ = (a + 2) * Nat.choose (a + 1) (k + 1) := by
              rw [← Nat.choose_succ_succ a k]
              ring

private theorem mul_choose_add_eq (M n : ℕ) :
    (M + 1) * Nat.choose (M + 1 + n) n = (M + 1 + n) * Nat.choose (M + n) n := by
  have h1 := succ_mul_choose_succ (M + n) M
  have hs1 : Nat.choose (M + 1 + n) n = Nat.choose (M + n + 1) (M + 1) := by
    rw [show M + 1 + n = M + n + 1 by omega,
      ← Nat.choose_symm (by omega : n ≤ M + n + 1), show M + n + 1 - n = M + 1 by omega]
  have hs2 : Nat.choose (M + n) n = Nat.choose (M + n) M := by
    rw [← Nat.choose_symm (by omega : n ≤ M + n), show M + n - n = M by omega]
  rw [hs1, hs2, show M + 1 + n = M + n + 1 by omega]
  exact h1

private theorem binomial_step_ratio (M C n : ℕ) :
    (M + 1) ^ C * Nat.choose (M + C + n) n ≤ (M + C + n) ^ C * Nat.choose (M + n) n := by
  induction C generalizing M with
  | zero => simp
  | succ C ih =>
    have hstep := mul_choose_add_eq M n
    calc
      (M + 1) ^ (C + 1) * Nat.choose (M + (C + 1) + n) n
        = (M + 1) * ((M + 1) ^ C * Nat.choose ((M + 1) + C + n) n) := by
            rw [pow_succ', mul_assoc, show M + (C + 1) + n = (M + 1) + C + n by omega]
      _ ≤ (M + 1) * ((M + 1 + C + n) ^ C * Nat.choose (M + 1 + n) n) := by
            refine Nat.mul_le_mul_left _ ?_
            have := ih (M + 1)
            calc
              (M + 1) ^ C * Nat.choose (M + 1 + C + n) n
                ≤ (M + 2) ^ C * Nat.choose (M + 1 + C + n) n :=
                    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) C)
              _ ≤ (M + 1 + C + n) ^ C * Nat.choose (M + 1 + n) n := by
                    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
      _ = (M + 1 + C + n) ^ C * ((M + 1) * Nat.choose (M + 1 + n) n) := by ring
      _ = (M + 1 + C + n) ^ C * ((M + 1 + n) * Nat.choose (M + n) n) := by rw [hstep]
      _ ≤ (M + (C + 1) + n) ^ C * ((M + (C + 1) + n) * Nat.choose (M + n) n) := by
            have hle : M + 1 + n ≤ M + (C + 1) + n := by omega
            rw [show M + 1 + C + n = M + (C + 1) + n by omega]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)
      _ = (M + (C + 1) + n) ^ (C + 1) * Nat.choose (M + n) n := by
            rw [pow_succ']
            ring

private theorem pow_add_le_pow_add_three_pow {B K C : ℕ} (hC : 1 ≤ C) (hKB : K ≤ B) :
    (B + K) ^ C ≤ B ^ C + 3 ^ C * K * B ^ (C - 1) := by
  induction C with
  | zero => omega
  | succ C ih =>
    cases C with
    | zero =>
      simp
      omega
    | succ C =>
      have ih' := ih (by omega)
      calc
        (B + K) ^ (C + 2) = (B + K) * (B + K) ^ (C + 1) := by rw [pow_succ']
        _ ≤ (B + K) * (B ^ (C + 1) + 3 ^ (C + 1) * K * B ^ C) :=
            Nat.mul_le_mul_left _ ih'
        _ = B ^ (C + 2) + (B ^ (C + 1) + 3 ^ (C + 1) * B ^ (C + 1) +
              3 ^ (C + 1) * K * B ^ C) * K := by
            rw [pow_succ' B (C + 1), pow_succ' B C]
            ring
        _ ≤ B ^ (C + 2) + (3 ^ (C + 1) * B ^ (C + 1) + 3 ^ (C + 1) * B ^ (C + 1) +
              3 ^ (C + 1) * B ^ (C + 1)) * K := by
            refine Nat.add_le_add_left (Nat.mul_le_mul_right K ?_) _
            have h1 : B ^ (C + 1) ≤ 3 ^ (C + 1) * B ^ (C + 1) :=
              Nat.le_mul_of_pos_left _ (by positivity)
            have h2 : 3 ^ (C + 1) * K * B ^ C ≤ 3 ^ (C + 1) * B ^ (C + 1) := by
              rw [mul_assoc, pow_succ' B C]
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hKB)
            omega
        _ = B ^ (C + 2) + 3 ^ (C + 2) * K * B ^ (C + 1) := by
            rw [pow_succ' 3 (C + 1)]
            ring

private theorem le_two_pow_of_choose_ineq {D s C n : ℕ}
    (h : ∀ M : ℕ, D * Nat.choose (M + n) n ≤ 2 ^ s * Nat.choose (M + C + n) n) :
    D ≤ 2 ^ s := by
  by_cases hC0 : C = 0
  · subst hC0
    have h0 := h 0
    simp only [Nat.zero_add, Nat.add_zero] at h0
    exact Nat.le_of_mul_le_mul_right h0 (Nat.choose_pos (le_refl n))
  have hC : 1 ≤ C := Nat.pos_of_ne_zero hC0
  let K := n + C
  let M := 2 ^ s * 3 ^ C * K
  let B := M + 1
  have hM := h M
  have hpos : 0 < Nat.choose (M + n) n := Nat.choose_pos (Nat.le_add_left n M)
  have hpow : D * B ^ C ≤ 2 ^ s * (B + K) ^ C := by
    have h1 : D * B ^ C * Nat.choose (M + n) n ≤ 2 ^ s * (B + K) ^ C * Nat.choose (M + n) n := by
      calc
        D * B ^ C * Nat.choose (M + n) n
          = B ^ C * (D * Nat.choose (M + n) n) := by ring
        _ ≤ B ^ C * (2 ^ s * Nat.choose (M + C + n) n) := Nat.mul_le_mul_left _ hM
        _ = 2 ^ s * (B ^ C * Nat.choose (M + C + n) n) := by ring
        _ ≤ 2 ^ s * ((M + C + n) ^ C * Nat.choose (M + n) n) :=
            Nat.mul_le_mul_left _ (binomial_step_ratio M C n)
        _ ≤ 2 ^ s * ((B + K) ^ C * Nat.choose (M + n) n) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_left (by dsimp [B, K]; omega) C))
        _ = 2 ^ s * (B + K) ^ C * Nat.choose (M + n) n := by ring
    exact Nat.le_of_mul_le_mul_right h1 hpos
  have hKB : K ≤ B := by
    dsimp [B, M, K]
    have h3 : 1 ≤ 2 ^ s * 3 ^ C := Nat.one_le_pow _ _ (by omega) |>.trans
      (Nat.le_mul_of_pos_right _ (by positivity))
    nlinarith
  have hup : 2 ^ s * (B + K) ^ C < (2 ^ s + 1) * B ^ C := by
    have h1 := pow_add_le_pow_add_three_pow hC hKB
    have hlt : 2 ^ s * 3 ^ C * K < B := by dsimp [B, M]; omega
    have hBpos : 0 < B ^ (C - 1) := by positivity
    calc
      2 ^ s * (B + K) ^ C ≤ 2 ^ s * (B ^ C + 3 ^ C * K * B ^ (C - 1)) :=
          Nat.mul_le_mul_left _ h1
      _ = 2 ^ s * B ^ C + (2 ^ s * 3 ^ C * K) * B ^ (C - 1) := by ring
      _ < 2 ^ s * B ^ C + B * B ^ (C - 1) :=
          Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hlt hBpos) _
      _ = 2 ^ s * B ^ C + B ^ C := by
          congr 1
          rw [← pow_succ', Nat.sub_add_cancel hC]
      _ = (2 ^ s + 1) * B ^ C := by ring
  have hlt2 : D * B ^ C < (2 ^ s + 1) * B ^ C := lt_of_le_of_lt hpow hup
  have hDlt : D < 2 ^ s + 1 := Nat.lt_of_mul_lt_mul_right hlt2
  omega

/-- **Strassen's general degree lower bound** [Strassen1973]: if
`p : Fin n → MvPolynomial (Fin n) K` all lie in `c.program.graphPiece 1` and `h` satisfies
`K`-linear independence of `h a * ∏ i, p i ^ β i`, then `D ≤ 2 ^ c.nonscalarMulCost`. -/
theorem Circuit.two_pow_nonscalarMulCost_ge_of_linearIndependent [Field K] {D : ℕ}
    (c : Circuit (arithSignature K) n m) (h : Fin D → MvPolynomial (Fin n) K)
    (p : Fin n → MvPolynomial (Fin n) K) (hp : ∀ i, p i ∈ c.program.graphPiece 1)
    (hli : LinearIndependent K fun x : Fin D × (Fin n → ℕ) =>
      h x.1 * ∏ i : Fin n, p i ^ x.2 i) :
    D ≤ 2 ^ c.nonscalarMulCost := by
  refine le_two_pow_of_choose_ineq (n := n)
    (C := Finset.univ.sup fun a => (h a).totalDegree) fun M => ?_
  let C := Finset.univ.sup fun a => (h a).totalDegree
  let e := (MvPolynomial.boundedExpEquivSym (Fin n) M).symm
  let v (x : Fin D × Sym (Option (Fin n)) M) : c.program.graphPiece (C + M) :=
    ⟨h x.1 * ∏ i : Fin n, p i ^ (e x.2).val i, by
      have hh : h x.1 ∈ c.program.graphPiece C :=
        MvPolynomial.restrictTotalDegree_le_graphPiece c.program C
          ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
            (Finset.le_sup (f := fun a => (h a).totalDegree) (Finset.mem_univ x.1)))
      have hpM : (∏ i : Fin n, p i ^ (e x.2).val i) ∈ c.program.graphPiece M :=
        setGraphPiece_le_add (Or.inl rfl) (e x.2).property
          (prod_pow_mem_graphPiece c.program p hp _)
      exact c.program.graphPiece_mul_mem hh hpM⟩
  have hv_li : LinearIndependent K v := by
    have hcomp := hli.comp (fun x : Fin D × Sym (Option (Fin n)) M =>
        (x.1, (e x.2).val))
      fun x₁ x₂ hx => Prod.ext (Prod.mk.inj hx).1
        (e.injective (Subtype.ext (Prod.mk.inj hx).2))
    exact hcomp.of_comp (c.program.graphPiece (C + M)).subtype
  have _ : FiniteDimensional K (c.program.graphPiece (C + M)) :=
    c.program.graphPiece_finiteDimensional (C + M)
  calc
    D * Nat.choose (M + n) n = Fintype.card (Fin D × Sym (Option (Fin n)) M) := by
        rw [Fintype.card_prod, Fintype.card_fin, MvPolynomial.card_sym_option, Fintype.card_fin]
    _ ≤ Module.finrank K (c.program.graphPiece (C + M)) := hv_li.fintype_card_le_finrank
    _ ≤ 2 ^ c.nonscalarMulCost * Nat.choose (C + M + n) n := c.graphPiece_finrank_le (C + M)
    _ = 2 ^ c.nonscalarMulCost * Nat.choose (M + C + n) n := by rw [Nat.add_comm C M]

end FinrankBounds

section DomainLift

open MvPolynomial

private theorem not_mem_range_C_map {K L : Type*} [CommRing K] [CommRing L] {n : ℕ}
    (φ : K →+* L) (hφ : Function.Injective φ) {f : MvPolynomial (Fin n) K}
    (hf : f ∉ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)) :
    MvPolynomial.map φ f ∉ Set.range (MvPolynomial.C : L → MvPolynomial (Fin n) L) := by
  rintro ⟨b, hb⟩
  apply hf
  refine ⟨f.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro d
  by_cases hd : d = 0
  · subst hd; simp
  · rw [MvPolynomial.coeff_C_of_ne_zero hd]
    have hcoeff : (MvPolynomial.map φ f).coeff d = 0 := by
      rw [← hb, MvPolynomial.coeff_C_of_ne_zero hd]
    rw [MvPolynomial.coeff_map, ← map_zero φ] at hcoeff
    exact (hφ hcoeff).symm

private theorem isNonscalarMulGate_mapOp {K L : Type*} [CommRing K] [CommRing L] {n : ℕ}
    (φ : K →+* L) (hφ : Function.Injective φ) :
    ∀ {g : ℕ} (p : Program (arithSignature K) n g) (k : Fin g),
      p.IsNonscalarMulGate k → (p.mapOp (ArithOp.map φ)).IsNonscalarMulGate k := by
  intro g p
  induction p with
  | empty => intro k; exact k.elim0
  | @gate g p line ih =>
    intro k hk
    change ((p.mapOp (ArithOp.map φ)).gate (line.mapOp (ArithOp.map φ))).IsNonscalarMulGate k
    refine k.lastCases (fun hk => ?_) (fun k hk => ?_) hk
    · rw [isNonscalarMulGate_gate_last_iff] at hk ⊢
      obtain ⟨hop, hw0, hw1⟩ := hk
      have hop' : (line.mapOp (ArithOp.map φ)).op = .mul := by
        rw [Line.mapOp_op, hop]
        rfl
      refine ⟨hop', ?_, ?_⟩
      · have heq : Line.mulWire (line.mapOp (ArithOp.map φ)) hop' 0 = Line.mulWire line hop 0 := by
          dsimp only [Line.mulWire, Line.mapOp]
          exact congrArg line.wires (Fin.ext rfl)
        rw [heq, wirePoly_mapOp]
        exact not_mem_range_C_map φ hφ hw0
      · have heq : Line.mulWire (line.mapOp (ArithOp.map φ)) hop' 1 = Line.mulWire line hop 1 := by
          dsimp only [Line.mulWire, Line.mapOp]
          exact congrArg line.wires (Fin.ext rfl)
        rw [heq, wirePoly_mapOp]
        exact not_mem_range_C_map φ hφ hw1
    · rw [Program.isNonscalarMulGate_gate_castSucc] at hk ⊢
      exact ih k hk

private theorem graphPiece_mapOp_mem {K L : Type*} [CommRing K] [CommRing L] {n g : ℕ}
    (φ : K →+* L) (hφ : Function.Injective φ) (p : Program (arithSignature K) n g)
    {t : ℕ} {f : MvPolynomial (Fin n) K} (hf : f ∈ p.graphPiece t) :
    MvPolynomial.map φ f ∈ (p.mapOp (ArithOp.map φ)).graphPiece t := by
  have hG : MvPolynomial.map φ '' p.nonscalarMulSet ⊆
      (p.mapOp (ArithOp.map φ)).nonscalarMulSet := by
    rintro _ ⟨f', hf', rfl⟩
    simp only [Program.nonscalarMulSet, Set.mem_ofPred_eq] at hf' ⊢
    rcases hf' with rfl | ⟨i, rfl⟩ | ⟨k, hk, rfl⟩
    · exact Or.inl (map_one _)
    · exact Or.inr (Or.inl ⟨i, map_X φ i⟩)
    · exact Or.inr (Or.inr ⟨k, isNonscalarMulGate_mapOp φ hφ p k hk,
        (wirePoly_mapOp φ p _).symm⟩)
  refine setGraphPiece_mono hG t ?_
  let ψ : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) L :=
    { toFun := MvPolynomial.map φ
      map_one' := map_one _
      map_mul' := map_mul _
      map_zero' := map_zero _
      map_add' := map_add _ }
  have hsub : ∀ q ∈ p.graphSubalgebra,
      q.map ψ ∈ setGraphSubalgebra (MvPolynomial.map φ '' p.nonscalarMulSet) := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨v, hv, rfl⟩
      simp only [Polynomial.map_monomial]
      exact Algebra.subset_adjoin ⟨ψ v, ⟨v, hv, rfl⟩, rfl⟩
    | algebraMap a =>
      have hψ : ψ (algebraMap K (MvPolynomial (Fin n) K) a) =
          algebraMap L (MvPolynomial (Fin n) L) (φ a) := by
        simp [ψ, MvPolynomial.algebraMap_eq]
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
          (Polynomial (MvPolynomial (Fin n) K)), Polynomial.algebraMap_eq, Polynomial.map_C,
        hψ, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply L (MvPolynomial (Fin n) L)
          (Polynomial (MvPolynomial (Fin n) L))]
      exact Subalgebra.algebraMap_mem _ (φ a)
    | add p₁ p₂ _ _ ih1 ih2 =>
      rw [Polynomial.map_add]
      exact Subalgebra.add_mem _ ih1 ih2
    | mul p₁ p₂ _ _ ih1 ih2 =>
      rw [Polynomial.map_mul]
      exact Subalgebra.mul_mem _ ih1 ih2
  change Polynomial.monomial t f ∈ p.graphSubalgebra at hf
  change Polynomial.monomial t (MvPolynomial.map φ f) ∈
    setGraphSubalgebra (MvPolynomial.map φ '' p.nonscalarMulSet)
  have hmon : (Polynomial.monomial t f).map ψ = Polynomial.monomial t (MvPolynomial.map φ f) :=
    @Polynomial.map_monomial _ _ _ _ ψ t f
  rw [← hmon]
  exact hsub _ hf

/-- Strassen's degree bound lifted from fields to arbitrary integral domains via the field of
fractions `FractionRing K`: if `D` polynomials `h a` together with products of `n` degree-1
intermediate polynomials `p i` are `K`-linearly independent, then `D ≤ 2 ^ c.nonscalarMulCost`. -/
theorem Circuit.two_pow_nonscalarMulCost_ge_of_linearIndependent_domain
    {K : Type*} [CommRing K] [IsDomain K] {n m D : ℕ}
    (c : Circuit (arithSignature K) n m) (h : Fin D → MvPolynomial (Fin n) K)
    (p : Fin n → MvPolynomial (Fin n) K) (hp : ∀ i, p i ∈ c.program.graphPiece 1)
    (hli : LinearIndependent K fun x : Fin D × (Fin n → ℕ) =>
      h x.1 * ∏ i : Fin n, p i ^ x.2 i) :
    D ≤ 2 ^ c.nonscalarMulCost := by
  let F := FractionRing K
  let φ : K →+* F := algebraMap K F
  have hφ : Function.Injective φ := IsFractionRing.injective K F
  let cF : Circuit (arithSignature F) n m := c.mapOp (ArithOp.map φ)
  have hpF : ∀ i, MvPolynomial.map φ (p i) ∈ cF.program.graphPiece 1 := fun i =>
    graphPiece_mapOp_mem φ hφ c.program (hp i)
  have hliF : LinearIndependent F fun x : Fin D × (Fin n → ℕ) =>
      MvPolynomial.map φ (h x.1) * ∏ i : Fin n, MvPolynomial.map φ (p i) ^ x.2 i := by
    rw [linearIndependent_iff']
    intro s g hg x hx
    choose num den hden hfrac using fun y : s => IsFractionRing.div_surjective K (g y.val)
    let denF (y : Fin D × (Fin n → ℕ)) : K := if hy : y ∈ s then den ⟨y, hy⟩ else 1
    let numF (y : Fin D × (Fin n → ℕ)) : K := if hy : y ∈ s then num ⟨y, hy⟩ else 0
    have hden_ne : ∀ y ∈ s, denF y ≠ 0 := fun y hy => by
      simp only [denF, hy, ↓reduceDIte]
      exact mem_nonZeroDivisors_iff_ne_zero.mp (hden ⟨y, hy⟩)
    have hg_eq : ∀ y ∈ s, φ (numF y) / φ (denF y) = g y := fun y hy => by
      simp only [numF, denF, hy, ↓reduceDIte]
      exact hfrac ⟨y, hy⟩
    let d : K := ∏ y ∈ s, denF y
    let coeff (y : Fin D × (Fin n → ℕ)) : K := numF y * ∏ z ∈ s.erase y, denF z
    have hcoeff_F : ∀ y ∈ s, φ (coeff y) = g y * φ d := fun y hy => by
      have hmul : d = denF y * ∏ z ∈ s.erase y, denF z := (Finset.mul_prod_erase s denF hy).symm
      have hdenF_ne : φ (denF y) ≠ 0 := (map_ne_zero_iff φ hφ).mpr (hden_ne y hy)
      dsimp only [coeff]
      rw [← hg_eq y hy, hmul, map_mul, map_mul, ← mul_assoc, div_mul_cancel₀ _ hdenF_ne]
    have hscaled : ∑ y ∈ s, coeff y • (h y.1 * ∏ i : Fin n, p i ^ y.2 i) = 0 := by
      apply MvPolynomial.map_injective φ hφ
      rw [map_zero, map_sum]
      calc
        ∑ y ∈ s, MvPolynomial.map φ (coeff y • (h y.1 * ∏ i : Fin n, p i ^ y.2 i))
          = ∑ y ∈ s, φ (coeff y) •
              (MvPolynomial.map φ (h y.1) * ∏ i : Fin n, MvPolynomial.map φ (p i) ^ y.2 i) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow]
        _ = ∑ y ∈ s, (g y * φ d) •
              (MvPolynomial.map φ (h y.1) * ∏ i : Fin n, MvPolynomial.map φ (p i) ^ y.2 i) := by
            refine Finset.sum_congr rfl fun y hy => ?_
            rw [hcoeff_F y hy]
        _ = φ d • ∑ y ∈ s, g y •
              (MvPolynomial.map φ (h y.1) * ∏ i : Fin n, MvPolynomial.map φ (p i) ^ y.2 i) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [mul_comm (g y) (φ d), smul_smul]
        _ = 0 := by rw [hg, smul_zero]
    have hcx : coeff x = 0 := (linearIndependent_iff'.mp hli) s coeff hscaled x hx
    have hprod_ne : (∏ z ∈ s.erase x, denF z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun z hz => hden_ne z (Finset.mem_of_mem_erase hz)
    have hnum_zero : numF x = 0 := (mul_eq_zero.mp hcx).resolve_right hprod_ne
    rw [← hg_eq x hx, hnum_zero, map_zero, zero_div]
  have hleF : D ≤ 2 ^ cF.nonscalarMulCost :=
    cF.two_pow_nonscalarMulCost_ge_of_linearIndependent (fun a => MvPolynomial.map φ (h a))
      (fun i => MvPolynomial.map φ (p i)) hpF hliF
  exact hleF.trans (Nat.pow_le_pow_right (by omega) (c.nonscalarMulCost_mapOp_le φ))

end DomainLift

section SmoothFiberBound

open MvPolynomial

private theorem homogeneousComponent_one_eq_sum_pderiv {K : Type*} [CommRing K] {n : ℕ}
    (g : MvPolynomial (Fin n) K) :
    homogeneousComponent 1 g = ∑ j : Fin n, C ((pderiv j g).coeff 0) * X j := by
  ext d
  rw [coeff_homogeneousComponent, coeff_sum]
  have hterm (j : Fin n) : (C ((pderiv j g).coeff 0) * X j).coeff d =
      if Finsupp.single j 1 = d then g.coeff d else 0 := by
    rw [X, C_mul_monomial, mul_one, coeff_monomial, coeff_pderiv]
    by_cases hj : Finsupp.single j 1 = d
    · subst d; simp
    · simp [hj, Ne.symm hj]
  simp_rw [hterm]
  by_cases hd : d.degree = 1
  · simp only [hd, ↓reduceIte]
    have hsum : ∑ i : Fin n, d i = 1 :=
      (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm.trans hd
    obtain ⟨j, hj⟩ : ∃ j : Fin n, Finsupp.single j 1 = d := by
      have hne : ∃ j : Fin n, d j ≠ 0 := by
        by_contra hall
        push Not at hall
        simp [hall] at hsum
      obtain ⟨j, hj⟩ := hne
      have hle : d j ≤ 1 :=
        hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hj1 : d j = 1 := by omega
      refine ⟨j, Finsupp.ext fun i => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [hj1]
      · have h2 : d i + d j ≤ 1 := hsum ▸ Finset.add_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i) (Finset.mem_univ j) hij
        simp [hij]; omega
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hij
      have : Finsupp.single i 1 ≠ d := fun h =>
        hij ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp (h.trans hj.symm))
      simp [this]
    · exact fun h => absurd (Finset.mem_univ j) h
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have : Finsupp.single j 1 ≠ d := fun h => hd (by rw [← h]; simp)
    simp [this]

private theorem homogeneousComponent_one_shift {K : Type*} [CommRing K] {n : ℕ}
    (x : Fin n → K) (f : MvPolynomial (Fin n) K) :
    homogeneousComponent 1 (MvPolynomial.shift x f) =
      ∑ j : Fin n, C ((pderiv j f).eval x) * X j := by
  rw [homogeneousComponent_one_eq_sum_pderiv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.pderiv_shift, MvPolynomial.coeff_zero_shift]

private theorem homogeneousComponent_pow_lower {K : Type*} [CommRing K] {n : ℕ}
    (q : Fin n → MvPolynomial (Fin n) K) (hq0 : ∀ i, homogeneousComponent 0 (q i) = 0) :
    ∀ (s : Finset (Fin n)) (β : Fin n → ℕ) (t : ℕ),
      (t < ∑ i ∈ s, β i → homogeneousComponent t (∏ i ∈ s, q i ^ β i) = 0) ∧
      (t = ∑ i ∈ s, β i →
        homogeneousComponent t (∏ i ∈ s, q i ^ β i) =
          ∏ i ∈ s, (homogeneousComponent 1 (q i)) ^ β i) := by
  have hmul_step (a b : MvPolynomial (Fin n) K) (d₁ d₂ : ℕ) (A B : MvPolynomial (Fin n) K)
      (ha_lt : ∀ u < d₁, homogeneousComponent u a = 0) (ha_eq : homogeneousComponent d₁ a = A)
      (hb_lt : ∀ w < d₂, homogeneousComponent w b = 0) (hb_eq : homogeneousComponent d₂ b = B)
      (t : ℕ) :
      (t < d₁ + d₂ → homogeneousComponent t (a * b) = 0) ∧
      (t = d₁ + d₂ → homogeneousComponent t (a * b) = A * B) := by
    constructor
    · intro hlt
      rw [MvPolynomial.homogeneousComponent_mul_eq_sum]
      refine Finset.sum_eq_zero fun uw huw => ?_
      have huw' : uw.1 + uw.2 = t := Finset.mem_antidiagonal.mp huw
      by_cases hu : uw.1 < d₁
      · rw [ha_lt _ hu, zero_mul]
      · have hw : uw.2 < d₂ := by omega
        rw [hb_lt _ hw, mul_zero]
    · rintro rfl
      rw [MvPolynomial.homogeneousComponent_mul_eq_sum, Finset.sum_eq_single (d₁, d₂)]
      · rw [ha_eq, hb_eq]
      · intro uw huw hne
        have huw' : uw.1 + uw.2 = d₁ + d₂ := Finset.mem_antidiagonal.mp huw
        by_cases hu : uw.1 < d₁
        · rw [ha_lt _ hu, zero_mul]
        · have hw : uw.2 < d₂ := by
            rcases lt_or_eq_of_le (Nat.le_of_not_lt hu) with hgt | heq
            · omega
            · exact False.elim (hne (Prod.ext heq.symm (by omega)))
          rw [hb_lt _ hw, mul_zero]
      · intro hmem
        exact absurd ((Finset.mem_antidiagonal (n := d₁ + d₂) (a := (d₁, d₂))).mpr rfl) hmem
  have hpow (i : Fin n) (k t : ℕ) :
      (t < k → homogeneousComponent t (q i ^ k) = 0) ∧
      (t = k → homogeneousComponent t (q i ^ k) = (homogeneousComponent 1 (q i)) ^ k) := by
    induction k generalizing t with
    | zero =>
      constructor
      · intro h; omega
      · rintro rfl; simp [homogeneousComponent_zero]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact hmul_step (q i ^ k) (q i) k 1 ((homogeneousComponent 1 (q i)) ^ k)
        (homogeneousComponent 1 (q i)) (fun u hu => (ih u).1 hu) ((ih k).2 rfl)
        (fun w hw => by rw [show w = 0 by omega, hq0]) rfl t
  intro s β t
  induction s using Finset.induction generalizing t with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    constructor
    · intro h; omega
    · rintro rfl; simp [homogeneousComponent_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact hmul_step (q i ^ β i) (∏ j ∈ s, q j ^ β j) (β i) (∑ j ∈ s, β j)
      ((homogeneousComponent 1 (q i)) ^ β i) (∏ j ∈ s, (homogeneousComponent 1 (q j)) ^ β j)
      (fun u hu => (hpow i (β i) u).1 hu) ((hpow i (β i) (β i)).2 rfl)
      (fun w hw => (ih w).1 hw) ((ih _).2 rfl) t

private theorem homogeneousComponent_aeval_lower {K : Type*} [CommRing K] {n : ℕ}
    (q : Fin n → MvPolynomial (Fin n) K) (hq0 : ∀ i, homogeneousComponent 0 (q i) = 0)
    (Q : MvPolynomial (Fin n) K) (k : ℕ) (hk : ∀ d ∈ Q.support, k ≤ d.degree) :
    (∀ t < k, homogeneousComponent t (aeval q Q) = 0) ∧
    homogeneousComponent k (aeval q Q) =
      aeval (fun i => homogeneousComponent 1 (q i)) (homogeneousComponent k Q) := by
  have hQ_eq : Q = ∑ d ∈ Q.support, C (Q.coeff d) * ∏ i : Fin n, X i ^ d i := by
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have h_aeval (g : Fin n → MvPolynomial (Fin n) K) :
      aeval g Q = ∑ d ∈ Q.support, C (Q.coeff d) * ∏ i : Fin n, g i ^ d i := by
    conv_lhs => rw [hQ_eq]
    simp only [map_sum, map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_prod, map_pow, aeval_X]
  constructor
  · intro t ht
    rw [h_aeval q, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [homogeneousComponent_C_mul]
    have hlt : t < ∑ i : Fin n, d i := by
      have hdeg := hk d hd
      have hsum_deg : d.degree = ∑ i : Fin n, d i :=
        Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)
      omega
    rw [(homogeneousComponent_pow_lower q hq0 Finset.univ d t).1 hlt, mul_zero]
  · rw [h_aeval q, map_sum]
    have hcompK : homogeneousComponent k Q =
        ∑ d ∈ Q.support with d.degree = k, C (Q.coeff d) * ∏ i : Fin n, X i ^ d i := by
      rw [homogeneousComponent_apply]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [hcompK, map_sum]
    simp only [map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_prod, map_pow, aeval_X]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [homogeneousComponent_C_mul]
    have hsum_deg : d.degree = ∑ i : Fin n, d i :=
      Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)
    by_cases hdk : d.degree = k
    · simp only [hdk, ↓reduceIte]
      congr 1
      exact (homogeneousComponent_pow_lower q hq0 Finset.univ d k).2 (hsum_deg ▸ hdk.symm)
    · have hlt : k < ∑ i : Fin n, d i := by
        have := hk d hd
        omega
      simp only [hdk, ↓reduceIte, (homogeneousComponent_pow_lower q hq0 Finset.univ d k).1 hlt,
        mul_zero]

private theorem aeval_linear_eq_zero_imp {K : Type*} [Field K] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) K) (hJ : J.det ≠ 0) {g : MvPolynomial (Fin n) K}
    (hg : aeval (fun i => ∑ j : Fin n, C (J i j) * X j) g = 0) : g = 0 := by
  let L : Fin n → MvPolynomial (Fin n) K := fun j => ∑ r : Fin n, C (J⁻¹ j r) * X r
  have hinv := Matrix.mul_nonsing_inv J (IsUnit.mk0 _ hJ)
  have hcomp_L (i : Fin n) : aeval L (∑ j : Fin n, C (J i j) * X j) = X i := by
    have hswap : aeval L (∑ j : Fin n, C (J i j) * X j) =
        ∑ r : Fin n, C (∑ j : Fin n, J i j * J⁻¹ j r) * X r := by
      sum_ring [map_sum, map_mul, aeval_C, MvPolynomial.algebraMap_eq, aeval_X, L]
    have hid (r : Fin n) : ∑ j : Fin n, J i j * J⁻¹ j r = if i = r then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinv i) r
    rw [hswap]
    simp [hid]
  have h0 := congrArg (aeval L) hg
  rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h0
  simpa [Function.comp_def, hcomp_L, MvPolynomial.aeval_X_left_apply] using h0

/-- Multivariate Lagrange indicator polynomial equal to `1` at `pts b` and `0` at `pts a` for
all `a ≠ b`. -/
private noncomputable def lagrangeSeparator {K : Type*} [Field K] {n D : ℕ}
    (pts : Fin D → Fin n → K) (hpts : Function.Injective pts) (b : Fin D) :
    MvPolynomial (Fin n) K :=
  ∏ a ∈ (Finset.univ.erase b).attach,
    let i := Classical.choose (Function.ne_iff.mp (hpts.ne (Finset.ne_of_mem_erase a.property)))
    C ((pts b i - pts a.val i)⁻¹) * (X i - C (pts a.val i))

/-- Evaluation of `lagrangeSeparator pts hpts b` at `pts a` equals `if a = b then 1 else 0`. -/
private theorem lagrangeSeparator_eval {K : Type*} [Field K] {n D : ℕ}
    (pts : Fin D → Fin n → K) (hpts : Function.Injective pts) (a b : Fin D) :
    MvPolynomial.eval (pts a) (lagrangeSeparator pts hpts b) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, lagrangeSeparator, map_prod]
    refine Finset.prod_eq_one fun u _ => ?_
    set i := Classical.choose (Function.ne_iff.mp (hpts.ne (Finset.ne_of_mem_erase u.property)))
    have hne : pts a i ≠ pts u.val i :=
      Ne.symm (Classical.choose_spec (Function.ne_iff.mp (hpts.ne (Finset.ne_of_mem_erase
          u.property))))
    simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hne)
  · simp only [hab, ↓reduceIte, lagrangeSeparator, map_prod]
    refine Finset.prod_eq_zero
      (Finset.mem_attach _ ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩⟩) ?_
    simp [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- Explicit smooth-fibre linear independence: if `pts a` (`a < D`) are distinct points in a
common fibre `p(pts a) = val` where each Jacobian `J_p(pts a)` is invertible, then Lagrange
separators multiplied by products `∏ p_i ^ β_i` are `K`-linearly independent. -/
private theorem smoothFiber_linearIndependent {K : Type*} [Field K] {n D : ℕ}
    (p : Fin n → MvPolynomial (Fin n) K) (pts : Fin D → Fin n → K)
    (hpts : Function.Injective pts) (val : Fin n → K)
    (hp_val : ∀ a i, MvPolynomial.eval (pts a) (p i) = val i)
    (hjac : ∀ a, Matrix.det (fun i j => MvPolynomial.eval (pts a) (pderiv j (p i))) ≠ 0) :
    LinearIndependent K fun x : Fin D × (Fin n → ℕ) =>
      lagrangeSeparator pts hpts x.1 * ∏ i : Fin n, p i ^ x.2 i := by
  set h := lagrangeSeparator pts hpts
  rw [linearIndependent_iff']
  intro s coeff hg
  by_contra hne_all
  push Not at hne_all
  obtain ⟨x₀, hx₀s, hx₀ne⟩ := hne_all
  let toFinsupp (β : Fin n → ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm β
  let P (a : Fin D) : MvPolynomial (Fin n) K :=
    ∑ x ∈ s with x.1 = a, monomial (toFinsupp x.2) (coeff x)
  let Q (a : Fin D) : MvPolynomial (Fin n) K := MvPolynomial.shift val (P a)
  have hQ_ne : Q x₀.1 ≠ 0 := by
    intro h0
    have hP0 : P x₀.1 = 0 :=
      MvPolynomial.shift_injective Function.injective_id val (h0.trans (map_zero _).symm)
    have hc0 := congrArg (fun f : MvPolynomial (Fin n) K => f.coeff (toFinsupp x₀.2)) hP0
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single x₀] at hc0
    · simp [hx₀ne] at hc0
    · intro y hy hne_yx
      have hne_exp : toFinsupp y.2 ≠ toFinsupp x₀.2 := fun he =>
        hne_yx (Prod.ext (Finset.mem_filter.mp hy).2 (Finsupp.equivFunOnFinite.symm.injective he))
      simp [MvPolynomial.coeff_monomial, hne_exp.symm]
    · intro hmem; simp [hx₀s] at hmem
  let degs : Finset ℕ := Finset.univ.biUnion fun a : Fin D => (Q a).support.image Finsupp.degree
  have hdegs_ne : degs.Nonempty := by
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
    exact ⟨d.degree,
      Finset.mem_biUnion.mpr ⟨x₀.1, Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩⟩
  let k_min := degs.min' hdegs_ne
  obtain ⟨a₀, -, ha₀_mem⟩ := Finset.mem_biUnion.mp (Finset.min'_mem degs hdegs_ne)
  obtain ⟨d₀, hd₀_supp, hd₀_deg⟩ := Finset.mem_image.mp ha₀_mem
  have hk_le : ∀ a : Fin D, ∀ d ∈ (Q a).support, k_min ≤ d.degree := fun a d hd =>
    Finset.min'_le degs d.degree
      (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩)
  let q (i : Fin n) : MvPolynomial (Fin n) K := p i - C (val i)
  have hrel : ∑ a : Fin D, h a * aeval q (Q a) = 0 := by
    have ha_eq (a : Fin D) : h a * aeval q (Q a) =
        ∑ x ∈ s with x.1 = a, coeff x • (h x.1 * ∏ i : Fin n, p i ^ x.2 i) := by
      have haev : aeval q (Q a) = aeval p (P a) := by
        dsimp only [Q, MvPolynomial.shift]
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        congr 2; funext i; simp [q]
      rw [haev, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), (Finset.mem_filter.mp hx).2,
        Algebra.smul_def, MvPolynomial.algebraMap_eq]
      change h a * (C (coeff x) * ∏ i : Fin n, p i ^ x.2 i) =
        C (coeff x) * (h a * ∏ i : Fin n, p i ^ x.2 i)
      ring
    simpa [ha_eq, ← Finset.sum_fiberwise s Prod.fst] using hg
  let τ := MvPolynomial.shift (R := K) (A := K) (pts a₀)
  have hrel_τ : ∑ a : Fin D, τ (h a) * aeval (fun i => τ (q i)) (Q a) = 0 := by
    have h0 := congrArg τ hrel
    rw [map_zero, map_sum] at h0
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h0
    rw [map_mul]; congr 1
    exact ((AlgHom.comp_apply τ (aeval q) (Q a)).symm.trans
      (by rw [MvPolynomial.comp_aeval])).symm
  have hq_zero (i : Fin n) : homogeneousComponent 0 (τ (q i)) = 0 := by
    rw [homogeneousComponent_zero, MvPolynomial.coeff_zero_shift]
    simp [q, hp_val a₀ i]
  have hq_one (i : Fin n) : homogeneousComponent 1 (τ (q i)) =
      ∑ j : Fin n, C ((pderiv j (p i)).eval (pts a₀)) * X j := by
    dsimp only [q, τ]
    rw [map_sub, map_sub, homogeneousComponent_one_shift, homogeneousComponent_one_shift]
    simp
  have hhom_k := congrArg (homogeneousComponent k_min) hrel_τ
  rw [map_zero, map_sum] at hhom_k
  have hterm (a : Fin D) : homogeneousComponent k_min (τ (h a) * aeval (fun i => τ (q i)) (Q a)) =
      MvPolynomial.eval (pts a₀) (h a) •
        aeval (fun i => homogeneousComponent 1 (τ (q i))) (homogeneousComponent k_min (Q a)) := by
    have hlow := homogeneousComponent_aeval_lower (fun i => τ (q i)) hq_zero (Q a) k_min (hk_le a)
    rw [Cslib.ForMathlib.MvPolynomial.homogeneousComponent_mul hlow.1 (τ (h a)),
      MvPolynomial.coeff_zero_shift,
      hlow.2]
  simp_rw [hterm, h, lagrangeSeparator_eval] at hhom_k
  rw [Finset.sum_eq_single a₀] at hhom_k
  · simp only [↓reduceIte, one_smul] at hhom_k
    have hQ0 : homogeneousComponent k_min (Q a₀) = 0 := by
      refine aeval_linear_eq_zero_imp
        (Matrix.of fun i j => MvPolynomial.eval (pts a₀) (pderiv j (p i))) (hjac a₀) ?_
      simpa [hq_one] using hhom_k
    have hc_d0 := congrArg (fun f : MvPolynomial (Fin n) K => f.coeff d₀) hQ0
    simp only [AddMonoidAlgebra.coeff_zero, coeff_homogeneousComponent, hd₀_deg, k_min,
      ↓reduceIte] at hc_d0
    exact (MvPolynomial.mem_support_iff.mp hd₀_supp) hc_d0
  · intro a _ ha; simp [Ne.symm ha]
  · exact fun hmem => absurd (Finset.mem_univ a₀) hmem

/-- **Smooth-fibre geometric Bézout degree bound** [Strassen1973]: if a circuit `c` over a
field `K` computes `n` degree-1 intermediate polynomials `p : Fin n → MvPolynomial (Fin n) K` and
`pts : Fin D → Fin n → K` are `D` distinct points in a common fibre `p(pts a) = val` at which the
Jacobian matrix `(∂p_i / ∂X_j)(pts a)` is nonsingular, then `D ≤ 2 ^ c.nonscalarMulCost`. -/
theorem Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost {K : Type*} [Field K] {n m D : ℕ}
    (c : Circuit (arithSignature K) n m) (p : Fin n → MvPolynomial (Fin n) K)
    (hp : ∀ i, p i ∈ c.program.graphPiece 1)
    (pts : Fin D → Fin n → K) (hpts : Function.Injective pts) (val : Fin n → K)
    (hp_val : ∀ a i, MvPolynomial.eval (pts a) (p i) = val i)
    (hjac : ∀ a, Matrix.det (fun i j => MvPolynomial.eval (pts a) (pderiv j (p i))) ≠ 0) :
    D ≤ 2 ^ c.nonscalarMulCost :=
  c.two_pow_nonscalarMulCost_ge_of_linearIndependent (lagrangeSeparator pts hpts) p hp
    (smoothFiber_linearIndependent p pts hpts val hp_val hjac)

/-- Smooth-fibre geometric degree bound specialized to `n` circuit outputs `c.polynomial ∘ f`. -/
theorem Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost_outputs {K : Type*} [Field K]
    {n m D : ℕ} (c : Circuit (arithSignature K) n m) (f : Fin n → Fin m)
    (pts : Fin D → Fin n → K) (hpts : Function.Injective pts) (val : Fin n → K)
    (hp_val : ∀ a i, MvPolynomial.eval (pts a) (c.polynomial (f i)) = val i)
    (hjac : ∀ a,
      Matrix.det (fun i j => MvPolynomial.eval (pts a) (pderiv j (c.polynomial (f i)))) ≠ 0) :
    D ≤ 2 ^ c.nonscalarMulCost :=
  c.smoothFiber_card_le_two_pow_nonscalarMulCost (fun i => c.polynomial (f i))
    (fun i => c.polynomial_mem_graphPiece_one (f i)) pts hpts val hp_val hjac

/-- Smooth-fibre geometric degree bound after scalar extension to an arbitrary field `L` over `K`
(in particular to `AlgebraicClosure K`). -/
theorem Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost_baseChange {K L : Type*} [Field K]
    [Field L] [Algebra K L] {n m D : ℕ} (c : Circuit (arithSignature K) n m)
    (p : Fin n → MvPolynomial (Fin n) K) (hp : ∀ i, p i ∈ c.program.graphPiece 1)
    (pts : Fin D → Fin n → L) (hpts : Function.Injective pts) (val : Fin n → L)
    (hp_val : ∀ a i, aeval (pts a) (p i) = val i)
    (hjac : ∀ a, Matrix.det (fun i j => aeval (pts a) (pderiv j (p i))) ≠ 0) :
    D ≤ 2 ^ c.nonscalarMulCost := by
  let φ : K →+* L := algebraMap K L
  have hφ : Function.Injective φ := φ.injective
  let cL : Circuit (arithSignature L) n m := c.mapOp (ArithOp.map φ)
  have hpL : ∀ i, MvPolynomial.map φ (p i) ∈ cL.program.graphPiece 1 := fun i =>
    graphPiece_mapOp_mem φ hφ c.program (hp i)
  have h_eval_map (g : MvPolynomial (Fin n) K) (y : Fin n → L) :
      MvPolynomial.eval y (MvPolynomial.map φ g) = aeval y g := by
    induction g using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add u v hu hv => simp [hu, hv]
    | mul_X u k hk => simp [hk]
  have hvalL : ∀ a i, MvPolynomial.eval (pts a) (MvPolynomial.map φ (p i)) = val i := fun a i =>
    (h_eval_map (p i) (pts a)).trans (hp_val a i)
  have hjacL : ∀ a, Matrix.det (fun i j =>
      MvPolynomial.eval (pts a) (pderiv j (MvPolynomial.map φ (p i)))) ≠ 0 := fun a => by
    have hfun : (fun i j => MvPolynomial.eval (pts a) (pderiv j (MvPolynomial.map φ (p i)))) =
        (fun i j => aeval (pts a) (pderiv j (p i))) := by
      ext i j
      rw [pderiv_map, h_eval_map]
    rw [hfun]
    exact hjac a
  exact (cL.smoothFiber_card_le_two_pow_nonscalarMulCost _ hpL pts hpts val hvalL hjacL).trans
    (Nat.pow_le_pow_right (by omega) (c.nonscalarMulCost_mapOp_le φ))

/-- Smooth-fibre geometric degree bound over `AlgebraicClosure K` for outputs of a circuit `c` over
any field `K`. -/
theorem Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost_algebraicClosure {K : Type*} [Field K]
    {n m D : ℕ} (c : Circuit (arithSignature K) n m) (f : Fin n → Fin m)
    (pts : Fin D → Fin n → AlgebraicClosure K) (hpts : Function.Injective pts)
    (val : Fin n → AlgebraicClosure K)
    (hp_val : ∀ a i, aeval (pts a) (c.polynomial (f i)) = val i)
    (hjac : ∀ a, Matrix.det (fun i j => aeval (pts a) (pderiv j (c.polynomial (f i)))) ≠ 0) :
    D ≤ 2 ^ c.nonscalarMulCost :=
  c.smoothFiber_card_le_two_pow_nonscalarMulCost_baseChange (fun i => c.polynomial (f i))
    (fun i => c.polynomial_mem_graphPiece_one (f i)) pts hpts val hp_val hjac

end SmoothFiberBound

section PowerMapBounds

/-- Monomial basis linear independence for the power map `(X 0 ^ d, …, X (n - 1) ^ d)` over a
commutative ring `K` of arbitrary characteristic: products `(∏ i, X i ^ α i) * ∏ i, (X i ^ d) ^ β i`
with `α i < d` correspond bijectively to distinct monomials via `(α, β) ↦ α + d • β`. -/
private theorem powerMap_linearIndependent {K : Type*} [CommRing K] (n d : ℕ) :
    LinearIndependent K fun x : (Fin n → Fin d) × (Fin n → ℕ) =>
      (∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ (x.1 i : ℕ)) *
        ∏ i : Fin n, (X i ^ d) ^ x.2 i := by
  let expFun (x : (Fin n → Fin d) × (Fin n → ℕ)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i => (x.1 i : ℕ) + d * x.2 i
  have hprod (x : (Fin n → Fin d) × (Fin n → ℕ)) :
      (∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ (x.1 i : ℕ)) *
          ∏ i : Fin n, (X i ^ d) ^ x.2 i =
        monomial (expFun x) (1 : K) := by
    simp_rw [← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  have hexp_inj : Function.Injective expFun := by
    intro x y hxy
    have hfun : ∀ i, (x.1 i : ℕ) + d * x.2 i = (y.1 i : ℕ) + d * y.2 i := fun i =>
      congrFun (congrArg (⇑Finsupp.equivFunOnFinite) hxy) i
    refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => ?_)
    · have h1 := (x.1 i).isLt
      have h2 := (y.1 i).isLt
      have hmod := congrArg (· % d) (hfun i)
      simpa [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hmod
    · have h1 := (x.1 i).isLt
      have h2 := (y.1 i).isLt
      have hmod : (x.1 i : ℕ) = (y.1 i : ℕ) := by
        have hm := congrArg (· % d) (hfun i)
        simpa [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hm
      have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) h1
      have hi := hfun i
      rw [hmod] at hi
      exact Nat.mul_left_cancel hd (Nat.add_left_cancel hi)
  rw [linearIndependent_iff']
  intro s c hc x hx
  have hx0 := congrArg (fun f : MvPolynomial (Fin n) K => f.coeff (expFun x)) hc
  simp_rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, hprod, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    at hx0
  rw [Finset.sum_eq_single x] at hx0
  · simpa using hx0
  · intro y _ hyx
    have hne : expFun y ≠ expFun x := fun h => hyx (hexp_inj h)
    simp [hne.symm]
  · intro hmem
    exact absurd hx hmem

/-- **Strassen's degree bound for power maps**: any arithmetic circuit over an integral domain `K`
computing `(X 0 ^ d, …, X (n - 1) ^ d)` satisfies `d ^ n ≤ 2 ^ c.nonscalarMulCost`. -/
theorem Circuit.pow_le_two_pow_nonscalarMulCost_of_powerMap {K : Type*} [CommRing K] [IsDomain K]
    {n m : ℕ} (d : ℕ) (c : Circuit (arithSignature K) n m) (f : Fin n → Fin m)
    (hc : ∀ i, c.polynomial (f i) = X i ^ d) :
    d ^ n ≤ 2 ^ c.nonscalarMulCost := by
  let e : Fin (Fintype.card (Fin n → Fin d)) ≃ (Fin n → Fin d) := (Fintype.equivFin _).symm
  have hli : LinearIndependent K fun x : Fin (Fintype.card (Fin n → Fin d)) × (Fin n → ℕ) =>
      (∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ (e x.1 i : ℕ)) *
        ∏ i : Fin n, (c.polynomial (f i)) ^ x.2 i := by
    simp_rw [hc]
    have hcomb :
        (fun x : Fin (Fintype.card (Fin n → Fin d)) × (Fin n → ℕ) =>
          (∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ (e x.1 i : ℕ)) *
            ∏ i : Fin n, (X i ^ d) ^ x.2 i) =
        (fun y : (Fin n → Fin d) × (Fin n → ℕ) =>
          (∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ (y.1 i : ℕ)) *
            ∏ i : Fin n, (X i ^ d) ^ y.2 i) ∘ (fun x => (e x.1, x.2)) := rfl
    rw [hcomb]
    refine (powerMap_linearIndependent n d).comp _ ?_
    intro x y hxy
    exact Prod.ext (e.injective (congrArg Prod.fst hxy))
      (congrArg (fun p : (Fin n → Fin d) × (Fin n → ℕ) => p.2) hxy)
  simpa [Fintype.card_fun, Fintype.card_fin] using
    c.two_pow_nonscalarMulCost_ge_of_linearIndependent_domain
      (fun a => ∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ (e a i : ℕ))
      (fun i => c.polynomial (f i)) (fun i => c.polynomial_mem_graphPiece_one (f i)) hli

/-- `Nat.clog` form of Strassen's degree bound for power maps. -/
theorem Circuit.clog_pow_le_nonscalarMulCost_of_powerMap {K : Type*} [CommRing K] [IsDomain K]
    {n m : ℕ} (d : ℕ) (c : Circuit (arithSignature K) n m) (f : Fin n → Fin m)
    (hc : ∀ i, c.polynomial (f i) = X i ^ d) :
    Nat.clog 2 (d ^ n) ≤ c.nonscalarMulCost :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
    (c.pow_le_two_pow_nonscalarMulCost_of_powerMap d f hc)

/-- Strassen's `n * Nat.log 2 d` lower bound on `nonscalarMulCost` for computing the power map
`(X 0 ^ d, …, X (n - 1) ^ d)` over an integral domain of arbitrary characteristic. -/
theorem Circuit.mul_log_le_nonscalarMulCost_of_powerMap {K : Type*} [CommRing K] [IsDomain K]
    {n m : ℕ} (d : ℕ) (c : Circuit (arithSignature K) n m) (f : Fin n → Fin m)
    (hc : ∀ i, c.polynomial (f i) = X i ^ d) :
    n * Nat.log 2 d ≤ c.nonscalarMulCost := by
  by_cases hd : d = 0
  · subst hd
    simp
  · have hpow : 2 ^ (n * Nat.log 2 d) ≤ 2 ^ c.nonscalarMulCost := by
      calc 2 ^ (n * Nat.log 2 d)
          = (2 ^ Nat.log 2 d) ^ n := by rw [mul_comm, pow_mul]
        _ ≤ d ^ n := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hd) n
        _ ≤ 2 ^ c.nonscalarMulCost := c.pow_le_two_pow_nonscalarMulCost_of_powerMap d f hc
    exact (Nat.le_log_of_pow_le Nat.one_lt_two hpow).trans_eq (Nat.log_pow Nat.one_lt_two _)

/-- **Baur–Strassen lower bound for a single power sum**: if `u * (d + 1) = 1` in an integral
domain `K`, any circuit computing `∑ i, X i ^ (d + 1)` satisfies
`d ^ n ≤ 2 ^ (3 * c.nonscalarMulCost)`. -/
theorem Circuit.pow_le_two_pow_three_mul_nonscalarMulCost_of_psum {K : Type*} [CommRing K]
    [IsDomain K] {n m d : ℕ} {u : K} (hu : u * (d + 1) = 1)
    (c : Circuit (arithSignature K) n m) (j : Fin m)
    (hc : c.polynomial j = psum (Fin n) K (d + 1)) :
    d ^ n ≤ 2 ^ (3 * c.nonscalarMulCost) := by
  obtain ⟨e, -, hns, -, he⟩ := c.exists_pow_of_psum_nonscalarMulCost hu j hc
  exact (e.pow_le_two_pow_nonscalarMulCost_of_powerMap d id he).trans
    (Nat.pow_le_pow_right (by omega) hns)

/-- `n * Nat.log 2 d` lower bound on `3 * c.nonscalarMulCost` for a single power sum
`∑ i, X i ^ (d + 1)`. -/
theorem Circuit.mul_log_le_three_mul_nonscalarMulCost_of_psum {K : Type*} [CommRing K]
    [IsDomain K] {n m d : ℕ} {u : K} (hu : u * (d + 1) = 1)
    (c : Circuit (arithSignature K) n m) (j : Fin m)
    (hc : c.polynomial j = psum (Fin n) K (d + 1)) :
    n * Nat.log 2 d ≤ 3 * c.nonscalarMulCost := by
  obtain ⟨e, -, hns, -, he⟩ := c.exists_pow_of_psum_nonscalarMulCost hu j hc
  exact (e.mul_log_le_nonscalarMulCost_of_powerMap d id he).trans hns

/-- **Baur–Strassen lower bound on total multiplications (`ArithOp.mulCost`) for a single power
sum**: completes the `Ω(n log₂ d)` transfer via `Circuit.le_three_mul_mulCost_of_psum`. -/
theorem Circuit.pow_le_two_pow_three_mul_mulCost_of_psum {K : Type*} [CommRing K] [IsDomain K]
    {n m d : ℕ} {u : K} (hu : u * (d + 1) = 1)
    (c : Circuit (arithSignature K) n m) (j : Fin m)
    (hc : c.polynomial j = psum (Fin n) K (d + 1)) :
    d ^ n ≤ 2 ^ (3 * c.program.cost ArithOp.mulCost) := by
  have hS : ∀ e : Circuit (arithSignature K) n n, (∀ i, e.polynomial i = X i ^ d) →
      Nat.clog 2 (d ^ n) ≤ e.program.cost ArithOp.mulCost := fun e he =>
    (e.clog_pow_le_nonscalarMulCost_of_powerMap d id he).trans e.nonscalarMulCost_le_mulCost
  exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp (c.le_three_mul_mulCost_of_psum hu hS j hc)

/-- `n * Nat.log 2 d ≤ 3 * c.program.cost ArithOp.mulCost` for computing `∑ i, X i ^ (d + 1)`. -/
theorem Circuit.mul_log_le_three_mul_mulCost_of_psum {K : Type*} [CommRing K]
    [IsDomain K] {n m d : ℕ} {u : K} (hu : u * (d + 1) = 1)
    (c : Circuit (arithSignature K) n m) (j : Fin m)
    (hc : c.polynomial j = psum (Fin n) K (d + 1)) :
    n * Nat.log 2 d ≤ 3 * c.program.cost ArithOp.mulCost := by
  have hS : ∀ e : Circuit (arithSignature K) n n, (∀ i, e.polynomial i = X i ^ d) →
      n * Nat.log 2 d ≤ e.program.cost ArithOp.mulCost := fun e he =>
    (e.mul_log_le_nonscalarMulCost_of_powerMap d id he).trans e.nonscalarMulCost_le_mulCost
  exact c.le_three_mul_mulCost_of_psum hu hS j hc

end PowerMapBounds

section SymmetricPolynomialBounds

private theorem card_pi_fin_sub (n : ℕ) :
    Fintype.card ((i : Fin n) → Fin (n - i)) = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    calc (n + 1) * ∏ i : Fin n, (n - i.val)
        = (n + 1) * Fintype.card ((i : Fin n) → Fin (n - i)) := by
          simp [Fintype.card_pi]
      _ = (n + 1) * Nat.factorial n := by rw [ih]
      _ = Nat.factorial (n + 1) := (Nat.factorial_succ n).symm

private theorem prod_X_add_C_eq {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R) :
    ∏ i ∈ s, (Polynomial.X + Polynomial.C (f i)) =
      ∑ k ∈ Finset.range (s.card + 1),
        Polynomial.C (∑ t ∈ s.powersetCard k, ∏ i ∈ t, f i) * Polynomial.X ^ (s.card - k) := by
  classical
  have hprod : ∏ i ∈ s, (Polynomial.X + Polynomial.C (f i)) =
      ∑ t ∈ s.powerset, Polynomial.C (∏ i ∈ t, f i) * Polynomial.X ^ (s.card - t.card) := by
    simp_rw [add_comm Polynomial.X (Polynomial.C _), Finset.prod_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hsub : s.card - t.card = (s \ t).card := by
      have hsum := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp ht)
      omega
    rw [← map_prod Polynomial.C, Finset.prod_const, hsub]
  rw [hprod]
  have hsplit : ∑ t ∈ s.powerset, Polynomial.C (∏ i ∈ t, f i) * Polynomial.X ^ (s.card - t.card) =
      ∑ t ∈ s.powerset, ∑ k ∈ Finset.range (s.card + 1),
        if t.card = k then Polynomial.C (∏ i ∈ t, f i) * Polynomial.X ^ (s.card - k) else 0 := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have hlt : t.card < s.card + 1 :=
      Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp ht))
    rw [Finset.sum_eq_single t.card]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hlt) hmem
  rw [hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter, ← Finset.sum_mul,
    ← map_sum Polynomial.C]

private theorem coeff_prod_X_add_C {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R) {k : ℕ} (hk : k ≤ s.card) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (f i))).coeff (s.card - k) =
      ∑ t ∈ s.powersetCard k, ∏ i ∈ t, f i := by
  classical
  rw [prod_X_add_C_eq, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · intro m hm hmk
    have hm_le : m ≤ s.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hne : s.card - m ≠ s.card - k := by omega
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exact absurd h hne.symm
    · rfl
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem

private theorem pderiv_esymm_eq {R : Type*} [CommRing R] {n k : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    pderiv i (esymm (Fin n) R k) =
      ∑ t ∈ (Finset.univ.erase i).powersetCard (k - 1), ∏ r ∈ t, X r := by
  rw [esymm, map_sum]
  have hpderiv_notMem : ∀ (u : Finset (Fin n)), i ∉ u →
      pderiv i (∏ r ∈ u, (X r : MvPolynomial (Fin n) R)) = 0 := by
    intro u hu
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u hau ih =>
      rw [Finset.mem_insert, not_or] at hu
      rw [Finset.prod_insert hau, pderiv_mul, pderiv_X_of_ne (Ne.symm hu.1), ih hu.2,
        zero_mul, mul_zero, add_zero]
  have hterm (t : Finset (Fin n)) :
      pderiv i (∏ r ∈ t, (X r : MvPolynomial (Fin n) R)) =
        if i ∈ t then ∏ r ∈ t.erase i, X r else 0 := by
    by_cases hi : i ∈ t
    · simp only [hi, ↓reduceIte]
      rw [← Finset.mul_prod_erase t (fun r => (X r : MvPolynomial (Fin n) R)) hi, pderiv_mul,
        pderiv_X_self, one_mul, hpderiv_notMem _ (Finset.notMem_erase i t), mul_zero, add_zero]
    · simp only [hi, ↓reduceIte, hpderiv_notMem t hi]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ => t.erase i) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
    refine Finset.mem_powersetCard.mpr ⟨fun r hr => ?_, ?_⟩
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem ht.2, ht.1.2]
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_filter] at ht₁ ht₂
    rw [← Finset.insert_erase ht₁.2, ← Finset.insert_erase ht₂.2, heq]
  · intro u hu
    rw [Finset.mem_powersetCard] at hu
    refine ⟨insert i u, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      ?_⟩, Finset.mem_insert_self i u⟩, ?_⟩
    · have hni : i ∉ u := fun h => (Finset.mem_erase.mp (hu.1 h)).1 rfl
      rw [Finset.card_insert_of_notMem hni, hu.2]
      omega
    · have hni : i ∉ u := fun h => (Finset.mem_erase.mp (hu.1 h)).1 rfl
      exact Finset.erase_insert hni
  · intro _ _
    rfl

private theorem aeval_pderiv_esymm {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) (i : Fin n) (f : Fin n → S) :
    aeval f (pderiv i (esymm (Fin n) R k)) =
      (∏ r ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (f r))).coeff (n - k) := by
  rw [pderiv_esymm_eq hk1 i, map_sum]
  simp_rw [map_prod, aeval_X]
  have hcard : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hsub : n - k = (Finset.univ.erase i : Finset (Fin n)).card - (k - 1) := by
    rw [hcard]
    omega
  rw [hsub]
  exact (coeff_prod_X_add_C (Finset.univ.erase i) f (by rw [hcard]; omega)).symm

private noncomputable def artinTower {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (E : Subfield (FractionRing (MvPolynomial (Fin n) K))) :
    ℕ → Subfield (FractionRing (MvPolynomial (Fin n) K))
  | 0 => E
  | k + 1 =>
    if hk : k < n then
      Subfield.closure ((artinTower E k : Set (FractionRing (MvPolynomial (Fin n) K))) ∪
        {algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
          (X ⟨k, hk⟩)})
    else artinTower E k

private theorem artinTower_succ_of_lt {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (E : Subfield (FractionRing (MvPolynomial (Fin n) K))) {k : ℕ} (hk : k < n) :
    artinTower E (k + 1) = Subfield.closure ((artinTower E k : Set _) ∪
      {algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (X ⟨k, hk⟩)}) := by
  simp [artinTower, hk]

private theorem artinTower_mono {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (E : Subfield (FractionRing (MvPolynomial (Fin n) K))) (k : ℕ) :
    artinTower E k ≤ artinTower E (k + 1) := by
  by_cases hk : k < n
  · rw [artinTower_succ_of_lt E hk]
    exact Subfield.subset_closure.trans' Set.subset_union_left
  · simp [artinTower, hk]

private theorem artinTower_le {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (E : Subfield (FractionRing (MvPolynomial (Fin n) K))) {a b : ℕ} (hab : a ≤ b) :
    artinTower E a ≤ artinTower E b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (artinTower_mono E b)

private noncomputable def artinSymmSubfield (K : Type*) [CommRing K] [IsDomain K] (n : ℕ) :
    Subfield (FractionRing (MvPolynomial (Fin n) K)) :=
  Subfield.closure
    (Set.range (fun a : K =>
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (C a)) ∪
      Set.range fun j : Fin n =>
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
          (esymm (Fin n) K (j + 1)))

private noncomputable def artinPoly (K : Type*) [CommRing K] (n r : ℕ) :
    Polynomial (FractionRing (MvPolynomial (Fin n) K)) :=
  ∏ j ∈ Finset.univ.filter fun j : Fin n => r ≤ j.val,
    (Polynomial.X -
      Polynomial.C (algebraMap (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) (X j)))

private theorem artinPoly_monic (K : Type*) [CommRing K] (n r : ℕ) :
    (artinPoly K n r).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

private theorem artinPoly_natDegree (K : Type*) [CommRing K] [IsDomain K] (n r : ℕ) :
    (artinPoly K n r).natDegree = n - r := by
  dsimp only [artinPoly]
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  let fVal : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  rw [← Finset.card_map fVal]
  have himg : Finset.map fVal (Finset.univ.filter fun j : Fin n => r ≤ j.val) =
      Finset.Ico r n := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico, fVal, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, j.isLt⟩
    · rintro ⟨hrn, hmn⟩
      exact ⟨⟨m, hmn⟩, hrn, rfl⟩
  rw [himg, Nat.card_Ico]

private theorem artinPoly_zero_coeff_mem (K : Type*) [CommRing K] [IsDomain K] (n d : ℕ) :
    (artinPoly K n 0).coeff d ∈ artinSymmSubfield K n := by
  let R := MvPolynomial (Fin n) K
  let F := FractionRing R
  let xF (i : Fin n) : F := algebraMap R F (X i)
  have hP0_eq : artinPoly K n 0 = ∏ j : Fin n, (Polynomial.X + Polynomial.C (-xF j)) := by
    dsimp only [artinPoly]
    have hfilt : (Finset.univ.filter fun j : Fin n => 0 ≤ j.val) = Finset.univ := by
      ext j
      simp
    rw [hfilt]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [sub_eq_add_neg, map_neg]
  rw [hP0_eq, prod_X_add_C_eq, Polynomial.finsetSum_coeff]
  refine Subfield.sum_mem _ fun k hk => ?_
  rw [Finset.card_fin] at hk
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hd
  · have he_eq : ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ t, -xF i =
        (-1 : F) ^ k * algebraMap R F (esymm (Fin n) K k) := by
      have hterm (t : Finset (Fin n))
          (ht : t ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
          ∏ i ∈ t, -xF i = (-1 : F) ^ k * ∏ i ∈ t, xF i := by
        rw [Finset.prod_neg (f := fun i => xF i), (Finset.mem_powersetCard.mp ht).2]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [esymm, map_sum]
      simp_rw [map_prod, xF]
    rw [he_eq]
    refine Subfield.mul_mem _ (Subfield.pow_mem _ (Subfield.neg_mem _ (Subfield.one_mem _)) k) ?_
    cases k with
    | zero =>
      rw [esymm_zero, map_one]
      exact Subfield.one_mem _
    | succ j =>
      exact Subfield.subset_closure (Or.inr ⟨⟨j, Nat.lt_of_succ_le hk_le⟩, rfl⟩)
  · exact Subfield.zero_mem _

private theorem artinPoly_coeff_mem (K : Type*) [CommRing K] [IsDomain K] {n r : ℕ}
    (hr : r ≤ n) (d : ℕ) :
    (artinPoly K n r).coeff d ∈ artinTower (artinSymmSubfield K n) r := by
  classical
  let R := MvPolynomial (Fin n) K
  let F := FractionRing R
  let E := artinSymmSubfield K n
  let xF (i : Fin n) : F := algebraMap R F (X i)
  induction r generalizing d with
  | zero => exact artinPoly_zero_coeff_mem K n d
  | succ r ih =>
    have hr_lt : r < n := hr
    have hih := ih hr_lt.le
    let rfin : Fin n := ⟨r, hr_lt⟩
    have hfilt : Finset.univ.filter (fun j : Fin n => r ≤ j.val) =
        insert rfin (Finset.univ.filter fun j : Fin n => r + 1 ≤ j.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      dsimp only [rfin]
      omega
    have hnot : rfin ∉ Finset.univ.filter fun j : Fin n => r + 1 ≤ j.val := by
      simp [rfin]
    have hP_rec : artinPoly K n r =
        (Polynomial.X - Polynomial.C (xF rfin)) * artinPoly K n (r + 1) := by
      dsimp only [artinPoly]
      rw [hfilt, Finset.prod_insert hnot]
    have hcoeff_rec (t : ℕ) :
        (artinPoly K n (r + 1)).coeff t =
          (artinPoly K n r).coeff (t + 1) + xF rfin * (artinPoly K n (r + 1)).coeff (t + 1) := by
      have ht := congrArg (fun f : Polynomial F => f.coeff (t + 1)) hP_rec
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at ht
      rw [ht]
      ring
    have hdown : ∀ m t, n - r ≤ m + t →
        (artinPoly K n (r + 1)).coeff t ∈ artinTower E (r + 1) := by
      intro m
      induction m with
      | zero =>
        intro t hmt
        have hgt : (artinPoly K n (r + 1)).natDegree < t := by
          rw [artinPoly_natDegree K n]
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        exact Subfield.zero_mem _
      | succ m ihm =>
        intro t hmt
        rw [hcoeff_rec t]
        refine Subfield.add_mem _ (artinTower_mono E r (hih (t + 1)))
          (Subfield.mul_mem _ ?_ (ihm (t + 1) (by omega)))
        change xF rfin ∈ artinTower E (r + 1)
        rw [artinTower_succ_of_lt E hr_lt]
        exact Subfield.subset_closure (Set.mem_union_right _ rfl)
    exact hdown (n - r) d (by omega)

private noncomputable def artinMonomK (K : Type*) [CommRing K] (n k : ℕ)
    (α : (i : Fin k) → Fin (n - i.val)) : FractionRing (MvPolynomial (Fin n) K) :=
  ∏ i : Fin k,
    if h : i.val < n then
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (X ⟨i.val, h⟩) ^ (α i : ℕ)
    else 1

private theorem artinTower_span (K : Type*) [CommRing K] [IsDomain K] {n k : ℕ} (hk : k ≤ n) :
    ∀ y ∈ artinTower (artinSymmSubfield K n) k,
      y ∈ Submodule.span (artinSymmSubfield K n) (Set.range (artinMonomK K n k)) := by
  let R := MvPolynomial (Fin n) K
  let F := FractionRing R
  let E := artinSymmSubfield K n
  let xF (i : Fin n) : F := algebraMap R F (X i)
  let I_k (m : ℕ) := (i : Fin m) → Fin (n - i.val)
  induction k with
  | zero =>
    intro y hy
    have h1 : (artinMonomK K n 0 (fun i => i.elim0)) = 1 := by simp [artinMonomK]
    have hy_eq : (⟨y, hy⟩ : E) • (1 : F) = y := mul_one y
    rw [← hy_eq, ← h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | succ k ih =>
    intro y hy
    have hkn : k < n := hk
    have hih := ih hkn.le
    let kfin : Fin n := ⟨k, hkn⟩
    let xk : F := xF kfin
    let Mk := artinTower E k
    have hp_sub : (↑(artinPoly K n k).coeffs : Set F) ⊆ (Mk.toSubring : Set F) := fun c hc => by
      obtain ⟨d, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
      exact artinPoly_coeff_mem K hkn.le d
    let Qk : Polynomial Mk := (artinPoly K n k).toSubring Mk.toSubring hp_sub
    have hQk_monic : Qk.Monic :=
      (Polynomial.monic_toSubring (artinPoly K n k) Mk.toSubring hp_sub).mpr
        (artinPoly_monic K n k)
    have hQk_deg : Qk.natDegree = n - k :=
      (Polynomial.natDegree_toSubring (artinPoly K n k) Mk.toSubring hp_sub).trans
        (artinPoly_natDegree K n k)
    have hPk_eval : (artinPoly K n k).eval xk = 0 := by
      dsimp only [artinPoly]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (i := kfin)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ kfin, le_rfl⟩) ?_
      simp [xk, xF, R, F]
    have hQk_eval : Polynomial.eval₂ Mk.subtype xk Qk = 0 := by
      rw [Polynomial.eval₂_eq_eval_map]
      exact (congrArg (Polynomial.eval xk)
        (Polynomial.map_toSubring (artinPoly K n k) Mk.toSubring hp_sub)).trans hPk_eval
    have hx_int : IsIntegral Mk xk := ⟨Qk, hQk_monic, hQk_eval⟩
    have hd_le : (minpoly Mk xk).natDegree ≤ n - k := by
      rw [← hQk_deg]
      exact Polynomial.natDegree_le_of_dvd (minpoly.dvd Mk xk hQk_eval) hQk_monic.ne_zero
    have hM_le_adj : artinTower E (k + 1) ≤ (IntermediateField.adjoin Mk {xk}).toSubfield := by
      rw [artinTower_succ_of_lt E hkn, Subfield.closure_le]
      rintro z (hz | rfl)
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin Mk {xk}) (⟨z, hz⟩ : Mk)
      · exact IntermediateField.mem_adjoin_simple_self Mk xk
    have hy_adj : y ∈ IntermediateField.adjoin Mk {xk} := hM_le_adj hy
    let B := IntermediateField.adjoin.powerBasis hx_int
    let y' : IntermediateField.adjoin Mk {xk} := ⟨y, hy_adj⟩
    have hsum_y : y = ∑ r : Fin (minpoly Mk xk).natDegree,
        ((B.basis.repr y' r : Mk) : F) * xk ^ r.val := by
      have hrepr := B.basis.sum_repr y'
      have hcoe := congrArg (algebraMap (IntermediateField.adjoin Mk {xk}) F) hrepr
      simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply] at hcoe
      refine hcoe.symm.trans (Finset.sum_congr rfl fun r _ => ?_)
      congr 1
      have hbr : B.basis r = (IntermediateField.AdjoinSimple.gen Mk xk) ^ r.val := B.basis_eq_pow r
      rw [hbr, map_pow]
      rfl
    rw [hsum_y]
    refine Submodule.sum_mem _ fun r _ => ?_
    have hcr : ((B.basis.repr y' r : Mk) : F) ∈
        Submodule.span E (Set.range (artinMonomK K n k)) :=
      hih _ (B.basis.repr y' r).property
    refine Submodule.span_induction (p := fun u _ => u * xk ^ r.val ∈
        Submodule.span E (Set.range (artinMonomK K n (k + 1)))) ?_ (by simp) ?_ ?_ hcr
    · rintro _ ⟨α, rfl⟩
      have hr_lt : r.val < n - k := lt_of_lt_of_le r.isLt hd_le
      let α' : I_k (k + 1) := Fin.snoc α ⟨r.val, hr_lt⟩
      have hprod_eq : artinMonomK K n k α * xk ^ r.val = artinMonomK K n (k + 1) α' := by
        dsimp only [artinMonomK]
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          simp [α', Fin.snoc_castSucc]
        · simp [α', xk, xF, kfin, hkn, R, F]
      rw [hprod_eq]
      exact Submodule.subset_span ⟨α', rfl⟩
    · intro u v _ _ hu hv
      rw [add_mul]
      exact Submodule.add_mem _ hu hv
    · intro c u _ hu
      rw [Algebra.smul_def, mul_assoc]
      exact Submodule.smul_mem _ c hu

private theorem artinTower_top (K : Type*) [CommRing K] [IsDomain K] (n : ℕ)
    (z : FractionRing (MvPolynomial (Fin n) K)) :
    z ∈ artinTower (artinSymmSubfield K n) n := by
  let R := MvPolynomial (Fin n) K
  let F := FractionRing R
  let E := artinSymmSubfield K n
  have hR_mem : ∀ p : R, algebraMap R F p ∈ artinTower E n := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact artinTower_le E (Nat.zero_le n) (Subfield.subset_closure (Or.inl ⟨a, rfl⟩))
    | add p q hp hq =>
      rw [map_add]
      exact Subfield.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine Subfield.mul_mem _ hp (artinTower_le E i.isLt ?_)
      change algebraMap R F (X i) ∈ artinTower E (i.val + 1)
      rw [artinTower_succ_of_lt E i.isLt]
      exact Subfield.subset_closure (Set.mem_union_right _ rfl)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective R z
  exact Subfield.div_mem _ (hR_mem a) (hR_mem b)

private theorem linearIndependent_of_span_top_of_card_eq_finrank
    {S F I : Type*} [Field S] [AddCommGroup F] [Module S F] [Fintype I]
    (hcard : Fintype.card I = Module.finrank S F) (hpos : 0 < Module.finrank S F)
    (v : I → F) (hspan : Submodule.span S (Set.range v) = ⊤) :
    LinearIndependent S v := by
  let φ : (I → S) →ₗ[S] F :=
    { toFun := fun c => ∑ α : I, c α • v α
      map_add' := fun u w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [smul_smul, Finset.smul_sum] }
  have hsurj : Function.Surjective φ := by
    intro z
    have hz : z ∈ Submodule.span S (Set.range v) := hspan ▸ Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hz
    obtain ⟨c, rfl⟩ := hz
    exact ⟨c, by simp [φ, Finsupp.sum_fintype]⟩
  have hfin_I : Module.finrank S (I → S) = Module.finrank S F := by
    rw [Module.finrank_pi, hcard]
  have hfin_F : FiniteDimensional S F := Module.finite_of_finrank_pos hpos
  have hkr_add := (LinearMap.ker φ).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq (φ.quotKerEquivOfSurjective hsurj), hfin_I] at hkr_add
  have hkr0 : Module.finrank S (LinearMap.ker φ) = 0 := by omega
  rw [Fintype.linearIndependent_iff]
  intro c hc α
  have hker : (⟨c, hc⟩ : LinearMap.ker φ) = 0 :=
    finrank_zero_iff_forall_zero.mp hkr0 ⟨c, hc⟩
  exact congrFun (congrArg Subtype.val hker) α

private theorem artinMonom_linearIndependent_symmSubfield (K : Type*) [CommRing K] [IsDomain K]
    (n : ℕ) :
    LinearIndependent (artinSymmSubfield K n)
      (fun α : (i : Fin n) → Fin (n - i) =>
        ∏ i : Fin n,
          (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (X i)) ^
            (α i : ℕ)) := by
  classical
  let R := MvPolynomial (Fin n) K
  let F := FractionRing R
  let G := Equiv.Perm (Fin n)
  let φG (σ : G) : F ≃+* F :=
    IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.renameEquiv K σ).toRingEquiv
  have hφG_alg (σ : G) (r : R) :
      φG σ (algebraMap R F r) = algebraMap R F (MvPolynomial.rename σ r) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r
  have hφG_one (z : F) : φG 1 z = z := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective R z
    have hid : (⇑(1 : G) : Fin n → Fin n) = id := rfl
    rw [map_div₀, hφG_alg, hφG_alg, hid, MvPolynomial.rename_id, AlgHom.id_apply, AlgHom.id_apply]
  have hφG_mul (σ τ : G) (z : F) : φG (σ * τ) z = φG σ (φG τ z) := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective R z
    simp only [map_div₀, hφG_alg, MvPolynomial.rename_rename]; rfl
  let _instAct : MulSemiringAction G F :=
    { smul := fun σ z => φG σ z
      one_smul := hφG_one
      mul_smul := hφG_mul
      smul_zero := fun _ => map_zero _
      smul_add := fun _ => map_add _
      smul_one := fun _ => map_one _
      smul_mul := fun _ => map_mul _ }
  have hsmul_alg (σ : G) (r : R) :
      σ • algebraMap R F r = algebraMap R F (MvPolynomial.rename σ r) := hφG_alg σ r
  have _instFaith : FaithfulSMul G F := ⟨fun {σ₁ σ₂} h => by
    ext i
    have hi := h (algebraMap R F (X i))
    rw [hsmul_alg, hsmul_alg, MvPolynomial.rename_X, MvPolynomial.rename_X] at hi
    have hc := congrArg (fun f : R => f.coeff (Finsupp.single (σ₁ i) 1))
      (IsFractionRing.injective R F hi)
    by_contra hne
    have hne' : σ₁ i ≠ σ₂ i := fun h0 => hne (congrArg Fin.val h0)
    rw [MvPolynomial.coeff_X_same, MvPolynomial.coeff_X] at hc
    split_ifs at hc with h0
    · exact absurd ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h0) hne'
    · exact one_ne_zero hc⟩
  let S : Subfield F := FixedPoints.subfield G F
  have hfin_S : Module.finrank S F = Nat.factorial n := by
    rw [FixedPoints.finrank_eq_card G F, Fintype.card_perm, Fintype.card_fin]
  have hE_le_S : artinSymmSubfield K n ≤ S := by
    rw [artinSymmSubfield, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩) σ
    · change σ • algebraMap R F (C a) = algebraMap R F (C a)
      rw [hsmul_alg, MvPolynomial.rename_C]
    · change σ • algebraMap R F (esymm (Fin n) K (j + 1)) =
          algebraMap R F (esymm (Fin n) K (j + 1))
      rw [hsmul_alg, MvPolynomial.rename_esymm]
  let monom (α : (i : Fin n) → Fin (n - i)) : F := ∏ i : Fin n, algebraMap R F (X i) ^ (α i : ℕ)
  have hmonom_eq (α : (i : Fin n) → Fin (n - i)) : monom α = artinMonomK K n n α :=
    Finset.prod_congr rfl fun i _ => by simp [i.isLt, R, F]
  have hspan_top : Submodule.span S (Set.range monom) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    refine Submodule.span_induction (p := fun u _ => u ∈ Submodule.span S (Set.range monom))
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) ?_
      (artinTower_span K le_rfl z (artinTower_top K n z))
    · rintro _ ⟨α, rfl⟩
      rw [← hmonom_eq α]
      exact Submodule.subset_span ⟨α, rfl⟩
    · intro c u _ hu
      exact Submodule.smul_mem _ ⟨c.val, hE_le_S c.property⟩ hu
  have hli_S : LinearIndependent S monom :=
    linearIndependent_of_span_top_of_card_eq_finrank (by rw [card_pi_fin_sub, hfin_S])
      (by rw [hfin_S]; exact Nat.factorial_pos n) monom hspan_top
  rw [linearIndependent_iff']
  intro s c hc α hα
  have hS_rel : ∑ x ∈ s, (⟨(c x).val, hE_le_S (c x).property⟩ : S) • monom x = 0 := hc
  have hzero :=
    linearIndependent_iff'.mp hli_S s (fun x => ⟨(c x).val, hE_le_S (c x).property⟩) hS_rel α hα
  exact Subtype.ext (congrArg (fun z : S => z.val) hzero)

/-- **Artin's monomial basis linear independence** over any integral domain `K`: products of
sub-staircase monomials `∏ i, X i ^ α i` (`α i < n - i`) and elementary symmetric monomials
`∏ j, esymm (Fin n) K (j + 1) ^ β j` are `K`-linearly independent in `MvPolynomial (Fin n) K`. -/
private theorem artinBasis_linearIndependent {K : Type*} [CommRing K] [IsDomain K] (n : ℕ) :
    LinearIndependent K fun x : ((i : Fin n) → Fin (n - i)) × (Fin n → ℕ) =>
      (∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ (x.1 i : ℕ)) *
        ∏ j : Fin n, esymm (Fin n) K (j + 1) ^ x.2 j := by
  classical
  let R := MvPolynomial (Fin n) K
  let F := FractionRing R
  let E : Subfield F := artinSymmSubfield K n
  let I := (i : Fin n) → Fin (n - i)
  let monom (α : I) : F := ∏ i : Fin n, algebraMap R F (X i) ^ (α i : ℕ)
  have hli_E : LinearIndependent E monom := artinMonom_linearIndependent_symmSubfield K n
  rw [linearIndependent_iff']
  intro s coeff hc x₀ hx₀
  have hcF := congrArg (algebraMap R F) hc
  rw [map_zero, map_sum] at hcF
  have hmem_E (α : I) : algebraMap R F (∑ y ∈ s with y.1 = α,
      coeff y • ∏ j : Fin n, esymm (Fin n) K (j + 1) ^ y.2 j) ∈ E := by
    rw [map_sum]
    refine Subfield.sum_mem E fun y _ => ?_
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_prod]
    simp_rw [map_pow]
    exact Subfield.mul_mem E (Subfield.subset_closure (Or.inl ⟨coeff y, rfl⟩))
      (Subfield.prod_mem E fun j _ => Subfield.pow_mem E
        (Subfield.subset_closure (Or.inr ⟨j, rfl⟩)) _)
  have hsplit : ∑ y ∈ s, algebraMap R F (coeff y • ((∏ i : Fin n, (X i : R) ^ (y.1 i : ℕ)) *
      ∏ j : Fin n, esymm (Fin n) K (j + 1) ^ y.2 j)) =
      ∑ α ∈ s.image Prod.fst,
        (⟨algebraMap R F (∑ y ∈ s with y.1 = α, coeff y •
          ∏ j : Fin n, esymm (Fin n) K (j + 1) ^ y.2 j), hmem_E α⟩ : E) • monom α := by
    have hterm (y : I × (Fin n → ℕ)) :
        algebraMap R F (coeff y • ((∏ i : Fin n, (X i : R) ^ (y.1 i : ℕ)) *
          ∏ j : Fin n, esymm (Fin n) K (j + 1) ^ y.2 j)) =
        algebraMap R F (coeff y • ∏ j : Fin n, esymm (Fin n) K (j + 1) ^ y.2 j) * monom y.1 := by
      have hprodX : algebraMap R F (∏ i : Fin n, (X i : R) ^ (y.1 i : ℕ)) = monom y.1 := by
        rw [map_prod]; exact Finset.prod_congr rfl fun _ _ => map_pow _ _ _
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, hprodX]; ring
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (t := s.image Prod.fst)
      (fun _ => Finset.mem_image_of_mem Prod.fst)]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hfiber : ∑ y ∈ s with y.1 = α,
        algebraMap R F (coeff y • ∏ j : Fin n, esymm (Fin n) K (j + 1) ^ y.2 j) * monom y.1 =
        ∑ y ∈ s with y.1 = α,
          algebraMap R F (coeff y • ∏ j : Fin n, esymm (Fin n) K (j + 1) ^ y.2 j) * monom α :=
      Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
    rw [hfiber]
    change _ = algebraMap R F (∑ y ∈ s with y.1 = α,
      coeff y • ∏ j : Fin n, esymm (Fin n) K (j + 1) ^ y.2 j) * monom α
    rw [map_sum, Finset.sum_mul]
  rw [hsplit] at hcF
  have hcoef0 := linearIndependent_iff'.mp hli_E (s.image Prod.fst) _ hcF x₀.1
    (Finset.mem_image_of_mem _ hx₀)
  have hR0 : ∑ y ∈ s with y.1 = x₀.1, coeff y • ∏ j : Fin n, esymm (Fin n) K (j + 1) ^ y.2 j = 0 :=
    IsFractionRing.injective R F ((congrArg Subtype.val hcoef0).trans (map_zero _).symm)
  let toFinsupp (β : Fin n → ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm β
  let Ppoly : MvPolynomial (Fin n) K :=
    ∑ y ∈ s with y.1 = x₀.1, monomial (toFinsupp y.2) (coeff y)
  have hesymm0 : MvPolynomial.esymmAlgHom (Fin n) K n Ppoly = 0 := by
    apply Subtype.ext
    rw [MvPolynomial.esymmAlgHom_apply, ZeroMemClass.coe_zero, ← hR0, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  have hP0 : Ppoly = 0 := MvPolynomial.esymmAlgHom_fin_injective K le_rfl
    (hesymm0.trans (map_zero _).symm)
  have hc_x0 := congrArg (fun f : MvPolynomial (Fin n) K => f.coeff (toFinsupp x₀.2)) hP0
  rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single x₀] at hc_x0
  · simpa using hc_x0
  · intro y hy hyne
    have hne_exp : toFinsupp y.2 ≠ toFinsupp x₀.2 := fun h =>
      hyne (Prod.ext (Finset.mem_filter.mp hy).2 (Finsupp.equivFunOnFinite.symm.injective h))
    simp [MvPolynomial.coeff_monomial, hne_exp.symm]
  · intro hmem; simp [hx₀] at hmem

private theorem Circuit.factorial_le_two_pow_nonscalarMulCost_of_esymm_mem {K : Type*}
    [CommRing K] [IsDomain K] {n m : ℕ} (c : Circuit (arithSignature K) n m)
    (hmem : ∀ j : Fin n, esymm (Fin n) K (j + 1) ∈ c.program.graphPiece 1) :
    Nat.factorial n ≤ 2 ^ c.nonscalarMulCost := by
  let I := (i : Fin n) → Fin (n - i)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hli : LinearIndependent K fun x : Fin (Fintype.card I) × (Fin n → ℕ) =>
      (∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ (e x.1 i : ℕ)) *
        ∏ j : Fin n, esymm (Fin n) K (j + 1) ^ x.2 j := by
    have hcomb :
        (fun x : Fin (Fintype.card I) × (Fin n → ℕ) =>
          (∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ (e x.1 i : ℕ)) *
            ∏ j : Fin n, esymm (Fin n) K (j + 1) ^ x.2 j) =
        (fun y : I × (Fin n → ℕ) =>
          (∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ (y.1 i : ℕ)) *
            ∏ j : Fin n, esymm (Fin n) K (j + 1) ^ y.2 j) ∘ (fun x => (e x.1, x.2)) := rfl
    rw [hcomb]
    refine (artinBasis_linearIndependent n).comp _ ?_
    intro x y hxy
    exact Prod.ext (e.injective (congrArg Prod.fst hxy))
      (congrArg (fun p : I × (Fin n → ℕ) => p.2) hxy)
  have hcard := c.two_pow_nonscalarMulCost_ge_of_linearIndependent_domain
    (fun a => ∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ (e a i : ℕ))
    (fun j => esymm (Fin n) K (j + 1)) hmem hli
  rwa [card_pi_fin_sub] at hcard

/-- **Strassen's `n! ≤ 2 ^ nonscalarMulCost` bound for elementary symmetric polynomials**: any
arithmetic circuit over an integral domain `K` computing `(e_1, …, e_n)` simultaneously uses at
least `log₂(n!)` nonscalar multiplications. -/
theorem Circuit.factorial_le_two_pow_nonscalarMulCost_of_esymmTuple {K : Type*} [CommRing K]
    [IsDomain K] {n m : ℕ} (c : Circuit (arithSignature K) n m) (f : Fin n → Fin m)
    (hc : ∀ j, c.polynomial (f j) = esymm (Fin n) K (j + 1)) :
    Nat.factorial n ≤ 2 ^ c.nonscalarMulCost :=
  c.factorial_le_two_pow_nonscalarMulCost_of_esymm_mem fun j =>
    hc j ▸ c.polynomial_mem_graphPiece_one (f j)

private theorem det_ne_zero_of_vecMul_eq_zero {L : Type*} [Field L] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) L) (h : ∀ μ : Fin m → L, M.vecMul μ = 0 → μ = 0) :
    M.det ≠ 0 := by
  let f : (Fin m → L) →ₗ[L] (Fin m → L) :=
    { toFun := M.vecMul
      map_add' := fun u v => by
        ext r
        simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext r
        simp [Matrix.vecMul, dotProduct, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr h
  have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
  choose N hN using fun j : Fin m => hsurj (Pi.single j 1)
  let Nmat : Matrix (Fin m) (Fin m) L := Matrix.of fun j r => N j r
  have hprod : Nmat * M = 1 := by
    ext j r
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Nmat, f, Matrix.vecMul, dotProduct, Pi.single_apply, eq_comm] using congrFun (hN j) r
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact right_ne_zero_of_mul (by rw [hdet]; exact one_ne_zero)

private theorem prod_C_sub_X_eq_sum_esymm {L : Type*} [CommRing L] {n : ℕ} (c : L) :
    (∏ i : Fin n, (C c - X i)) - C (c ^ n) =
      ∑ r : Fin n, ((-1 : L) ^ (r.val + 1) * c ^ (n - 1 - r.val)) •
        esymm (Fin n) L (r.val + 1) := by
  let S := MvPolynomial (Fin n) L
  have hpoly : ∏ i : Fin n, (Polynomial.X + Polynomial.C (-X i : S)) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : S) ^ k * esymm (Fin n) L k) * Polynomial.X ^ (n - k) := by
    have hp := prod_X_add_C_eq (Finset.univ : Finset (Fin n)) (fun i => (-X i : S))
    rw [Finset.card_fin] at hp
    refine hp.trans (Finset.sum_congr rfl fun k _ => ?_)
    congr 2
    have hterm (t : Finset (Fin n)) (ht : t ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
        ∏ i ∈ t, (-X i : S) = (-1 : S) ^ k * ∏ i ∈ t, X i := by
      rw [Finset.prod_neg (f := fun i => (X i : S)), (Finset.mem_powersetCard.mp ht).2]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, esymm]
  have hlhs : Polynomial.eval (C c : S) (∏ i : Fin n, (Polynomial.X + Polynomial.C (-X i : S))) =
      ∏ i : Fin n, (C c - X i) := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun _ _ => by simp [sub_eq_add_neg]
  have hrhs : Polynomial.eval (C c : S) (∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : S) ^ k * esymm (Fin n) L k) * Polynomial.X ^ (n - k)) =
      C (c ^ n) + ∑ r : Fin n, ((-1 : L) ^ (r.val + 1) * c ^ (n - 1 - r.val)) •
        esymm (Fin n) L (r.val + 1) := by
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_range_succ']
    simp only [pow_zero, esymm_zero, mul_one, map_one, one_mul, Nat.sub_zero,
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, map_pow]
    rw [add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsub : n - (r.val + 1) = n - 1 - r.val := by omega
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, hsub]
    rw [map_mul, map_pow, map_neg, map_one, map_pow]
    ring
  exact sub_eq_iff_eq_add'.mpr
    (hlhs.symm.trans ((congrArg (Polynomial.eval (C c : S)) hpoly).trans hrhs))

private theorem prodSubEvalMatrix_det_ne_zero {L : Type*} [Field L] {n : ℕ} (hn : 0 < n)
    (b : Fin n → L) (hb : Function.Injective b) :
    (Matrix.of fun j r : Fin n => (-1 : L) ^ (r.val + 1) * b j ^ (n - 1 - r.val)).det ≠ 0 := by
  classical
  let M : Matrix (Fin n) (Fin n) L :=
    Matrix.of fun j r => (-1 : L) ^ (r.val + 1) * b j ^ (n - 1 - r.val)
  rw [← Matrix.det_transpose]
  refine det_ne_zero_of_vecMul_eq_zero M.transpose fun ν hν => ?_
  let Q : Polynomial L :=
    ∑ r : Fin n, Polynomial.C ((-1 : L) ^ (r.val + 1) * ν r) * Polynomial.X ^ (n - 1 - r.val)
  have hQ_eval (j : Fin n) : Q.eval (b j) = 0 := by
    have hj0 : ∑ r : Fin n, ν r * M.transpose r j = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hν j
    rw [← hj0, ← Polynomial.coe_evalRingHom, map_sum (Polynomial.evalRingHom (b j))]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, M, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hQ0 : Q = 0 := by
    by_contra hne
    have hcard := Polynomial.card_le_natDegree_of_injOn_eval_eq_zero (s := Finset.univ)
      hne hb.injOn fun j _ => hQ_eval j
    have hdeg : Q.natDegree < n := by nat_degree
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  ext r
  have hcoeff := congrArg (fun f : Polynomial L => f.coeff (n - 1 - r.val)) hQ0
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single r] at hcoeff
  · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left (pow_ne_zero _ (by simp))
  · intro r' _ hr'
    have hne : n - 1 - r.val ≠ n - 1 - r'.val := fun heq => hr' (Fin.ext (by omega))
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]
  · exact fun hmem => absurd (Finset.mem_univ r) hmem

/-- **Strassen's `n! ≤ 2 ^ nonscalarMulCost` bound for multipoint polynomial evaluation**: any
arithmetic circuit over an integral domain `K` evaluating `∏ i, (a j - X i)` at `n` distinct
points `a 0, …, a (n - 1)` uses at least `log₂(n!)` nonscalar multiplications. -/
theorem Circuit.factorial_le_two_pow_nonscalarMulCost_of_prodSubEval {K : Type*} [CommRing K]
    [IsDomain K] {n m : ℕ} (c : Circuit (arithSignature K) n m) (f : Fin n → Fin m)
    (a : Fin n → K) (ha : Function.Injective a)
    (hc : ∀ j, c.polynomial (f j) = ∏ i : Fin n, (C (a j) - X i)) :
    Nat.factorial n ≤ 2 ^ c.nonscalarMulCost := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.one_le_two_pow
  let L := FractionRing K
  let φ : K →+* L := algebraMap K L
  let cL := c.mapOp (ArithOp.map φ)
  let p (j : Fin n) : MvPolynomial (Fin n) L := cL.polynomial (f j)
  have hp_eq (j : Fin n) : p j = ∏ i : Fin n, (C (φ (a j)) - X i) := by
    dsimp only [p, cL]
    rw [c.polynomial_mapOp_ringHom φ (f j), hc j, map_prod]
    exact Finset.prod_congr rfl fun _ _ => by simp
  let M : Matrix (Fin n) (Fin n) L :=
    Matrix.of fun j r => (-1 : L) ^ (r.val + 1) * φ (a j) ^ (n - 1 - r.val)
  have hM_det : M.det ≠ 0 :=
    prodSubEvalMatrix_det_ne_zero hn (φ ∘ a) ((IsFractionRing.injective K L).comp ha)
  have h_esymm_mem (r : Fin n) : esymm (Fin n) L (r.val + 1) ∈ cL.program.graphPiece 1 := by
    have hinv := Matrix.nonsing_inv_mul M (IsUnit.mk0 _ hM_det)
    have hdecomp : esymm (Fin n) L (r.val + 1) =
        ∑ j : Fin n, (M⁻¹ r j) • (p j - C (φ (a j) ^ n)) := by
      have hrhs : ∑ j : Fin n, (M⁻¹ r j) • (p j - C (φ (a j) ^ n)) =
          ∑ k : Fin n, (∑ j : Fin n, M⁻¹ r j * M j k) • esymm (Fin n) L (k.val + 1) := by
        simp_rw [hp_eq, prod_C_sub_X_eq_sum_esymm, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul]
        rfl
      rw [hrhs, Finset.sum_eq_single r]
      · have hid := congrFun (congrFun hinv r) r
        rw [Matrix.mul_apply, Matrix.one_apply] at hid; simp [hid]
      · intro k _ hkr
        have hid := congrFun (congrFun hinv r) k
        rw [Matrix.mul_apply, Matrix.one_apply] at hid; simp [hid, Ne.symm hkr]
      · exact fun hmem => absurd (Finset.mem_univ r) hmem
    rw [hdecomp]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    refine Submodule.sub_mem _ (cL.polynomial_mem_graphPiece_one (f j)) ?_
    rw [← mul_one (C (φ (a j) ^ n)), ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Algebra.subset_adjoin ⟨1, Or.inl rfl, rfl⟩)
  exact (cL.factorial_le_two_pow_nonscalarMulCost_of_esymm_mem h_esymm_mem).trans
    (Nat.pow_le_pow_right (by omega) (c.nonscalarMulCost_mapOp_le φ))

private theorem exists_injective_of_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L] :
    ∀ N : ℕ, ∃ z : Fin N → L, Function.Injective z
  | 0 => ⟨Fin.elim0, fun a => a.elim0⟩
  | 1 => ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  | N + 2 => by
    obtain ⟨z, hz⟩ := exists_injective_of_isAlgClosed (L := L) (N + 1)
    let P : Polynomial L := (∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (z i))) + 1
    have hprod_mon : (∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (z i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hprod_deg : (∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (z i))).natDegree =
        N + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      simp
    have hdeg : P.natDegree = N + 1 := by
      dsimp only [P]
      rw [← Polynomial.C_1, Polynomial.natDegree_add_C, hprod_deg]
    have hP_deg : P.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hdeg
        omega), hdeg]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root P hP_deg
    rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_prod] at hw
    have hne (i : Fin (N + 1)) : w ≠ z i := by
      intro hwi
      have h0 : ∏ j : Fin (N + 1), Polynomial.eval w (Polynomial.X - Polynomial.C (z j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hwi])
      rw [h0, zero_add] at hw
      exact one_ne_zero hw
    refine ⟨Fin.snoc z w, fun a b hab => ?_⟩
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact False.elim (hne b hab)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact False.elim (hne a hab.symm)
      | cast b =>
        simp only [Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (hz hab)

private theorem esymm_jacobian_det_ne_zero {L : Type*} [Field L] {m : ℕ}
    (w : Fin m → L) (hw : Function.Injective w) :
    Matrix.det (fun i j : Fin m =>
      MvPolynomial.eval w (pderiv j (esymm (Fin m) L (i.val + 1)))) ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hdet : Matrix.det (fun i j : Fin 0 =>
        MvPolynomial.eval w (pderiv j (esymm (Fin 0) L (i.val + 1)))) = 1 :=
      Matrix.det_fin_zero
    rw [hdet]
    exact one_ne_zero
  let J : Matrix (Fin m) (Fin m) L :=
    Matrix.of fun i j => MvPolynomial.eval w (pderiv j (esymm (Fin m) L (i.val + 1)))
  let V : Matrix (Fin m) (Fin m) L := Matrix.of fun r j => (-w j) ^ (m - 1 - r.val)
  have hJV : J.transpose * V =
      Matrix.diagonal fun i : Fin m => ∏ s ∈ Finset.univ.erase i, (w s - w i) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hterm (r : Fin m) :
        J.transpose i r * V r j =
          (∏ s ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (w s))).coeff (m - 1 - r.val) *
            (-w j) ^ (m - 1 - r.val) := by
      dsimp only [J, V, Matrix.transpose_apply, Matrix.of_apply]
      congr 1
      have haev := aeval_pderiv_esymm (R := L) (S := L) (n := m) (k := r.val + 1)
        (Nat.succ_le_succ (Nat.zero_le _)) r.isLt i w
      have hsub : m - (r.val + 1) = m - 1 - r.val := by omega
      simp only [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id,
        hsub] at haev
      exact haev
    simp_rw [hterm]
    let Q := ∏ s ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (w s))
    have hQ_deg : Q.natDegree ≤ m - 1 := by nat_degree
    have hsum_Q : ∑ r : Fin m,
        Q.coeff (m - 1 - r.val) * (-w j) ^ (m - 1 - r.val) = Q.eval (-w j) := by
      let rev : Fin m ≃ Fin m := Fin.revPerm
      rw [← Equiv.sum_comp rev fun r => Q.coeff (m - 1 - r.val) * (-w j) ^ (m - 1 - r.val)]
      have hterm' (r : Fin m) :
          Q.coeff (m - 1 - (rev r).val) * (-w j) ^ (m - 1 - (rev r).val) =
            Q.coeff r.val * (-w j) ^ r.val := by
        have hlt := r.isLt
        have hsub : m - 1 - (rev r).val = r.val := by
          simp only [rev, Fin.revPerm_apply, Fin.val_rev]
          omega
        rw [hsub]
      simp_rw [hterm']
      rw [Fin.sum_univ_eq_sum_range (fun t => Q.coeff t * (-w j) ^ t) m]
      have hm_succ : m = (m - 1).succ := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [hm_succ]
      rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hQ_deg)]
    rw [hsum_Q]
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    simp_rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hneg_add (s : Fin m) : -w j + w s = w s - w j := by ring
    simp_rw [hneg_add]
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
        (sub_self (w j))
  have hdiag_det : (J.transpose * V).det ≠ 0 := by
    rw [hJV, Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun s hs => ?_
    rw [Finset.mem_erase] at hs
    exact sub_ne_zero.mpr fun heq => hs.1 (hw heq)
  rw [Matrix.det_mul, Matrix.det_transpose] at hdiag_det
  exact left_ne_zero_of_mul hdiag_det

private def esymmSpecRho {L : Type*} [Zero L] [One L] {n k : ℕ}
    (a : Fin (min k (n - k)) → L) : Fin n → Fin (min k (n - k)) ⊕ L := fun i =>
  let m0 := min k (n - k)
  if hi : i.val < m0 then .inl ⟨i.val, hi⟩
  else if k ≤ n - k then
    if hi2 : i.val < 2 * m0 - 1 then .inr (a ⟨i.val - m0, by omega⟩)
    else .inr 0
  else
    if hi2 : i.val < 2 * m0 then .inr (a ⟨i.val - m0, by omega⟩)
    else if i.val = 2 * m0 then .inr 0
    else .inr 1

private def esymmSpecPick {n k : ℕ} (hk2 : k < n) : Fin (min k (n - k)) → Fin (n + 1) := fun b =>
  let m0 := min k (n - k)
  have hm0_k : m0 ≤ k := min_le_left _ _
  have hm0_nk : m0 ≤ n - k := min_le_right _ _
  if k ≤ n - k then
    if b.val = 0 then 0
    else (⟨m0 + (b.val - 1), by omega⟩ : Fin n).succ
  else (⟨m0 + b.val, by omega⟩ : Fin n).succ

private noncomputable def esymmSpecG {L : Type*} [CommRing L] {n k : ℕ}
    (a : Fin (min k (n - k)) → L) (b : Fin (min k (n - k))) : Polynomial L :=
  let m0 := min k (n - k)
  if k ≤ n - k then
    if hb0 : b.val = 0 then
      ∏ u : Fin (m0 - 1), (Polynomial.X + Polynomial.C (a ⟨u.val, by omega⟩))
    else
      ∏ u ∈ Finset.univ.erase (⟨b.val - 1, by omega⟩ : Fin (m0 - 1)),
        (Polynomial.X + Polynomial.C (a ⟨u.val, by omega⟩))
  else
    Polynomial.X * (Polynomial.X + 1) ^ (n - (2 * m0 + 1)) *
      ∏ u ∈ Finset.univ.erase b, (Polynomial.X + Polynomial.C (a u))

private noncomputable def esymmSpecMatrix {L : Type*} [CommRing L] {n k : ℕ}
    (a : Fin (min k (n - k)) → L) : Matrix (Fin (min k (n - k))) (Fin (min k (n - k))) L :=
  Matrix.of fun b r =>
    if k ≤ n - k then (esymmSpecG (n := n) (k := k) a b).coeff r.val
    else (esymmSpecG (n := n) (k := k) a b).coeff (r.val + 1)

private theorem card_fin_eq_sub {n : ℕ} (S : Finset (Fin n)) (lo : ℕ)
    (hS : ∀ i : Fin n, i ∈ S ↔ lo ≤ i.val) : S.card = n - lo := by
  let fVal : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  rw [← Finset.card_map fVal]
  have himg : Finset.map fVal S = Finset.Ico lo n := by
    ext t
    simp only [Finset.mem_map, fVal, Function.Embedding.coeFn_mk, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(hS i).mp hi, i.isLt⟩
    · rintro ⟨ht1, ht2⟩
      exact ⟨⟨t, ht2⟩, (hS ⟨t, ht2⟩).mpr ht1, rfl⟩
  rw [himg, Nat.card_Ico]

private theorem prod_fin_shift_eq {R : Type*} [CommMonoid R] {n m0 d : ℕ}
    (hd : m0 + d ≤ n) (S : Finset (Fin n)) (T : Finset (Fin d))
    (f : Fin n → R) (g : Fin d → R)
    (hS : ∀ i : Fin n, i ∈ S → m0 ≤ i.val ∧ i.val < m0 + d)
    (hmem : ∀ i (hi : i ∈ S), (⟨i.val - m0, by have := hS i hi; omega⟩ : Fin d) ∈ T)
    (hsurj : ∀ u ∈ T, (⟨m0 + u.val, by omega⟩ : Fin n) ∈ S)
    (heq : ∀ i (hi : i ∈ S), f i = g ⟨i.val - m0, by have := hS i hi; omega⟩) :
    ∏ i ∈ S, f i = ∏ u ∈ T, g u := by
  refine Finset.prod_bij (fun i hi => ⟨i.val - m0, by have := hS i hi; omega⟩) hmem ?_ ?_ heq
  · intro i₁ hi₁ i₂ hi₂ h
    have h1 := hS i₁ hi₁
    have h2 := hS i₂ hi₂
    have hv := congrArg Fin.val h
    dsimp at hv
    exact Fin.ext (by omega)
  · intro u hu
    refine ⟨⟨m0 + u.val, by omega⟩, hsurj u hu, ?_⟩
    ext
    simp

private theorem esymmSpec_prod_head {L : Type*} [Field L] {n k : ℕ} (hk2 : k < n)
    (a : Fin (min k (n - k)) → L) (s : Finset (Fin n))
    (hs : ∀ r : Fin (min k (n - k)), (⟨r.val, lt_of_lt_of_le r.isLt
      ((min_le_left k (n - k)).trans hk2.le)⟩ : Fin n) ∈ s) :
    let m0 := min k (n - k)
    let evalY : Fin n → MvPolynomial (Fin m0) L :=
      fun i => Sum.elim X (fun v => C v) (esymmSpecRho (n := n) (k := k) a i)
    ∏ i ∈ s with i.val < m0, (Polynomial.X + Polynomial.C (evalY i)) =
      ∏ r : Fin m0, (Polynomial.X + Polynomial.C (X r : MvPolynomial (Fin m0) L)) := by
  intro m0 evalY
  have hm0_le : m0 ≤ n := (min_le_left k (n - k)).trans hk2.le
  refine Finset.prod_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro i₁ _ i₂ _ heq
    have h := Fin.ext_iff.mp heq
    dsimp at h
    exact Fin.ext h
  · intro r _
    exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hm0_le⟩, Finset.mem_filter.mpr ⟨hs r, r.isLt⟩, rfl⟩
  · intro i hi
    have hi_lt : i.val < m0 := (Finset.mem_filter.mp hi).2
    have hρ : esymmSpecRho (n := n) (k := k) a i = Sum.inl ⟨i.val, hi_lt⟩ := by
      dsimp only [esymmSpecRho]
      rw [dite_eq_left hi_lt]
    simp [evalY, hρ]

private theorem esymmSpec_prod_mid {L : Type*} [Field L] {n k d : ℕ}
    (a : Fin (min k (n - k)) → L) (hd_le : d ≤ min k (n - k)) (hd_n : min k (n - k) + d ≤ n)
    (U : Finset (Fin n)) (T : Finset (Fin d))
    (hmem : ∀ (i : Fin n) (hi : i ∈ (U.filter fun i : Fin n => ¬ i.val < min k (n - k)).filter
      (fun i => i.val < min k (n - k) + d)),
      (⟨i.val - min k (n - k),
        Nat.sub_lt_left_of_lt_add (not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
          (Finset.mem_filter.mp hi).2⟩ : Fin d) ∈ T)
    (hsurj : ∀ u ∈ T, (⟨min k (n - k) + u.val, by omega⟩ : Fin n) ∈ U)
    (hrho : ∀ (i : Fin n) (h1 : ¬ i.val < min k (n - k)) (h2 : i.val < min k (n - k) + d),
      esymmSpecRho (n := n) (k := k) a i =
        .inr (a ⟨i.val - min k (n - k),
          lt_of_lt_of_le (Nat.sub_lt_left_of_lt_add (not_lt.mp h1) h2) hd_le⟩)) :
    let m0 := min k (n - k)
    let evalY : Fin n → MvPolynomial (Fin m0) L :=
      fun i => Sum.elim X (fun v => C v) (esymmSpecRho (n := n) (k := k) a i)
    ∏ i ∈ (U.filter fun i : Fin n => ¬ i.val < m0).filter (fun i => i.val < m0 + d),
        (Polynomial.X + Polynomial.C (evalY i)) =
      Polynomial.map (C : L →+* MvPolynomial (Fin m0) L)
        (∏ u ∈ T, (Polynomial.X + Polynomial.C (a ⟨u.val, lt_of_lt_of_le u.isLt hd_le⟩))) := by
  intro m0 evalY
  rw [Polynomial.map_prod]
  refine prod_fin_shift_eq (m0 := m0) (d := d) hd_n _ _ _ _ ?_ (fun i hi => hmem i hi) ?_ ?_
  · intro i hi
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have h2 := (Finset.mem_filter.mp hi).2
    omega
  · intro u hu
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hsurj u hu, by dsimp; omega⟩, by dsimp; omega⟩
  · intro i hi
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have h2 := (Finset.mem_filter.mp hi).2
    simp only [evalY, hrho i h1 h2, Sum.elim_inr, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C]
    rfl

private theorem esymmSpec_prod_mid_erase {L : Type*} [Field L] {n k d : ℕ}
    (a : Fin (min k (n - k)) → L) (hd_le : d ≤ min k (n - k)) (hd_n : min k (n - k) + d ≤ n)
    (u0 : Fin d)
    (hrho : ∀ (i : Fin n) (h1 : ¬ i.val < min k (n - k)) (h2 : i.val < min k (n - k) + d),
      esymmSpecRho (n := n) (k := k) a i =
        .inr (a ⟨i.val - min k (n - k),
          lt_of_lt_of_le (Nat.sub_lt_left_of_lt_add (not_lt.mp h1) h2) hd_le⟩)) :
    let m0 := min k (n - k)
    let bidx : Fin n := ⟨m0 + u0.val, by omega⟩
    let evalY : Fin n → MvPolynomial (Fin m0) L :=
      fun i => Sum.elim X (fun v => C v) (esymmSpecRho (n := n) (k := k) a i)
    ∏ i ∈ ((Finset.univ.erase bidx).filter fun i : Fin n => ¬ i.val < m0).filter
        (fun i => i.val < m0 + d), (Polynomial.X + Polynomial.C (evalY i)) =
      Polynomial.map (C : L →+* MvPolynomial (Fin m0) L)
        (∏ u ∈ Finset.univ.erase u0,
          (Polynomial.X + Polynomial.C (a ⟨u.val, lt_of_lt_of_le u.isLt hd_le⟩))) := by
  intro m0 bidx evalY
  refine esymmSpec_prod_mid a hd_le hd_n (Finset.univ.erase bidx) (Finset.univ.erase u0) ?_ ?_ hrho
  · intro i hi
    have hne := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    refine Finset.mem_erase.mpr ⟨fun heq => hne (Fin.ext ?_), Finset.mem_univ _⟩
    have hv := congrArg Fin.val heq; dsimp [bidx] at hv ⊢; omega
  · intro u hu
    have hne := (Finset.mem_erase.mp hu).1
    refine Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne ?_, Finset.mem_univ _⟩
    dsimp [bidx]; intro heq; exact hne (Fin.ext (by omega))

private theorem esymmSpec_coeff_eq_le {L : Type*} [Field L] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < n) (hk_le : k ≤ n - k) (a : Fin (min k (n - k)) → L)
    (d : Circuit (arithSignature L) n (n + 1))
    (hd0 : d.polynomial 0 = esymm (Fin n) L k)
    (hds : ∀ i : Fin n, d.polynomial i.succ = pderiv i (esymm (Fin n) L k))
    (b : Fin (min k (n - k))) :
    let m0 := min k (n - k)
    let c' := (d.comapOutputs (esymmSpecPick hk2)).comp
      (Arithmetic.projectionCircuit (esymmSpecRho (n := n) (k := k) a))
    c'.polynomial b =
      ((∏ r : Fin m0, (Polynomial.X + Polynomial.C (X r : MvPolynomial (Fin m0) L))) *
        Polynomial.map (C : L →+* MvPolynomial (Fin m0) L)
          (esymmSpecG (n := n) (k := k) a b)).coeff (m0 - 1) := by
  intro m0 c'
  let S := MvPolynomial (Fin m0) L
  let evalY : Fin n → S := fun i => Sum.elim X (fun v => C v) (esymmSpecRho (n := n) (k := k) a i)
  have hm0_eq : m0 = k := min_eq_left hk_le
  have h2m0_eq : m0 + (m0 - 1) = 2 * m0 - 1 := by omega
  have hrho_mid : ∀ (i : Fin n) (h1 : ¬ i.val < m0) (h2 : i.val < m0 + (m0 - 1)),
      esymmSpecRho (n := n) (k := k) a i =
        .inr (a ⟨i.val - m0,
          lt_of_lt_of_le (Nat.sub_lt_left_of_lt_add (not_lt.mp h1) h2) (Nat.sub_le m0 1)⟩) := by
    intro i h1 h2
    dsimp only [esymmSpecRho]
    rw [dite_eq_right h1, ite_eq_left hk_le, dite_eq_left (by omega)]
  have hc'_poly : c'.polynomial b = aeval evalY (d.polynomial (esymmSpecPick hk2 b)) :=
    Arithmetic.polynomial_comp_projectionCircuit (d.comapOutputs (esymmSpecPick hk2)) _ b
  have hB_of (U : Finset (Fin n)) (hU : ∀ i : Fin n, 2 * m0 - 1 ≤ i.val → i ∈ U) :
      ∏ i ∈ (U.filter fun i : Fin n => ¬ i.val < m0).filter
          (fun i => ¬ i.val < 2 * m0 - 1), (Polynomial.X + Polynomial.C (evalY i)) =
        Polynomial.X ^ (n - (2 * m0 - 1)) := by
    have hterm : ∀ i ∈ (U.filter fun i : Fin n => ¬ i.val < m0).filter
        (fun i => ¬ i.val < 2 * m0 - 1), Polynomial.X + Polynomial.C (evalY i) = Polynomial.X := by
      intro i hi
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have h2 := (Finset.mem_filter.mp hi).2
      have hρ : esymmSpecRho (n := n) (k := k) a i = .inr 0 := by
        dsimp only [esymmSpecRho]
        rw [dite_eq_right h1, ite_eq_left hk_le, dite_eq_right h2]
      simp [evalY, hρ]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    congr 1
    refine card_fin_eq_sub _ (2 * m0 - 1) fun i => ?_
    simp only [Finset.mem_filter, not_lt]
    exact ⟨fun ⟨⟨_, _⟩, h2⟩ => h2, fun h => ⟨⟨hU i h, by omega⟩, h⟩⟩
  have hdeg_split : n - k = (m0 - 1) + (n - (2 * m0 - 1)) := by omega
  have hfinish (U : Finset (Fin n))
      (hU_head : ∀ r : Fin m0,
        (⟨r.val, lt_of_lt_of_le r.isLt ((min_le_left k (n - k)).trans hk2.le)⟩ : Fin n) ∈ U)
      (hU_tail : ∀ i : Fin n, 2 * m0 - 1 ≤ i.val → i ∈ U)
      (hA : ∏ i ∈ (U.filter fun i : Fin n => ¬ i.val < m0).filter (fun i => i.val < 2 * m0 - 1),
          (Polynomial.X + Polynomial.C (evalY i)) =
        Polynomial.map (C : L →+* S) (esymmSpecG (n := n) (k := k) a b)) :
      (∏ i ∈ U, (Polynomial.X + Polynomial.C (evalY i))).coeff (n - k) =
        ((∏ r : Fin m0, (Polynomial.X + Polynomial.C (X r : S))) *
          Polynomial.map (C : L →+* S) (esymmSpecG (n := n) (k := k) a b)).coeff (m0 - 1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not U fun i => i.val < m0,
      esymmSpec_prod_head hk2 a U hU_head,
      ← Finset.prod_filter_mul_prod_filter_not (U.filter fun i : Fin n => ¬ i.val < m0)
        fun i => i.val < 2 * m0 - 1,
      hA, hB_of U hU_tail, ← mul_assoc]
    exact Eq.trans (congrArg _ hdeg_split) (Polynomial.coeff_mul_X_pow _ _ _)
  by_cases hb0 : b.val = 0
  · have hpick : esymmSpecPick hk2 b = 0 := by
      dsimp only [esymmSpecPick]
      rw [ite_eq_left hk_le, ite_eq_left hb0]
    rw [hc'_poly, hpick, hd0]
    have hev : aeval evalY (esymm (Fin n) L k) =
        (∏ i : Fin n, (Polynomial.X + Polynomial.C (evalY i))).coeff (n - k) := by
      have hp := coeff_prod_X_add_C (Finset.univ : Finset (Fin n)) evalY (k := k)
        (by rw [Finset.card_fin]; exact hk2.le)
      rw [Finset.card_fin] at hp
      rw [hp, esymm, map_sum]
      simp_rw [map_prod, aeval_X]
    rw [hev]
    refine hfinish Finset.univ (fun _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_
    dsimp only [esymmSpecG]
    rw [ite_eq_left hk_le, dite_eq_left hb0, ← h2m0_eq]
    exact esymmSpec_prod_mid a (Nat.sub_le m0 1) (by omega) Finset.univ Finset.univ
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) hrho_mid
  · let u0 : Fin (m0 - 1) := ⟨b.val - 1, by omega⟩
    let bidx : Fin n := ⟨m0 + u0.val, by omega⟩
    have hpick : esymmSpecPick hk2 b = bidx.succ := by
      dsimp only [esymmSpecPick, bidx, u0]
      rw [ite_eq_left hk_le, ite_eq_right hb0]
    rw [hc'_poly, hpick, hds, aeval_pderiv_esymm hk1 hk2.le]
    refine hfinish (Finset.univ.erase bidx)
      (fun r => Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [bidx]; omega), Finset.mem_univ _⟩)
      (fun i hi => Finset.mem_erase.mpr
        ⟨Fin.ne_of_val_ne (by dsimp [bidx, u0]; omega), Finset.mem_univ _⟩) ?_
    dsimp only [esymmSpecG]
    rw [ite_eq_left hk_le, dite_eq_right hb0, ← h2m0_eq]
    exact esymmSpec_prod_mid_erase a (Nat.sub_le m0 1) (by omega) u0 hrho_mid

private theorem esymmSpec_coeff_eq_gt {L : Type*} [Field L] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < n) (hk_gt : ¬ k ≤ n - k) (a : Fin (min k (n - k)) → L)
    (d : Circuit (arithSignature L) n (n + 1))
    (hds : ∀ i : Fin n, d.polynomial i.succ = pderiv i (esymm (Fin n) L k))
    (b : Fin (min k (n - k))) :
    let m0 := min k (n - k)
    let c' := (d.comapOutputs (esymmSpecPick hk2)).comp
      (Arithmetic.projectionCircuit (esymmSpecRho (n := n) (k := k) a))
    c'.polynomial b =
      ((∏ r : Fin m0, (Polynomial.X + Polynomial.C (X r : MvPolynomial (Fin m0) L))) *
        Polynomial.map (C : L →+* MvPolynomial (Fin m0) L)
          (esymmSpecG (n := n) (k := k) a b)).coeff m0 := by
  intro m0 c'
  let S := MvPolynomial (Fin m0) L
  let evalY : Fin n → S := fun i => Sum.elim X (fun v => C v) (esymmSpecRho (n := n) (k := k) a i)
  have hm0_eq : m0 = n - k := min_eq_right (le_of_not_ge hk_gt)
  have h2m0_lt : 2 * m0 < n := by omega
  have h2m0_eq : m0 + m0 = 2 * m0 := by omega
  let bidx : Fin n := ⟨m0 + b.val, by omega⟩
  have hpick : esymmSpecPick hk2 b = bidx.succ := by
    dsimp only [esymmSpecPick, bidx]; rw [ite_eq_right hk_gt]
  have hc'_poly : c'.polynomial b = aeval evalY (d.polynomial (esymmSpecPick hk2 b)) :=
    Arithmetic.polynomial_comp_projectionCircuit (d.comapOutputs (esymmSpecPick hk2)) _ b
  rw [hc'_poly, hpick, hds, aeval_pderiv_esymm hk1 hk2.le,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase bidx) fun i => i.val < m0,
    esymmSpec_prod_head hk2 a (Finset.univ.erase bidx) fun r =>
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [bidx]; omega), Finset.mem_univ _⟩,
    ← Finset.prod_filter_mul_prod_filter_not
      ((Finset.univ.erase bidx).filter fun i => ¬ i.val < m0) fun i => i.val < 2 * m0,
    ← Finset.prod_filter_mul_prod_filter_not
      (((Finset.univ.erase bidx).filter fun i => ¬ i.val < m0).filter fun i => ¬ i.val < 2 * m0)
      fun i => i.val = 2 * m0]
  have hA : ∏ i ∈ ((Finset.univ.erase bidx).filter fun i => ¬ i.val < m0).filter
      (fun i => i.val < 2 * m0), (Polynomial.X + Polynomial.C (evalY i)) =
      Polynomial.map (C : L →+* S)
        (∏ u ∈ Finset.univ.erase b, (Polynomial.X + Polynomial.C (a u))) := by
    rw [← h2m0_eq]
    refine esymmSpec_prod_mid_erase a le_rfl (by omega) b fun i h1 h2 => ?_
    dsimp only [esymmSpecRho]; rw [dite_eq_right h1, ite_eq_right hk_gt, dite_eq_left (by omega)]
  have hZ : ∏ i ∈ (((Finset.univ.erase bidx).filter fun i => ¬ i.val < m0).filter
      (fun i => ¬ i.val < 2 * m0)).filter (fun i => i.val = 2 * m0),
      (Polynomial.X + Polynomial.C (evalY i)) = Polynomial.X := by
    let zidx : Fin n := ⟨2 * m0, h2m0_lt⟩
    have hsing : (((Finset.univ.erase bidx).filter fun i => ¬ i.val < m0).filter
        (fun i => ¬ i.val < 2 * m0)).filter (fun i => i.val = 2 * m0) = {zidx} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_singleton, Fin.ext_iff]
      exact ⟨fun ⟨⟨⟨_, _⟩, _⟩, h⟩ => h, fun h => by
        dsimp [zidx] at h
        exact ⟨⟨⟨Fin.ne_of_val_ne (by dsimp [bidx]; omega), by omega⟩, by omega⟩, h⟩⟩
    rw [hsing, Finset.prod_singleton]
    have hρ : esymmSpecRho (n := n) (k := k) a zidx = .inr 0 := by
      dsimp only [esymmSpecRho, zidx]
      rw [dite_eq_right (by omega : ¬ 2 * m0 < m0), ite_eq_right hk_gt,
        dite_eq_right (by omega : ¬ 2 * m0 < 2 * m0), ite_eq_left rfl]
    simp [evalY, hρ]
  have hO : ∏ i ∈ (((Finset.univ.erase bidx).filter fun i => ¬ i.val < m0).filter
      (fun i => ¬ i.val < 2 * m0)).filter (fun i => ¬ i.val = 2 * m0),
      (Polynomial.X + Polynomial.C (evalY i)) =
      Polynomial.map (C : L →+* S) ((Polynomial.X + 1) ^ (n - (2 * m0 + 1))) := by
    have hterm : ∀ i ∈ (((Finset.univ.erase bidx).filter fun i => ¬ i.val < m0).filter
        (fun i => ¬ i.val < 2 * m0)).filter (fun i => ¬ i.val = 2 * m0),
        Polynomial.X + Polynomial.C (evalY i) = Polynomial.X + 1 := by
      intro i hi
      have hi1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).2
      have hi2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hi3 := (Finset.mem_filter.mp hi).2
      have hρ : esymmSpecRho (n := n) (k := k) a i = .inr 1 := by
        dsimp only [esymmSpecRho]
        rw [dite_eq_right hi1, ite_eq_right hk_gt, dite_eq_right hi2, ite_eq_right hi3]
      simp [evalY, hρ]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    have hcard : ((((Finset.univ.erase bidx).filter fun i => ¬ i.val < m0).filter
        (fun i => ¬ i.val < 2 * m0)).filter (fun i => ¬ i.val = 2 * m0)).card =
        n - (2 * m0 + 1) := by
      refine card_fin_eq_sub _ (2 * m0 + 1) fun i => ?_
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, not_lt]
      exact ⟨fun ⟨⟨⟨_, _⟩, h2⟩, h3⟩ => by omega,
        fun h => ⟨⟨⟨Fin.ne_of_val_ne (by dsimp [bidx]; omega), by omega⟩, by omega⟩, by omega⟩⟩
    rw [hcard, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  rw [hA, hZ, hO]
  have hG_map : Polynomial.map (C : L →+* S) (esymmSpecG (n := n) (k := k) a b) =
      Polynomial.map (C : L →+* S)
        (∏ u ∈ Finset.univ.erase b, (Polynomial.X + Polynomial.C (a u))) *
        (Polynomial.X * Polynomial.map (C : L →+* S)
          ((Polynomial.X + 1) ^ (n - (2 * m0 + 1)))) := by
    dsimp only [esymmSpecG]
    rw [ite_eq_right hk_gt, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X]
    ring
  rw [← hG_map]
  exact congrArg _ hm0_eq.symm

private theorem esymmSpec_linear_comb {L : Type*} [Field L] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < n) (a : Fin (min k (n - k)) → L)
    (d : Circuit (arithSignature L) n (n + 1))
    (hd0 : d.polynomial 0 = esymm (Fin n) L k)
    (hds : ∀ i : Fin n, d.polynomial i.succ = pderiv i (esymm (Fin n) L k))
    (b : Fin (min k (n - k))) :
    let m0 := min k (n - k)
    let c' := (d.comapOutputs (esymmSpecPick hk2)).comp
      (Arithmetic.projectionCircuit (esymmSpecRho (n := n) (k := k) a))
    c'.polynomial b =
      ∑ r : Fin m0, esymmSpecMatrix (n := n) (k := k) a b r • esymm (Fin m0) L (r.val + 1) := by
  intro m0 c'
  let S := MvPolynomial (Fin m0) L
  let F_U : Polynomial S := ∏ r : Fin m0, (Polynomial.X + Polynomial.C (X r : S))
  let t_target : ℕ := if k ≤ n - k then m0 - 1 else m0
  have hm0_pos : 1 ≤ m0 := le_min hk1 (Nat.sub_pos_of_lt hk2)
  have hFU_eq : F_U = ∑ t ∈ Finset.range (m0 + 1),
      Polynomial.C (esymm (Fin m0) L t) * Polynomial.X ^ (m0 - t) := by
    dsimp only [F_U]
    have h := prod_X_add_C_eq (Finset.univ : Finset (Fin m0)) (fun r => (X r : S))
    simpa [Finset.card_fin, esymm] using h
  have hc'_coeff : c'.polynomial b =
      (F_U * Polynomial.map (C : L →+* S) (esymmSpecG (n := n) (k := k) a b)).coeff t_target := by
    by_cases hk_le : k ≤ n - k
    · dsimp only [t_target]
      rw [ite_eq_left hk_le]
      exact esymmSpec_coeff_eq_le hk1 hk2 hk_le a d hd0 hds b
    · dsimp only [t_target]
      rw [ite_eq_right hk_le]
      exact esymmSpec_coeff_eq_gt hk1 hk2 hk_le a d hds b
  rw [hc'_coeff, hFU_eq, Finset.sum_mul, Polynomial.finsetSum_coeff]
  have hterm (t : ℕ) :
      (Polynomial.C (esymm (Fin m0) L t) * Polynomial.X ^ (m0 - t) *
        Polynomial.map (C : L →+* S) (esymmSpecG (n := n) (k := k) a b)).coeff t_target =
      if m0 - t ≤ t_target then
        ((esymmSpecG (n := n) (k := k) a b).coeff (t_target - (m0 - t))) • esymm (Fin m0) L t
      else 0 := by
    rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ (m0 - t)),
      Polynomial.coeff_mul_X_pow']
    split_ifs with hle
    · rw [Polynomial.coeff_map, mul_comm, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    · simp
  rw [Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_range_succ']
  have ht0 : (if m0 - 0 ≤ t_target then
      ((esymmSpecG (n := n) (k := k) a b).coeff (t_target - (m0 - 0))) • esymm (Fin m0) L 0
      else 0) = 0 := by
    by_cases hk_le : k ≤ n - k
    · have hnot : ¬ m0 ≤ t_target := by
        dsimp only [t_target]
        rw [ite_eq_left hk_le]
        omega
      simp only [Nat.sub_zero, hnot, ↓reduceIte]
    · have hcoeff0 : (esymmSpecG (n := n) (k := k) a b).coeff 0 = 0 := by
        dsimp only [esymmSpecG]
        rw [ite_eq_right hk_le, mul_assoc, Polynomial.coeff_X_mul_zero]
      have ht_val : t_target = m0 := by
        dsimp only [t_target]
        rw [ite_eq_right hk_le]
      rw [ht_val]
      simp [hcoeff0]
  rw [ht0, add_zero, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hle : m0 - (r.val + 1) ≤ t_target := by
    dsimp only [t_target]
    split_ifs <;> omega
  simp only [hle, ↓reduceIte]
  congr 1
  dsimp only [esymmSpecMatrix, Matrix.of_apply]
  split_ifs with hk_le
  · have hidx : t_target - (m0 - (r.val + 1)) = r.val := by
      dsimp only [t_target]
      rw [ite_eq_left hk_le]
      omega
    rw [hidx]
  · have hidx : t_target - (m0 - (r.val + 1)) = r.val + 1 := by
      dsimp only [t_target]
      rw [ite_eq_right hk_le]
      omega
    rw [hidx]

private theorem esymmSpecMatrix_det_ne_zero_le {L : Type*} [Field L] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < n) (hk_le : k ≤ n - k)
    (a : Fin (min k (n - k)) → L) (ha : Function.Injective a) :
    (esymmSpecMatrix (n := n) (k := k) a).det ≠ 0 := by
  let m0 := min k (n - k)
  have hm0_pos : 1 ≤ m0 := le_min hk1 (Nat.sub_pos_of_lt hk2)
  refine det_ne_zero_of_vecMul_eq_zero _ fun μ hμ => ?_
  let Rpoly : Polynomial L := ∑ b : Fin m0, Polynomial.C (μ b) * esymmSpecG (n := n) (k := k) a b
  have hR_coeff : ∀ r : Fin m0, Rpoly.coeff r.val = 0 := fun r => by
    have hr := congrFun hμ r
    dsimp only [Rpoly]
    rw [Polynomial.finsetSum_coeff]
    simpa [esymmSpecMatrix, hk_le, Matrix.vecMul, dotProduct] using hr
  have hG_deg (b : Fin m0) : (esymmSpecG (n := n) (k := k) a b).natDegree ≤ m0 - 1 := by
    dsimp only [esymmSpecG]
    rw [ite_eq_left hk_le]
    split_ifs with hb0 <;> nat_degree
  have hR_deg : Rpoly.natDegree < m0 := by nat_degree
  have hR0 : Rpoly = 0 := by
    ext t
    rw [Polynomial.coeff_zero]
    by_cases ht : t < m0
    · exact hR_coeff ⟨t, ht⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hR_deg (not_lt.mp ht))
  let b0 : Fin m0 := ⟨0, hm0_pos⟩
  have hμ0 : μ b0 = 0 := by
    have hc_top := congrArg (fun f : Polynomial L => f.coeff (m0 - 1)) hR0
    rw [Polynomial.coeff_zero] at hc_top
    dsimp only [Rpoly] at hc_top
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single b0] at hc_top
    · have hG0_mon : (esymmSpecG (n := n) (k := k) a b0).Monic := by
        dsimp only [esymmSpecG, b0]
        rw [ite_eq_left hk_le, dite_eq_left rfl]
        exact Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _
      have hG0_deg : (esymmSpecG (n := n) (k := k) a b0).natDegree = m0 - 1 := by
        dsimp only [esymmSpecG, b0]
        rw [ite_eq_left hk_le, dite_eq_left rfl,
          Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
        simp [m0]
      rw [Polynomial.coeff_C_mul, ← hG0_deg, hG0_mon.coeff_natDegree, mul_one] at hc_top
      exact hc_top
    · intro b _ hb_ne
      have hb_pos : b.val ≠ 0 := fun h => hb_ne (Fin.ext h)
      have hb_deg : (esymmSpecG (n := n) (k := k) a b).natDegree < m0 - 1 := by
        dsimp only [esymmSpecG]
        rw [ite_eq_left hk_le, dite_eq_right hb_pos]
        nat_degree
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hb_deg, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ b0) hmem
  ext b
  by_cases hb0 : b.val = 0
  · rw [show b = b0 from Fin.ext hb0, hμ0]
    rfl
  · let uidx : Fin (m0 - 1) := ⟨b.val - 1, by omega⟩
    have hev := congrArg (Polynomial.eval (-a ⟨uidx.val, by omega⟩)) hR0
    rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom,
      map_sum (Polynomial.evalRingHom (-a ⟨uidx.val, by omega⟩)), Finset.sum_eq_single b] at hev
    · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        esymmSpecG, ite_eq_left hk_le, dite_eq_right hb0, Polynomial.eval_prod] at hev
      have hne0 : ∏ u ∈ Finset.univ.erase uidx,
          Polynomial.eval (-a ⟨uidx.val, by omega⟩)
            (Polynomial.X + Polynomial.C (a ⟨u.val, by omega⟩)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
        rw [Finset.mem_erase, ne_eq, Fin.ext_iff] at hu
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        intro hzero
        have ha_eq : a ⟨u.val, by omega⟩ = a ⟨uidx.val, by omega⟩ := by
          have := eq_neg_of_add_eq_zero_right hzero
          rw [this, neg_neg]
        have hidx := Fin.ext_iff.mp (ha ha_eq)
        dsimp at hidx
        exact hu.1 hidx
      exact (mul_eq_zero.mp hev).resolve_right hne0
    · intro b' _ hb'b
      by_cases hb'0 : b'.val = 0
      · simp [show b' = b0 from Fin.ext hb'0, hμ0]
      · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          esymmSpecG, ite_eq_left hk_le, dite_eq_right hb'0, Polynomial.eval_prod]
        have hmem : uidx ∈ Finset.univ.erase (⟨b'.val - 1, by omega⟩ : Fin (m0 - 1)) :=
          Finset.mem_erase.mpr ⟨fun heq => by
            have := Fin.ext_iff.mp heq
            dsimp [uidx] at this
            exact hb'b (Fin.ext (by omega)), Finset.mem_univ _⟩
        rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ b) hmem

private theorem esymmSpecMatrix_det_ne_zero_gt {L : Type*} [Field L] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < n) (hk_gt : ¬ k ≤ n - k)
    (a : Fin (min k (n - k)) → L) (ha : Function.Injective a) :
    (esymmSpecMatrix (n := n) (k := k) a).det ≠ 0 := by
  let m0 := min k (n - k)
  have hm0_pos : 1 ≤ m0 := le_min hk1 (Nat.sub_pos_of_lt hk2)
  refine det_ne_zero_of_vecMul_eq_zero _ fun μ hμ => ?_
  let Q1 : Polynomial L := (Polynomial.X + 1) ^ (n - (2 * m0 + 1))
  let H_b : Fin m0 → Polynomial L := fun b =>
    ∏ u ∈ Finset.univ.erase b, (Polynomial.X + Polynomial.C (a u))
  let H_sum : Polynomial L := ∑ b : Fin m0, Polynomial.C (μ b) * H_b b
  have hQH : ∀ r : Fin m0, (Q1 * H_sum).coeff r.val = 0 := fun r => by
    have hr := congrFun hμ r
    dsimp only [esymmSpecMatrix, Matrix.vecMul, dotProduct, Matrix.of_apply] at hr
    simp only [hk_gt, ↓reduceIte] at hr
    have hG_eq (b : Fin m0) :
        (esymmSpecG (n := n) (k := k) a b).coeff (r.val + 1) = (Q1 * H_b b).coeff r.val := by
      dsimp only [esymmSpecG, Q1, H_b]
      rw [ite_eq_right hk_gt, mul_assoc, Polynomial.coeff_X_mul]
    have heq2 : Q1 * H_sum = ∑ b : Fin m0, Polynomial.C (μ b) * (Q1 * H_b b) := by
      sum_ring [H_sum]
    rw [heq2, Polynomial.finsetSum_coeff]
    simpa [Polynomial.coeff_C_mul, hG_eq] using hr
  have hQ1_0 : Q1.coeff 0 = 1 := by
    dsimp only [Q1]
    induction (n - (2 * m0 + 1)) with
    | zero => simp
    | succ t iht => rw [pow_succ, Polynomial.mul_coeff_zero, iht]; simp
  have hH_coeff : ∀ t < m0, H_sum.coeff t = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro htm
      have hq := hQH ⟨t, htm⟩
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, t)] at hq
      · simpa [hQ1_0] using hq
      · intro ij hij hne
        have hsum : ij.1 + ij.2 = t := Finset.mem_antidiagonal.mp hij
        have hij1 : ij.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by omega))
        rw [ih ij.2 (by omega) (by omega), mul_zero]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (zero_add t)) hmem
  have hH_deg : H_sum.natDegree < m0 := by nat_degree
  have hH0 : H_sum = 0 := by
    ext t
    rw [Polynomial.coeff_zero]
    by_cases ht : t < m0
    · exact hH_coeff t ht
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hH_deg (not_lt.mp ht))
  ext b
  have hev := congrArg (Polynomial.eval (-a b)) hH0
  rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom,
    map_sum (Polynomial.evalRingHom (-a b)), Finset.sum_eq_single b] at hev
  · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      H_b, Polynomial.eval_prod] at hev
    have hne0 : ∏ u ∈ Finset.univ.erase b,
        Polynomial.eval (-a b) (Polynomial.X + Polynomial.C (a u)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
      rw [Finset.mem_erase] at hu
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      intro hzero
      have ha_eq : a u = a b := by
        have := eq_neg_of_add_eq_zero_right hzero
        rw [this, neg_neg]
      exact hu.1 (ha ha_eq)
    exact (mul_eq_zero.mp hev).resolve_right hne0
  · intro b' _ hb'b
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      H_b, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb'b.symm, Finset.mem_univ b⟩) (by simp),
      mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ b) hmem

/-- Standalone division-free `Ω(m log m)` nonscalar multiplication lower bound for a single
elementary symmetric polynomial, where `m = min k (n - k)`. Over any integral domain `K` of
arbitrary characteristic and any `1 ≤ k < n`, any arithmetic circuit computing `esymm (Fin n) K k`
satisfies `(min k (n - k))! ≤ 2 ^ (3 * c.nonscalarMulCost)`. Note that for fixed `k` (such as
`k = 3`, where [BaurStrassen1983] eq. (16) gives `(n - 2) / 3`) this yields only a constant bound
(trivial `1 ≤ 2 ^ (3 * cost)` at `k = 1`); Corollary 2's `Ω(n log m)` bound is out of scope. -/
theorem Circuit.factorial_min_le_two_pow_three_mul_nonscalarMulCost_of_esymm {K : Type*}
    [CommRing K] [IsDomain K] {n m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n)
    (c : Circuit (arithSignature K) n m) (j : Fin m)
    (hc : c.polynomial j = esymm (Fin n) K k) :
    Nat.factorial (min k (n - k)) ≤ 2 ^ (3 * c.nonscalarMulCost) := by
  classical
  let K0 := FractionRing K
  let L := AlgebraicClosure K0
  let φ : K →+* L := (algebraMap K0 L).comp (algebraMap K K0)
  let cL := c.mapOp (ArithOp.map φ)
  have hcL_ns : cL.nonscalarMulCost ≤ c.nonscalarMulCost := c.nonscalarMulCost_mapOp_le φ
  have hcL_poly : cL.polynomial j = esymm (Fin n) L k := by
    rw [c.polynomial_mapOp_ringHom φ j, hc, map_esymm]
  obtain ⟨d, -, hd_ns, -, hd0, hds⟩ := cL.exists_gradient_nonscalarMulCost j
  rw [hcL_poly] at hd0 hds
  let m0 := min k (n - k)
  obtain ⟨a, ha⟩ := exists_injective_of_isAlgClosed (L := L) m0
  let c' : Circuit (arithSignature L) m0 m0 :=
    (d.comapOutputs (esymmSpecPick hk2)).comp
      (Arithmetic.projectionCircuit (esymmSpecRho (n := n) (k := k) a))
  have hc'_ns : c'.nonscalarMulCost ≤ 3 * c.nonscalarMulCost := by
    have h2 : c'.nonscalarMulCost ≤ (d.comapOutputs (esymmSpecPick hk2)).nonscalarMulCost :=
      (d.comapOutputs (esymmSpecPick hk2)).nonscalarMulCost_comp_projectionCircuit_le _
    exact h2.trans (hd_ns.trans (Nat.mul_le_mul_left 3 hcL_ns))
  let M : Matrix (Fin m0) (Fin m0) L := esymmSpecMatrix (n := n) (k := k) a
  have hc'_lin (b : Fin m0) :
      c'.polynomial b = ∑ r : Fin m0, M b r • esymm (Fin m0) L (r.val + 1) :=
    esymmSpec_linear_comb hk1 hk2 a d hd0 hds b
  have hM_det : M.det ≠ 0 := by
    by_cases hk_le : k ≤ n - k
    · exact esymmSpecMatrix_det_ne_zero_le hk1 hk2 hk_le a ha
    · exact esymmSpecMatrix_det_ne_zero_gt hk1 hk2 hk_le a ha
  let ePerm : Fin (Nat.factorial m0) ≃ Equiv.Perm (Fin m0) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_perm])).symm
  let pts : Fin (Nat.factorial m0) → Fin m0 → L := fun s i => a (ePerm s i)
  have hpts : Function.Injective pts := fun s₁ s₂ hs =>
    ePerm.injective (Equiv.ext fun i => ha (congrFun hs i))
  let val : Fin m0 → L := fun b =>
    ∑ r : Fin m0, M b r * MvPolynomial.eval a (esymm (Fin m0) L (r.val + 1))
  have h_symm (s : Fin (Nat.factorial m0)) (t : ℕ) :
      MvPolynomial.eval (pts s) (esymm (Fin m0) L t) =
        MvPolynomial.eval a (esymm (Fin m0) L t) := by
    have hev : MvPolynomial.eval (pts s) (esymm (Fin m0) L t) =
        MvPolynomial.eval a (MvPolynomial.rename (ePerm s) (esymm (Fin m0) L t)) := by
      rw [MvPolynomial.eval_rename]
      rfl
    rw [hev, MvPolynomial.rename_esymm]
  have hp_val (s : Fin (Nat.factorial m0)) (b : Fin m0) :
      MvPolynomial.eval (pts s) (c'.polynomial b) = val b := by
    rw [hc'_lin b, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C, h_symm]
  have hjac (s : Fin (Nat.factorial m0)) :
      Matrix.det (fun b i => MvPolynomial.eval (pts s) (pderiv i (c'.polynomial b))) ≠ 0 := by
    let Je : Matrix (Fin m0) (Fin m0) L :=
      Matrix.of fun r i => MvPolynomial.eval (pts s) (pderiv i (esymm (Fin m0) L (r.val + 1)))
    have hprod : (fun b i => MvPolynomial.eval (pts s) (pderiv i (c'.polynomial b))) = M * Je := by
      ext b i
      rw [Matrix.mul_apply, hc'_lin b, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, pderiv_mul, pderiv_C, zero_mul, zero_add,
        map_mul, MvPolynomial.eval_C]
      rfl
    have hJe_det : Je.det ≠ 0 := esymm_jacobian_det_ne_zero (pts s) (ha.comp (ePerm s).injective)
    rw [hprod, Matrix.det_mul]
    exact mul_ne_zero hM_det hJe_det
  have hbound := c'.smoothFiber_card_le_two_pow_nonscalarMulCost_outputs id pts hpts val hp_val hjac
  exact hbound.trans (Nat.pow_le_pow_right (by omega) hc'_ns)

/-- Standalone division-free `Ω(m log m)` lower bound on total multiplications (`ArithOp.mulCost`)
for a single elementary symmetric polynomial `esymm (Fin n) K k` (`1 ≤ k < n`), where
`m = min k (n - k)`. For fixed `k` this is a constant bound (trivial at `k = 1`); Corollary 2 of
[BaurStrassen1983] (`Ω(n log m)`) is out of scope. -/
theorem Circuit.factorial_min_le_two_pow_three_mul_mulCost_of_esymm {K : Type*} [CommRing K]
    [IsDomain K] {n m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n)
    (c : Circuit (arithSignature K) n m) (j : Fin m)
    (hc : c.polynomial j = esymm (Fin n) K k) :
    Nat.factorial (min k (n - k)) ≤ 2 ^ (3 * c.program.cost ArithOp.mulCost) :=
  (c.factorial_min_le_two_pow_three_mul_nonscalarMulCost_of_esymm hk1 hk2 j hc).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 3 c.nonscalarMulCost_le_mulCost))

/-- Standalone division-free `Ω(m log m)` nonscalar multiplication lower bound for
`esymm (Fin n) K k`: `(m / 2) * Nat.log 2 (m / 2) ≤ 3 * c.nonscalarMulCost`, where
`m = min k (n - k)`. This evaluates to `0` for `m ≤ 3` (including `k = 3`, where
[BaurStrassen1983] eq. (16) gives `(n - 2) / 3`); Corollary 2 (`Ω(n log m)`) is out of scope. -/
theorem Circuit.half_min_mul_log_le_three_mul_nonscalarMulCost_of_esymm {K : Type*} [CommRing K]
    [IsDomain K] {n m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n)
    (c : Circuit (arithSignature K) n m) (j : Fin m)
    (hc : c.polynomial j = esymm (Fin n) K k) :
    (min k (n - k) / 2) * Nat.log 2 (min k (n - k) / 2) ≤ 3 * c.nonscalarMulCost := by
  let q := min k (n - k) / 2
  by_cases hq : q = 0
  · simp [q, hq]
  · have hpow : 2 ^ (q * Nat.log 2 q) ≤ 2 ^ (3 * c.nonscalarMulCost) := by
      calc 2 ^ (q * Nat.log 2 q)
          = (2 ^ Nat.log 2 q) ^ q := by rw [mul_comm, pow_mul]
        _ ≤ q ^ q := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hq) q
        _ ≤ Nat.factorial (min k (n - k)) := Nat.half_pow_half_le_factorial (min k (n - k))
        _ ≤ 2 ^ (3 * c.nonscalarMulCost) :=
            c.factorial_min_le_two_pow_three_mul_nonscalarMulCost_of_esymm hk1 hk2 j hc
    exact (Nat.le_log_of_pow_le Nat.one_lt_two hpow).trans_eq (Nat.log_pow Nat.one_lt_two _)

/-- Standalone division-free `Ω(m log m)` total-multiplication lower bound for `esymm (Fin n) K k`:
`(m / 2) * Nat.log 2 (m / 2) ≤ 3 * c.program.cost ArithOp.mulCost`, where `m = min k (n - k)`.
This evaluates to `0` for `m ≤ 3`; Corollary 2 of [BaurStrassen1983] (`Ω(n log m)`) is out of
scope. -/
theorem Circuit.half_min_mul_log_le_three_mul_mulCost_of_esymm {K : Type*} [CommRing K]
    [IsDomain K] {n m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n)
    (c : Circuit (arithSignature K) n m) (j : Fin m)
    (hc : c.polynomial j = esymm (Fin n) K k) :
    (min k (n - k) / 2) * Nat.log 2 (min k (n - k) / 2) ≤ 3 * c.program.cost ArithOp.mulCost :=
  (c.half_min_mul_log_le_three_mul_nonscalarMulCost_of_esymm hk1 hk2 j hc).trans
    (Nat.mul_le_mul_left 3 c.nonscalarMulCost_le_mulCost)

end SymmetricPolynomialBounds

end Cslib.Circuits
