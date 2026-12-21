/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.NonscalarCost
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Foundations.Data.MvPolynomial.PowerSum
public import Mathlib.RingTheory.MvPolynomial.Basic

import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.DegreeBound
import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.Internal
import CslibFrontier.Computability.Circuit.Arithmetic.Gradient

/-!
# Nonscalar reverse-mode differentiation and power-sum lower bounds

Constructs a nonscalar-cost-preserving variant of Baur–Strassen reverse-mode differentiation
[BaurStrassen1983] keeping scalar multiplications scalar when emitting adjoints, and composes it
with Strassen's degree bound (`DegreeBound`) to prove Strassen's `Ω(n log d)` power-map lower
bound and Baur–Strassen's `Ω(n log d)` lower bound for a single power sum `∑ i, X i ^ (d + 1)`.

## Main results

* `Cslib.Circuits.Circuit.exists_gradient_nonscalarMulCost`: reverse-mode differentiation
  preserving `size ≤ 5 * c.size + 2`, `nonscalarMulCost ≤ 3 * c.nonscalarMulCost`, and
  `mulCost ≤ 3 * c.program.cost ArithOp.mulCost`.
* `Cslib.Circuits.Circuit.exists_pow_of_psum_nonscalarMulCost`: differentiating a power sum yields
  the power map within `3 * c.nonscalarMulCost` nonscalar multiplications.
* `Cslib.Circuits.Circuit.pow_le_two_pow_nonscalarMulCost_of_powerMap`,
  `Cslib.Circuits.Circuit.clog_pow_le_nonscalarMulCost_of_powerMap`,
  `Cslib.Circuits.Circuit.mul_log_le_nonscalarMulCost_of_powerMap`: `Ω(n log d)` lower bounds
  for computing the power map `(X 0 ^ d, …, X (n - 1) ^ d)`.
* `Cslib.Circuits.Circuit.pow_le_two_pow_three_mul_nonscalarMulCost_of_psum`,
  `Cslib.Circuits.Circuit.mul_log_le_three_mul_nonscalarMulCost_of_psum`,
  `Cslib.Circuits.Circuit.pow_le_two_pow_three_mul_mulCost_of_psum`,
  `Cslib.Circuits.Circuit.mul_log_le_three_mul_mulCost_of_psum`: Baur–Strassen's `Ω(n log d)`
  lower bounds for a single power sum `∑ i, X i ^ (d + 1)`.

## References

* [V. Strassen, *Die Berechnungskomplexität von elementarsymmetrischen Funktionen und von
  Interpolationskoeffizienten*][Strassen1973]
* [W. Baur and V. Strassen, *The complexity of partial derivatives*][BaurStrassen1983]
-/

public section

open MvPolynomial
open Cslib.ForMathlib.MvPolynomial (pderiv_psum_succ)

namespace Cslib.Circuits

open BaurStrassenDegreeBound.Internal

section NonscalarGradient

open ReverseMode

variable {K : Type*} [CommSemiring K] {n g m : ℕ}

private theorem nonscalarMulCost_gate_of_op_ne_mul {g₀ : ℕ}
    (pr : Program (arithSignature K) n g₀) (line : Line (arithSignature K) n g₀)
    (hne : line.op ≠ .mul) :
    (pr.gate line).nonscalarMulCost = pr.nonscalarMulCost := by
  classical
  rw [Program.nonscalarMulCost_gate]
  have hfalse : ¬ (pr.gate line).IsNonscalarMulGate (Fin.last g₀) := by
    rw [isNonscalarMulGate_gate_last_iff]
    rintro ⟨hop, -⟩
    exact hne hop
  simp only [hfalse, ↓reduceIte, add_zero]

private abbrev nsMulAccum (s : State K n (g + 1) m) (wc wt : Wire n g) : State K n g m :=
  (s.restrict.push .mul ![s.adjoint (.gate (Fin.last g)), s.restrict.value wc]).accumulate
    wt s.restrict.last

private noncomputable def nsStep (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (s : State K n (g + 1) m) : State K n g m :=
  open Classical in
  match line with
  | ⟨.add, wires⟩ =>
    let a := s.adjoint (.gate (Fin.last g))
    (s.restrict.accumulate (wires 0) a).accumulate (wires 1) (Wire.castSucc a)
  | ⟨.mul, wires⟩ =>
    if wirePoly p (wires 0) ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K) then
      nsMulAccum s (wires 0) (wires 1)
    else if wirePoly p (wires 1) ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K) then
      nsMulAccum s (wires 1) (wires 0)
    else
      let r₂ := nsMulAccum s (wires 1) (wires 0)
      let a := s.adjoint (.gate (Fin.last g))
      (r₂.push .mul ![Wire.castSucc (Wire.castSucc a), r₂.value (wires 0)]).accumulate
        (wires 1) r₂.last
  | ⟨.const _, _⟩ => s.restrict

private noncomputable def nsBackward :
    {g : ℕ} → (p : Program (arithSignature K) n g) → State K n g m → State K n 0 m
  | _, .empty, s => s
  | _, .gate p line, s => nsBackward p (nsStep p line s)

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
  | add => exact State.represents_accumulate (State.represents_accumulate hr _ _) _ _
  | mul =>
    dsimp only [nsStep, nsMulAccum]
    split_ifs
    · exact State.represents_accumulate (State.represents_push hr _ _) _ _
    · exact State.represents_accumulate (State.represents_push hr _ _) _ _
    · exact State.represents_accumulate
        (State.represents_push (State.represents_accumulate (State.represents_push hr _ _) _ _) _ _)
        _ _
  | const _ => exact hr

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
  have hlast : (st.push .mul ![a0, st.value wc]).program.trace
      (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X st.last =
      st.program.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X a0 *
        wirePoly p wc := by
    have hw : st.program.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X
        (st.value wc) = wirePoly p wc := congrFun hrep.1 wc
    dsimp only [State.push, State.last]
    rw [Program.trace_gate_last]
    simp only [arithInterpretationWith_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hw]
  rw [State.adjointSum_accumulate, State.adjointSum_push, hlast, mul_smul]

private theorem nsStep_adjointSum {M : Type*} [AddCommMonoid M]
    [Module (MvPolynomial (Fin n) K) M] (D : MvPolynomial (Fin n) K → M)
    (hadd : ∀ a b, D (a + b) = D a + D b)
    (hmul : ∀ a b, D (a * b) = a • D b + b • D a)
    (hconst : ∀ c : K, D (C c) = 0)
    (p : Program (arithSignature K) n g) (line : Line (arithSignature K) n g)
    (s : State K n (g + 1) m) (out : Fin m → MvPolynomial (Fin n) K)
    (h : s.Represents MvPolynomial.C MvPolynomial.X (wirePoly (p.gate line)) out) :
    (nsStep p line s).adjointSum MvPolynomial.C MvPolynomial.X D (wirePoly p) =
      s.adjointSum MvPolynomial.C MvPolynomial.X D (wirePoly (p.gate line)) := by
  have hv : wirePoly (p.gate line) ∘ Wire.castSucc = wirePoly p :=
    funext (wirePoly_gate_castSucc p line)
  rw [s.adjointSum_restrict (wirePoly (p.gate line)), hv, wirePoly_gate_last]
  rcases line with ⟨op, wires⟩
  cases op with
  | const c => simp only [nsStep, arithInterpretationWith_const, hconst c, smul_zero, add_zero]
  | add =>
    simp only [nsStep, arithInterpretationWith_add, hadd, smul_add]
    rw [State.adjointSum_accumulate, State.adjointSum_accumulate, State.trace_accumulate_castSucc]
    abel
  | mul =>
    have hr : s.restrict.Represents MvPolynomial.C MvPolynomial.X (wirePoly p) out :=
      hv ▸ State.represents_restrict h
    simp only [arithInterpretationWith_mul, hmul, smul_add]
    by_cases hc0 : wirePoly p (wires 0) ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)
    · rcases hc0 with ⟨a0, ha0⟩
      simp only [nsStep, Set.mem_range.mpr ⟨a0, ha0⟩, ↓reduceIte, nsMulAccum]
      rw [adjointSum_push_mul_accumulate D p s.restrict out hr, ← ha0, hconst a0, smul_zero,
        smul_zero, add_zero]
    · by_cases hc1 : wirePoly p (wires 1) ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)
      · rcases hc1 with ⟨a1, ha1⟩
        simp only [nsStep, hc0, Set.mem_range.mpr ⟨a1, ha1⟩, ↓reduceIte, nsMulAccum]
        rw [adjointSum_push_mul_accumulate D p s.restrict out hr, ← ha1, hconst a1, smul_zero,
          smul_zero, zero_add]
      · set r₂ := nsMulAccum s (wires 1) (wires 0)
        have hr2 : r₂.Represents MvPolynomial.C MvPolynomial.X (wirePoly p) out :=
          State.represents_accumulate (State.represents_push hr _ _) _ _
        simp only [nsStep, hc0, hc1, ↓reduceIte]
        rw [adjointSum_push_mul_accumulate D p r₂ out hr2,
          adjointSum_push_mul_accumulate D p s.restrict out hr]
        have ha : r₂.program.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X
            (Wire.castSucc (Wire.castSucc (s.adjoint (.gate (Fin.last g))))) =
            s.program.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X
              (s.adjoint (.gate (Fin.last g))) :=
          (Program.trace_gate_castSucc _ _ _ _ _).trans (Program.trace_gate_castSucc _ _ _ _ _)
        rw [ha]
        abel_nf

private theorem nonscalarMulCost_gate_mul_le {g₀ : ℕ} (pr : Program (arithSignature K) n g₀)
    (args : Fin 2 → Wire n g₀) :
    (pr.gate ⟨.mul, args⟩).nonscalarMulCost ≤ pr.nonscalarMulCost + 1 := by
  classical
  rw [Program.nonscalarMulCost_gate]
  split_ifs <;> omega

private theorem nsStep_costs_const_branch (p : Program (arithSignature K) n g)
    (wires : Fin 2 → Wire n g) (s : State K n (g + 1) m)
    (out : Fin m → MvPolynomial (Fin n) K)
    (hr : s.restrict.Represents MvPolynomial.C MvPolynomial.X (wirePoly p) out)
    (wc wt : Wire n g)
    (hc : wirePoly p wc ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)) :
    let st := nsMulAccum s wc wt
    st.size ≤ s.size + 4 ∧
      st.program.cost ArithOp.mulCost ≤
        s.program.cost ArithOp.mulCost + 2 * (ArithOp.mul : ArithOp K).mulCost ∧
      st.program.nonscalarMulCost ≤ s.program.nonscalarMulCost +
        (letI := Classical.propDecidable;
          if (p.gate ⟨.mul, wires⟩).IsNonscalarMulGate (Fin.last g) then 2 else 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · dsimp [nsMulAccum, State.accumulate, State.push]
    omega
  · simp [nsMulAccum, State.accumulate, State.push, Program.cost_gate, ArithOp.mulCost]
  · dsimp only [nsMulAccum, State.accumulate, State.push]
    rw [nonscalarMulCost_gate_of_op_ne_mul _ _ (by rintro ⟨⟩), Program.nonscalarMulCost_gate]
    have hfalse : ¬ (s.restrict.program.gate ⟨.mul, ![s.adjoint (.gate (Fin.last g)),
        s.restrict.value wc]⟩).IsNonscalarMulGate (Fin.last s.restrict.size) := by
      rw [isNonscalarMulGate_gate_last_iff]
      rintro ⟨hop, -, h1⟩
      have hw : wirePoly s.program (s.value wc.castSucc) = wirePoly p wc := congrFun hr.1 wc
      exact h1 (by simpa [Line.mulWire, hw] using hc)
    simp only [hfalse, ↓reduceIte, add_zero]
    exact Nat.le_add_right _ _

private theorem nsStep_costs (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (s : State K n (g + 1) m)
    (out : Fin m → MvPolynomial (Fin n) K)
    (h : s.Represents MvPolynomial.C MvPolynomial.X (wirePoly (p.gate line)) out) :
    (nsStep p line s).size ≤ s.size + 4 ∧
      (nsStep p line s).program.cost ArithOp.mulCost ≤
        s.program.cost ArithOp.mulCost + 2 * line.op.mulCost ∧
      (nsStep p line s).program.nonscalarMulCost ≤
        s.program.nonscalarMulCost +
          (letI := Classical.propDecidable;
            if (p.gate line).IsNonscalarMulGate (Fin.last g) then 2 else 0) := by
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
    refine ⟨?_,
      by simp [nsStep, State.restrict, State.accumulate, Program.cost_gate, ArithOp.mulCost], ?_⟩
    · dsimp [nsStep, State.restrict, State.accumulate]
      omega
    · dsimp only [nsStep, State.accumulate, State.restrict]
      rw [nonscalarMulCost_gate_of_op_ne_mul _ _ (by rintro ⟨⟩),
        nonscalarMulCost_gate_of_op_ne_mul _ _ (by rintro ⟨⟩)]
      exact Nat.le_add_right _ _
  | mul =>
    by_cases hc0 : wirePoly p (wires 0) ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)
    · rw [show nsStep p ⟨.mul, wires⟩ s = nsMulAccum s (wires 0) (wires 1) by
        simp only [nsStep, hc0, ↓reduceIte]]
      exact nsStep_costs_const_branch p wires s out hr (wires 0) (wires 1) hc0
    · by_cases hc1 : wirePoly p (wires 1) ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)
      · rw [show nsStep p ⟨.mul, wires⟩ s = nsMulAccum s (wires 1) (wires 0) by
          simp only [nsStep, hc0, hc1, ↓reduceIte]]
        exact nsStep_costs_const_branch p wires s out hr (wires 1) (wires 0) hc1
      · set r₂ := nsMulAccum s (wires 1) (wires 0)
        rw [show nsStep p ⟨.mul, wires⟩ s =
            (r₂.push .mul ![Wire.castSucc (Wire.castSucc (s.adjoint (.gate (Fin.last g)))),
              r₂.value (wires 0)]).accumulate (wires 1) r₂.last by
          simp only [nsStep, hc0, hc1, ↓reduceIte]
          rfl]
        have htrue : (p.gate ⟨.mul, wires⟩).IsNonscalarMulGate (Fin.last g) :=
          (isNonscalarMulGate_gate_last_iff p ⟨.mul, wires⟩).mpr ⟨rfl, hc0, hc1⟩
        refine ⟨?_,
          by simp [r₂, nsMulAccum, State.accumulate, State.push, State.restrict, Program.cost_gate,
            ArithOp.mulCost], ?_⟩
        · dsimp [r₂, nsMulAccum, State.accumulate, State.push, State.restrict]
          omega
        · simp only [htrue, ↓reduceIte]
          dsimp only [r₂, nsMulAccum, State.accumulate, State.push, State.restrict]
          rw [nonscalarMulCost_gate_of_op_ne_mul _ _ (by rintro ⟨⟩)]
          exact (nonscalarMulCost_gate_mul_le _ _).trans <| by
            rw [nonscalarMulCost_gate_of_op_ne_mul _ _ (by rintro ⟨⟩)]
            exact Nat.add_le_add_right (nonscalarMulCost_gate_mul_le _ _) 1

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
    refine ⟨hkept, fun D hadd hmulD hconst => ?_, hsize.trans (by omega), ?_, ?_⟩
    · dsimp only [nsBackward]
      rw [hadj D hadd hmulD hconst, nsStep_adjointSum D hadd hmulD hconst p line s out h]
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
  obtain ⟨hkept, hadj, hsize, hmul, hns⟩ :=
    nsBackward_spec c.program s0 c.polynomial (init_represents c j seed 0)
  have hs0_size : s0.size = c.size + 2 := rfl
  have hs0_mul : s0.program.cost ArithOp.mulCost = c.program.cost ArithOp.mulCost := by
    simp [s0, init, Program.cost_gate, ArithOp.mulCost]
  have hs0_ns : s0.program.nonscalarMulCost = c.nonscalarMulCost := by
    dsimp only [s0, init, Circuit.nonscalarMulCost]
    rw [nonscalarMulCost_gate_of_op_ne_mul _ _ (by rintro ⟨⟩),
      nonscalarMulCost_gate_of_op_ne_mul _ _ (by rintro ⟨⟩)]
  refine ⟨by simpa [gc, Circuit.withNonscalarGradient, hs0_size] using hsize.trans (by omega), ?_,
    by simpa [gc, Circuit.withNonscalarGradient, hs0_mul] using hmul.trans (by omega),
    fun k => by simpa [gc, Circuit.withNonscalarGradient, Fin.append_left, Circuit.polynomial,
      Circuit.eval, wirePoly] using hkept k, fun i => ?_⟩
  · have hns' : gc.nonscalarMulCost ≤ c.nonscalarMulCost + 2 * c.nonscalarMulCost := by
      simpa [gc, Circuit.withNonscalarGradient, Circuit.nonscalarMulCost, hs0_ns] using hns
    exact hns'.trans (by omega)
  · have hD := hadj (fun P => pderiv i P) (fun a b => map_add _ a b)
      (fun a b => by
        rw [pderiv_mul]
        simp [smul_eq_mul, add_comm, mul_comm])
      (fun a => pderiv_C (R := K) (i := i))
    have hs0_adj : s0.adjointSum MvPolynomial.C MvPolynomial.X (fun P => pderiv i P)
        (wirePoly c.program) = C seed * pderiv i (c.polynomial j) :=
      init_adjointSum c j seed 0 (map_zero MvPolynomial.C)
    rw [hs0_adj, Finset.sum_eq_single i] at hD
    · simpa [gc, Circuit.withNonscalarGradient, Fin.append_right, Circuit.polynomial, Circuit.eval,
        wirePoly, pderiv_X] using hD
    · intro r _ hri
      simp [pderiv_X, Ne.symm hri]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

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

section PowerMapBounds

private theorem powerMap_linearIndependent {K : Type*} [CommRing K] (n d : ℕ) :
    LinearIndependent K fun x : (Fin n → Fin d) × (Fin n → ℕ) =>
      (∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ (x.1 i : ℕ)) *
        ∏ i : Fin n, (X i ^ d) ^ x.2 i := by
  let expFun (x : (Fin n → Fin d) × (Fin n → ℕ)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i => (x.1 i : ℕ) + d * x.2 i
  have hprod : (fun x : (Fin n → Fin d) × (Fin n → ℕ) =>
      (∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ (x.1 i : ℕ)) *
        ∏ i : Fin n, (X i ^ d) ^ x.2 i) =
      (MvPolynomial.basisMonomials (Fin n) K) ∘ expFun := by
    funext x
    rw [Function.comp_apply, MvPolynomial.coe_basisMonomials]
    simp_rw [← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  have hexp_inj : Function.Injective expFun := by
    intro x y hxy
    have hfun (i : Fin n) : (x.1 i : ℕ) + d * x.2 i = (y.1 i : ℕ) + d * y.2 i :=
      congrFun (congrArg (⇑Finsupp.equivFunOnFinite) hxy) i
    have hmod (i : Fin n) : (x.1 i : ℕ) = (y.1 i : ℕ) := by
      have hm := congrArg (· % d) (hfun i)
      simpa [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (x.1 i).isLt,
        Nat.mod_eq_of_lt (y.1 i).isLt] using hm
    refine Prod.ext (funext fun i => Fin.ext (hmod i)) (funext fun i => ?_)
    have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (x.1 i).isLt
    exact Nat.mul_left_cancel hd (Nat.add_left_cancel (hmod i ▸ hfun i))
  rw [hprod]
  exact (MvPolynomial.basisMonomials (Fin n) K).linearIndependent.comp expFun hexp_inj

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
    exact (powerMap_linearIndependent n d).comp (e.prodCongr (Equiv.refl _))
      (e.prodCongr (Equiv.refl _)).injective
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
    n * Nat.log 2 d ≤ c.nonscalarMulCost :=
  mul_log_le_of_pow_le_two_pow (c.pow_le_two_pow_nonscalarMulCost_of_powerMap d f hc)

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

end Cslib.Circuits
