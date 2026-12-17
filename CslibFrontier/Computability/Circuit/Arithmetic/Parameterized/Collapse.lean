/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Parameterized.VFPT
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Collapse of the `VW`-Hierarchy under `VNP ⊆ VP`

If `VNP K ⊆ VP K` (in particular if `VP K = VNP K`), then every level of the parameterized Valiant
hierarchy collapses to `VFPT`: `VFPT K = VW K t` and `VFPTDeg K = VWDeg K t` for every `t : ℕ`,
and hence `VFPT K ≠ VW K t` implies `VP K ≠ VNP K`
[Bläser and Engels, Theorem 6.4 and following remark][BlaserEngels2019].

Bläser and Engels prove the `t = 1` case via `VW[1]`-completeness of the parameterized clique
polynomial and interpolate the coefficient of `T ^ k` over a field, noting immediately after
Theorem 6.4 that applying the same tagging argument directly to the defining weight-`k` Boolean sums
of `VW[t]` extends the implication to arbitrary `t`. We formalize this direct argument without
interpolation, so the result holds unconditionally over every commutative ring `K` (including finite
rings and rings with zero divisors):

1. **Binary simulation of unbounded fan-in circuits (`exists_binary_circuit_of_unbounded`):** over
   any commutative semiring `K`, an unbounded fan-in arithmetic circuit `c` is simulated by a binary
   arithmetic circuit of size at most `unboundedSize c + 2`.
2. **Single-variable coefficient extraction (`finSuccCoeff`, `exists_circuit_finSuccCoeff`):**
   adapting Strassen's homogeneous-component gate expansion [Strassen, Section 1][Strassen1973b] to
   the single variable `X 0` (leaving `X 1, …, X m` of weight `0`), for any circuit `c` on `m + 1`
   variables over a commutative semiring `K` and any `r ≤ d`, the `X 0 ^ r` coefficient
   `finSuccCoeff r (c.polynomial 0)` is computed by a circuit on `m` variables of size at most
   `c.size * (2 * (d + 1) ^ 2 + 1) + 2`, independent of the degree in `X 1, …, X m`.
3. **Weight-tagged `VNP` sum and collapse (`VFPT_eq_VW_of_VNP_subset_VP`,
   `VFPTDeg_eq_VWDeg_of_VNP_subset_VP`):** over any commutative ring `K`, given a p-family `g_n`
   computed by polynomial-size unbounded fan-in circuits on `p n + q n` variables, multiplying by
   `∏_{j < q n} (T * Y_j + 1 - Y_j)` and summing over all `e ∈ {0, 1} ^ (q n)` yields a family in
   `VNP K` whose `T ^ k` coefficient is `weightKBooleanSum (q n) k (g_n)`. Under `VNP K ⊆ VP K`,
   single-variable coefficient extraction puts the weight-`k` sum family in `VFPT K` (in fact with
   circuit size polynomial in `n` alone), and closure under fpt-substitutions collapses `VW K t`
   into `VFPT K`.

## Main definitions

* `Cslib.Circuits.Arithmetic.finSuccCoeff`: the `X 0 ^ r` coefficient of a polynomial in
  `MvPolynomial (Fin (m + 1)) K` as a polynomial in `MvPolynomial (Fin m) K`.

## Main results

* `Cslib.Circuits.Arithmetic.exists_circuit_finSuccCoeff`: single-variable Strassen coefficient
  extraction for arithmetic circuits over any commutative semiring.
* `Cslib.Circuits.Arithmetic.exists_binary_circuit_of_unbounded`: binary arithmetic circuit
  simulation of unbounded fan-in arithmetic circuits over any commutative semiring.
* `Cslib.Circuits.Arithmetic.VFPT_eq_VW_of_VNP_subset_VP`,
  `Cslib.Circuits.Arithmetic.VFPTDeg_eq_VWDeg_of_VNP_subset_VP`: if `VNP K ⊆ VP K` over a
  commutative ring `K`, then `VFPT K = VW K t` and `VFPTDeg K = VWDeg K t` for all `t : ℕ`.
* `Cslib.Circuits.Arithmetic.VP_ne_VNP_of_VFPT_ne_VW`: if `VFPT K ≠ VW K t` for any `t : ℕ` (in
  particular `t = 1`), then `VP K ≠ VNP K` (Theorem 6.4 and following remark).

## References

* [M. Bläser and C. Engels, *Parameterized Valiant's Classes*][BlaserEngels2019]
* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b]
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

universe u

/-! ### Folding wires and simulating unbounded fan-in circuits -/

section SemiringConstructions

variable {K : Type u} [CommSemiring K]

/-- Fold a `Fin len`-indexed family of wires in an arithmetic program using binary `.add` or `.mul`
gates, appending at most `len` gates while preserving existing wire evaluations. -/
private theorem append_fold_binop {m g : ℕ} (p : Program (arithSignature K) m g)
    (op : ArithOp K) (wNeutral : Wire m g) :
    ∀ (len : ℕ) (ws : Fin len → Wire m g),
      ∃ (G : ℕ) (q : Program (arithSignature K) m G) (lift : Wire m g → Wire m G)
        (wOut : Wire m G),
        G ≤ g + len ∧
        (∀ u, q.trace (arithInterpretationWith K C) X (lift u) =
          p.trace (arithInterpretationWith K C) X u) ∧
        (op = .add → p.trace (arithInterpretationWith K C) X wNeutral = 0 →
          q.trace (arithInterpretationWith K C) X wOut =
            ∑ i : Fin len, p.trace (arithInterpretationWith K C) X (ws i)) ∧
        (op = .mul → p.trace (arithInterpretationWith K C) X wNeutral = 1 →
          q.trace (arithInterpretationWith K C) X wOut =
            ∏ i : Fin len, p.trace (arithInterpretationWith K C) X (ws i))
  | 0, _ =>
    ⟨g, p, id, wNeutral, le_rfl, fun _ => rfl,
      fun _ h0 => by simp [h0], fun _ h1 => by simp [h1]⟩
  | k + 1, ws => by
    obtain ⟨G, q, lift, wPrev, hG, hlift, hAdd, hMul⟩ :=
      append_fold_binop p op wNeutral k (fun i => ws i.castSucc)
    cases op with
    | add =>
      let l : Line (arithSignature K) m G := ⟨.add, ![wPrev, lift (ws (Fin.last k))]⟩
      refine ⟨G + 1, q.gate l, fun u => (lift u).castSucc, .gate (Fin.last G), by omega,
        fun u => by rw [Program.trace_gate_castSucc, hlift], fun _ h0 => ?_, (fun h => by cases h)⟩
      rw [Program.trace_gate_last, Fin.sum_univ_castSucc]
      simp [l, arithInterpretationWith, hAdd rfl h0, hlift]
    | mul =>
      let l : Line (arithSignature K) m G := ⟨.mul, ![wPrev, lift (ws (Fin.last k))]⟩
      refine ⟨G + 1, q.gate l, fun u => (lift u).castSucc, .gate (Fin.last G), by omega,
        fun u => by rw [Program.trace_gate_castSucc, hlift], (fun h => by cases h), fun _ h1 => ?_⟩
      rw [Program.trace_gate_last, Fin.prod_univ_castSucc]
      simp [l, arithInterpretationWith, hMul rfl h1, hlift]
    | const _ =>
      exact ⟨g, p, id, wNeutral, by omega, fun _ => rfl,
        (fun h => by cases h), (fun h => by cases h)⟩

/-- Two-gate initial program supplying constant wires `0` and `1`. -/
private def zeroOneProgram (K : Type u) [CommSemiring K] (m : ℕ) :
    Program (arithSignature K) m 2 :=
  (((Program.empty : Program (arithSignature K) m 0).gate ⟨.const 0, Fin.elim0⟩).gate
    ⟨.const 1, Fin.elim0⟩)

private theorem trace_zeroOneProgram_zero (m : ℕ) :
    (zeroOneProgram K m).trace (arithInterpretationWith K C) X (.gate 0) = 0 := by
  change (zeroOneProgram K m).trace (arithInterpretationWith K C) X
    (Wire.gate (Fin.last 0)).castSucc = 0
  rw [zeroOneProgram, Program.trace_gate_castSucc, Program.trace_gate_last]
  simp [arithInterpretationWith]

private theorem trace_zeroOneProgram_one (m : ℕ) :
    (zeroOneProgram K m).trace (arithInterpretationWith K C) X (.gate 1) = 1 := by
  change (zeroOneProgram K m).trace (arithInterpretationWith K C) X (Wire.gate (Fin.last 1)) = 1
  rw [zeroOneProgram, Program.trace_gate_last]
  simp [arithInterpretationWith]

/-- Single gate-extension step simulating one unbounded fan-in line by at most `arity + 1` binary
gates. -/
private theorem append_unbounded_gate_step {m k G : ℕ}
    (p : Program (unboundedArithSignature K) m k) (line : Line (unboundedArithSignature K) m k)
    (q : Program (arithSignature K) m G) (w0 w1 : Wire m G) (φ : Wire m k → Wire m G)
    (hw0 : q.trace (arithInterpretationWith K C) X w0 = 0)
    (hw1 : q.trace (arithInterpretationWith K C) X w1 = 1)
    (hφ : ∀ w, q.trace (arithInterpretationWith K C) X (φ w) =
      p.trace (unboundedArithInterpWith C) X w) :
    ∃ (G' : ℕ) (q' : Program (arithSignature K) m G')
      (lift : Wire m G → Wire m G') (wOut : Wire m G'),
      G' ≤ G + (line.op.arity + 1) ∧
      (∀ u, q'.trace (arithInterpretationWith K C) X (lift u) =
        q.trace (arithInterpretationWith K C) X u) ∧
      q'.trace (arithInterpretationWith K C) X wOut =
        (p.gate line).trace (unboundedArithInterpWith C) X (.gate (Fin.last k)) := by
  rcases line with ⟨r | r | a, wires⟩
  · obtain ⟨G', q', lift, wOut, hG', hlift, hAdd, _⟩ :=
      append_fold_binop q .add w0 r (fun i => φ (wires i))
    refine ⟨G', q', lift, wOut, hG'.trans (Nat.add_le_add_left (Nat.le_succ r) G), hlift, ?_⟩
    rw [hAdd rfl hw0, Program.trace_gate_last]
    simp [unboundedArithInterpWith, hφ]
  · obtain ⟨G', q', lift, wOut, hG', hlift, _, hMul⟩ :=
      append_fold_binop q .mul w1 r (fun i => φ (wires i))
    refine ⟨G', q', lift, wOut, hG'.trans (Nat.add_le_add_left (Nat.le_succ r) G), hlift, ?_⟩
    rw [hMul rfl hw1, Program.trace_gate_last]
    simp [unboundedArithInterpWith, hφ]
  · refine ⟨G + 1, q.gate ⟨.const a, Fin.elim0⟩, Wire.castSucc, .gate (Fin.last G),
      by simp [UnboundedArithOp.arity],
      fun u => Program.trace_gate_castSucc _ _ _ _ _, ?_⟩
    rw [Program.trace_gate_last, Program.trace_gate_last]
    rfl

/-- Program-level binary simulation of an unbounded fan-in arithmetic program. -/
private theorem exists_binary_program_of_unbounded {m g : ℕ}
    (p : Program (unboundedArithSignature K) m g) :
    ∃ (G : ℕ) (q : Program (arithSignature K) m G)
      (w0 w1 : Wire m G) (φ : Wire m g → Wire m G),
      q.trace (arithInterpretationWith K C) X w0 = 0 ∧
      q.trace (arithInterpretationWith K C) X w1 = 1 ∧
      (∀ w, q.trace (arithInterpretationWith K C) X (φ w) =
        p.trace (unboundedArithInterpWith C) X w) ∧
      G ≤ (∑ idx : Fin g, ((p.lines idx).op.arity + 1)) + 2 := by
  induction p with
  | empty =>
    exact ⟨2, zeroOneProgram K m, .gate 0, .gate 1,
      fun w => match w with | .input i => .input i | .gate j => j.elim0,
      trace_zeroOneProgram_zero m, trace_zeroOneProgram_one m,
      fun w => by cases w with | input i => simp | gate j => exact j.elim0, by simp⟩
  | @gate k p line ih =>
    obtain ⟨G, q, w0, w1, φ, hw0, hw1, hφ, hG⟩ := ih
    obtain ⟨G', q', lift, wOut, hG', hlift, hwOut⟩ :=
      append_unbounded_gate_step p line q w0 w1 φ hw0 hw1 hφ
    let φ' : Wire m (k + 1) → Wire m G'
      | .input i => lift (φ (.input i))
      | .gate j =>
        if hjl : j = Fin.last k then wOut
        else lift (φ (.gate ⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
          fun h => hjl (Fin.ext h)⟩))
    refine ⟨G', q', lift w0, lift w1, φ',
      by rw [hlift, hw0], by rw [hlift, hw1], fun w => ?_, ?_⟩
    · cases w with
      | input i => simp [φ', hlift, hφ]
      | gate j =>
        induction j using Fin.lastCases with
        | last => simpa [φ'] using hwOut
        | cast j' =>
          simp only [φ', Fin.castSucc_ne_last j', ↓reduceDIte, hlift, hφ]
          exact (Program.trace_gate_castSucc p line
            (unboundedArithInterpWith C) X (Wire.gate j')).symm
    · rw [Fin.sum_univ_castSucc]
      simp only [Program.lines_gate_castSucc, Program.lines_gate_last, Line.mapWires_op]
      omega

/-- Every unbounded fan-in arithmetic circuit `c` over a commutative semiring `K` is simulated by a
binary arithmetic circuit of size at most `unboundedSize c + 2`. -/
theorem exists_binary_circuit_of_unbounded {m : ℕ}
    (c : Circuit (unboundedArithSignature K) m 1) :
    ∃ d : Circuit (arithSignature K) m 1,
      d.polynomial 0 = unboundedPolynomial c 0 ∧ d.size ≤ unboundedSize c + 2 := by
  obtain ⟨G, q, _, _, φ, _, _, hφ, hG⟩ := exists_binary_program_of_unbounded c.program
  refine ⟨⟨q, fun _ => φ (c.outputs 0)⟩, ?_, hG⟩
  simpa [Circuit.polynomial, Circuit.eval, unboundedPolynomial] using hφ (c.outputs 0)

/-! ### Single-variable Strassen coefficient extraction -/

/-- The `X 0 ^ r` coefficient of `P : MvPolynomial (Fin (m + 1)) K`, viewed as a polynomial in the
remaining `m` variables `X 1, …, X m` via `MvPolynomial.finSuccEquiv`. -/
noncomputable def finSuccCoeff {m : ℕ} (r : ℕ) (P : MvPolynomial (Fin (m + 1)) K) :
    MvPolynomial (Fin m) K :=
  (MvPolynomial.finSuccEquiv K m P).coeff r

private theorem finSuccCoeff_add {m : ℕ} (r : ℕ) (P Q : MvPolynomial (Fin (m + 1)) K) :
    finSuccCoeff r (P + Q) = finSuccCoeff r P + finSuccCoeff r Q := by
  simp [finSuccCoeff]

private theorem finSuccCoeff_mul {m : ℕ} (r : ℕ) (P Q : MvPolynomial (Fin (m + 1)) K) :
    finSuccCoeff r (P * Q) =
      ∑ j ∈ Finset.range (r + 1), finSuccCoeff j P * finSuccCoeff (r - j) Q := by
  simp only [finSuccCoeff, map_mul, Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (MvPolynomial.finSuccEquiv K m P).coeff a *
      (MvPolynomial.finSuccEquiv K m Q).coeff b) r

private theorem finSuccCoeff_C {m : ℕ} (r : ℕ) (a : K) :
    finSuccCoeff (m := m) r (C a) = if r = 0 then C a else 0 := by
  rw [finSuccCoeff, finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply, Polynomial.coeff_C]

private theorem finSuccCoeff_X_zero {m : ℕ} (r : ℕ) :
    finSuccCoeff (K := K) (m := m) r (X 0) = if r = 1 then 1 else 0 := by
  simp only [finSuccCoeff, finSuccEquiv_X_zero, Polynomial.coeff_X]

private theorem finSuccCoeff_X_succ {m : ℕ} (r : ℕ) (i : Fin m) :
    finSuccCoeff (K := K) (m := m) r (X i.succ) = if r = 0 then X i else 0 := by
  simp only [finSuccCoeff, finSuccEquiv_X_succ, Polynomial.coeff_C]

/-- Append `t` binary multiplication gates computing the Cauchy-product summands
`finSuccCoeff j P * finSuccCoeff (l - j) Q` for `j < t`. -/
private theorem append_cauchy_prod_wires {m G d l : ℕ} (q : Program (arithSignature K) m G)
    {P Q : MvPolynomial (Fin (m + 1)) K} (u v : Fin (d + 1) → Wire m G)
    (hu : ∀ r : Fin (d + 1), q.trace (arithInterpretationWith K C) X (u r) = finSuccCoeff r.val P)
    (hv : ∀ r : Fin (d + 1), q.trace (arithInterpretationWith K C) X (v r) = finSuccCoeff r.val Q)
    (hl : l ≤ d) :
    ∀ t ≤ l + 1,
      ∃ (G' : ℕ) (q' : Program (arithSignature K) m G')
        (lift : Wire m G → Wire m G') (prods : Fin t → Wire m G'),
        G' ≤ G + t ∧
        (∀ w, q'.trace (arithInterpretationWith K C) X (lift w) =
          q.trace (arithInterpretationWith K C) X w) ∧
        (∀ j : Fin t, q'.trace (arithInterpretationWith K C) X (prods j) =
          finSuccCoeff j.val P * finSuccCoeff (l - j.val) Q)
  | 0, _ => ⟨G, q, id, Fin.elim0, le_rfl, fun _ => rfl, fun j => j.elim0⟩
  | s + 1, hs => by
    obtain ⟨Ga, qa, lifta, prodsA, hGa, hlifta, hprodsA⟩ :=
      append_cauchy_prod_wires q u v hu hv hl s (by omega)
    let lMul : Line (arithSignature K) m Ga :=
      ⟨.mul, ![lifta (u ⟨s, by omega⟩), lifta (v ⟨l - s, by omega⟩)]⟩
    refine ⟨Ga + 1, qa.gate lMul, fun w => (lifta w).castSucc,
      Fin.snoc (fun i => (prodsA i).castSucc) (.gate (Fin.last Ga)),
      by omega, fun w => by rw [Program.trace_gate_castSucc, hlifta], fun j => ?_⟩
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Program.trace_gate_last, lMul, arithInterpretationWith,
        Matrix.cons_val_zero, Matrix.cons_val_one, hlifta, hu, hv, Fin.val_last]
    | cast j' => simpa [Fin.snoc_castSucc, Program.trace_gate_castSucc] using hprodsA j'

/-- Cauchy-product gate expansion: given wires `u, v : Fin (d + 1) → Wire m G` evaluating to
`finSuccCoeff r P` and `finSuccCoeff r Q`, append at most `2 * (d + 1) ^ 2` gates producing wires
for `finSuccCoeff r (P * Q)` for all `r : Fin (d + 1)`. -/
private theorem append_cauchy_mul_wires {m G d : ℕ} (q : Program (arithSignature K) m G)
    (w0 : Wire m G) (hw0 : q.trace (arithInterpretationWith K C) X w0 = 0)
    {P Q : MvPolynomial (Fin (m + 1)) K} (u v : Fin (d + 1) → Wire m G)
    (hu : ∀ r : Fin (d + 1), q.trace (arithInterpretationWith K C) X (u r) = finSuccCoeff r.val P)
    (hv : ∀ r : Fin (d + 1), q.trace (arithInterpretationWith K C) X (v r) = finSuccCoeff r.val Q) :
    ∀ len ≤ d + 1,
      ∃ (G' : ℕ) (q' : Program (arithSignature K) m G')
        (lift : Wire m G → Wire m G') (wNew : Fin len → Wire m G'),
        G' ≤ G + len * (2 * (d + 1)) ∧
        (∀ w, q'.trace (arithInterpretationWith K C) X (lift w) =
          q.trace (arithInterpretationWith K C) X w) ∧
        (∀ r : Fin len,
          q'.trace (arithInterpretationWith K C) X (wNew r) = finSuccCoeff r.val (P * Q))
  | 0, _ => ⟨G, q, id, Fin.elim0, by simp, fun _ => rfl, fun r => r.elim0⟩
  | l + 1, hle => by
    obtain ⟨G₁, q₁, lift₁, wPrev, hG₁, hlift₁, hwPrev⟩ :=
      append_cauchy_mul_wires q w0 hw0 u v hu hv l (by omega)
    obtain ⟨G₂, q₂, lift₂, prods, hG₂, hlift₂, hprods⟩ :=
      append_cauchy_prod_wires q₁ (fun r => lift₁ (u r)) (fun r => lift₁ (v r))
        (fun r => (hlift₁ (u r)).trans (hu r)) (fun r => (hlift₁ (v r)).trans (hv r))
        (by omega) (l + 1) le_rfl
    obtain ⟨G₃, q₃, lift₃, wSum, hG₃, hlift₃, hAdd, _⟩ :=
      append_fold_binop q₂ .add (lift₂ (lift₁ w0)) (l + 1) prods
    refine ⟨G₃, q₃, fun w => lift₃ (lift₂ (lift₁ w)),
      Fin.snoc (fun i => lift₃ (lift₂ (wPrev i))) wSum,
      by have : (l + 1) * (2 * (d + 1)) = l * (2 * (d + 1)) + 2 * (d + 1) := by ring
         omega,
      fun w => by rw [hlift₃, hlift₂, hlift₁], fun r => ?_⟩
    induction r using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, hAdd rfl (by rw [hlift₂, hlift₁, hw0]), Fin.val_last, finSuccCoeff_mul,
        ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => hprods j
    | cast j => simpa [Fin.snoc_castSucc, hlift₃, hlift₂] using hwPrev j

/-- Pointwise addition gate expansion for `d + 1` coefficient wires. -/
private theorem append_pointwise_add_wires {m G d : ℕ} (q : Program (arithSignature K) m G)
    {P Q : MvPolynomial (Fin (m + 1)) K} (u v : Fin (d + 1) → Wire m G)
    (hu : ∀ r : Fin (d + 1), q.trace (arithInterpretationWith K C) X (u r) = finSuccCoeff r.val P)
    (hv : ∀ r : Fin (d + 1), q.trace (arithInterpretationWith K C) X (v r) = finSuccCoeff r.val Q) :
    ∀ len ≤ d + 1,
      ∃ (G' : ℕ) (q' : Program (arithSignature K) m G')
        (lift : Wire m G → Wire m G') (wNew : Fin len → Wire m G'),
        G' ≤ G + len ∧
        (∀ w, q'.trace (arithInterpretationWith K C) X (lift w) =
          q.trace (arithInterpretationWith K C) X w) ∧
        (∀ r : Fin len,
          q'.trace (arithInterpretationWith K C) X (wNew r) = finSuccCoeff r.val (P + Q))
  | 0, _ => ⟨G, q, id, Fin.elim0, le_rfl, fun _ => rfl, fun r => r.elim0⟩
  | l + 1, hle => by
    obtain ⟨G₁, q₁, lift₁, wPrev, hG₁, hlift₁, hwPrev⟩ :=
      append_pointwise_add_wires q u v hu hv l (by omega)
    let rLast : Fin (d + 1) := ⟨l, by omega⟩
    let lAdd : Line (arithSignature K) m G₁ := ⟨.add, ![lift₁ (u rLast), lift₁ (v rLast)]⟩
    refine ⟨G₁ + 1, q₁.gate lAdd, fun w => (lift₁ w).castSucc,
      Fin.snoc (fun i => (wPrev i).castSucc) (.gate (Fin.last G₁)),
      by omega, fun w => by rw [Program.trace_gate_castSucc, hlift₁], fun r => ?_⟩
    induction r using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Program.trace_gate_last, lAdd, arithInterpretationWith,
        Matrix.cons_val_zero, Matrix.cons_val_one, hlift₁, hu, hv, finSuccCoeff_add, rLast,
        Fin.val_last]
    | cast j => simpa [Fin.snoc_castSucc, Program.trace_gate_castSucc] using hwPrev j

/-- Single gate-extension step for `finSuccCoeff`, appending at most `2 * (d + 1) ^ 2 + 1` gates. -/
private theorem append_finSuccCoeff_gate_step {m k G d : ℕ}
    (p : Program (arithSignature K) (m + 1) k) (line : Line (arithSignature K) (m + 1) k)
    (q : Program (arithSignature K) m G) (w0 : Wire m G)
    (φ : Wire (m + 1) k → Fin (d + 1) → Wire m G)
    (hw0 : q.trace (arithInterpretationWith K C) X w0 = 0)
    (hφ : ∀ w (r : Fin (d + 1)),
      q.trace (arithInterpretationWith K C) X (φ w r) =
        finSuccCoeff r.val (p.trace (arithInterpretationWith K C) X w)) :
    ∃ (G' : ℕ) (q' : Program (arithSignature K) m G')
      (lift : Wire m G → Wire m G') (wNew : Fin (d + 1) → Wire m G'),
      G' ≤ G + (2 * (d + 1) ^ 2 + 1) ∧
      (∀ u, q'.trace (arithInterpretationWith K C) X (lift u) =
        q.trace (arithInterpretationWith K C) X u) ∧
      (∀ r : Fin (d + 1), q'.trace (arithInterpretationWith K C) X (wNew r) =
        finSuccCoeff r.val
          ((p.gate line).trace (arithInterpretationWith K C) X (.gate (Fin.last k)))) := by
  rcases line with ⟨op, wires⟩
  cases op with
  | const a =>
    refine ⟨G + 1, q.gate ⟨.const a, Fin.elim0⟩, Wire.castSucc,
      fun r => if r.val = 0 then .gate (Fin.last G) else w0.castSucc,
      by omega, fun u => Program.trace_gate_castSucc _ _ _ _ _, fun r => ?_⟩
    rw [Program.trace_gate_last]
    simp only [arithInterpretationWith, finSuccCoeff_C]
    split_ifs
    · rw [Program.trace_gate_last]
      rfl
    · rw [Program.trace_gate_castSucc, hw0]
  | add =>
    obtain ⟨G', q', lift, wNew, hG', hlift, hwNew⟩ :=
      append_pointwise_add_wires q (φ (wires 0)) (φ (wires 1))
        (hφ (wires 0)) (hφ (wires 1)) (d + 1) le_rfl
    refine ⟨G', q', lift, wNew, by nlinarith, hlift, fun r => ?_⟩
    rw [Program.trace_gate_last]
    simpa [arithInterpretationWith] using hwNew r
  | mul =>
    obtain ⟨G', q', lift, wNew, hG', hlift, hwNew⟩ :=
      append_cauchy_mul_wires q w0 hw0 (φ (wires 0)) (φ (wires 1))
        (hφ (wires 0)) (hφ (wires 1)) (d + 1) le_rfl
    refine ⟨G', q', lift, wNew,
      by have : (d + 1) * (2 * (d + 1)) = 2 * (d + 1) ^ 2 := by ring
         omega, hlift, fun r => ?_⟩
    rw [Program.trace_gate_last]
    simpa [arithInterpretationWith] using hwNew r

/-- Program-level single-variable coefficient extraction up to degree `d`. -/
private theorem exists_program_finSuccCoeff {m g : ℕ}
    (p : Program (arithSignature K) (m + 1) g) (d : ℕ) :
    ∃ (G : ℕ) (q : Program (arithSignature K) m G)
      (w0 w1 : Wire m G) (φ : Wire (m + 1) g → Fin (d + 1) → Wire m G),
      q.trace (arithInterpretationWith K C) X w0 = 0 ∧
      q.trace (arithInterpretationWith K C) X w1 = 1 ∧
      (∀ w (r : Fin (d + 1)),
        q.trace (arithInterpretationWith K C) X (φ w r) =
          finSuccCoeff r.val (p.trace (arithInterpretationWith K C) X w)) ∧
      G ≤ g * (2 * (d + 1) ^ 2 + 1) + 2 := by
  induction p with
  | empty =>
    let w0 : Wire m 2 := .gate 0
    let w1 : Wire m 2 := .gate 1
    have hw0 := trace_zeroOneProgram_zero (K := K) m
    have hw1 := trace_zeroOneProgram_one (K := K) m
    let φ : Wire (m + 1) 0 → Fin (d + 1) → Wire m 2
      | .input i, r =>
        Fin.cases (if r.val = 1 then w1 else w0) (fun j => if r.val = 0 then .input j else w0) i
      | .gate j, _ => j.elim0
    refine ⟨2, zeroOneProgram K m, w0, w1, φ, hw0, hw1, fun w r => ?_, by simp⟩
    cases w with
    | gate j => exact j.elim0
    | input i =>
      induction i using Fin.cases with
      | zero =>
        simp only [φ, Fin.cases_zero, Program.trace_input, finSuccCoeff_X_zero]
        split_ifs <;> simp [w0, w1, hw0, hw1]
      | succ j =>
        simp only [φ, Fin.cases_succ, Program.trace_input, finSuccCoeff_X_succ]
        split_ifs <;> simp [w0, hw0]
  | @gate k p line ih =>
    obtain ⟨G, q, w0, w1, φ, hw0, hw1, hφ, hG⟩ := ih
    obtain ⟨G', q', lift, wNew, hG', hlift, hwNew⟩ :=
      append_finSuccCoeff_gate_step p line q w0 φ hw0 hφ
    let φ' : Wire (m + 1) (k + 1) → Fin (d + 1) → Wire m G'
      | .input i, r => lift (φ (.input i) r)
      | .gate j, r =>
        if hjl : j = Fin.last k then wNew r
        else lift (φ (.gate ⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
          fun h => hjl (Fin.ext h)⟩) r)
    refine ⟨G', q', lift w0, lift w1, φ',
      by rw [hlift, hw0], by rw [hlift, hw1], fun w r => ?_,
      by have : (k + 1) * (2 * (d + 1) ^ 2 + 1) =
            k * (2 * (d + 1) ^ 2 + 1) + (2 * (d + 1) ^ 2 + 1) := by ring
         omega⟩
    cases w with
    | input i => simp only [φ', hlift, hφ, Program.trace_input]
    | gate j =>
      induction j using Fin.lastCases with
      | last => simpa only [φ', ↓reduceDIte] using hwNew r
      | cast j' =>
        simp only [φ', Fin.castSucc_ne_last j', ↓reduceDIte, hlift, hφ]
        exact congrArg (finSuccCoeff r.val)
          (Program.trace_gate_castSucc p line
            (arithInterpretationWith K C) X (Wire.gate j')).symm

/-- **Single-variable Strassen coefficient extraction** (adapting
[Strassen, Section 1][Strassen1973b]): given an arithmetic circuit `c` on `m + 1` variables over a
commutative semiring `K` and a degree bound `d`, for every `r ≤ d` there is a circuit on `m`
variables of size at most `c.size * (2 * (d + 1) ^ 2 + 1) + 2` computing
`finSuccCoeff r (c.polynomial 0)`. -/
theorem exists_circuit_finSuccCoeff {m : ℕ} (c : Circuit (arithSignature K) (m + 1) 1) (d : ℕ) :
    ∀ r ≤ d, ∃ c' : Circuit (arithSignature K) m 1,
      c'.polynomial 0 = finSuccCoeff r (c.polynomial 0) ∧
      c'.size ≤ c.size * (2 * (d + 1) ^ 2 + 1) + 2 := by
  intro r hr
  obtain ⟨G, q, _, _, φ, _, _, hφ, hG⟩ := exists_program_finSuccCoeff c.program d
  refine ⟨⟨q, fun _ => φ (c.outputs 0) ⟨r, Nat.lt_succ_of_le hr⟩⟩, ?_, hG⟩
  simpa [Circuit.polynomial, Circuit.eval] using hφ (c.outputs 0) ⟨r, Nat.lt_succ_of_le hr⟩

end SemiringConstructions

/-! ### Weight-tagged Boolean sums and collapse of `VW[t]` under `VNP ⊆ VP` -/

section CollapseTheorem

variable {K : Type u} [CommRing K]

/-- Weight-tagging polynomial `∏_{j < q} (T * Y_j + 1 - Y_j)` on `(p + 1) + q` variables, with
`T = X 0` and `Y_j = X ((p + 1) + j)`. -/
private noncomputable def weightTagPoly (p q : ℕ) : MvPolynomial (Fin ((p + 1) + q)) K :=
  ∏ j : Fin q,
    (X (Fin.castAdd q (0 : Fin (p + 1))) * X (Fin.natAdd (p + 1) j) +
      1 - X (Fin.natAdd (p + 1) j))

/-- Embed `Fin (p + q)` into `Fin ((p + 1) + q)` by inserting the tag variable `T` at index `0`. -/
private def shiftVarMap (p q : ℕ) : Fin (p + q) → Fin ((p + 1) + q) :=
  Fin.addCases (fun i => Fin.castAdd q i.succ) (fun j => Fin.natAdd (p + 1) j)

/-- Under a Boolean assignment `e : Fin q → Bool`, `weightTagPoly p q` evaluates to `X 0` raised to
the Hamming weight of `e`. -/
private theorem projection_weightTagPoly (p q : ℕ) (e : Fin q → Bool) :
    projection (booleanAssignment (n := p + 1) e) (weightTagPoly (K := K) p q) =
      X (0 : Fin (p + 1)) ^ (Finset.univ.filter fun j => e j = true).card := by
  unfold weightTagPoly
  rw [map_prod]
  have hterm : ∀ j : Fin q,
      projection (K := K) (booleanAssignment (n := p + 1) e)
        (X (Fin.castAdd q (0 : Fin (p + 1))) * X (Fin.natAdd (p + 1) j) +
          1 - X (Fin.natAdd (p + 1) j)) =
      if e j = true then X (0 : Fin (p + 1)) else 1 := fun j => by
    rw [map_sub, map_add, map_mul, map_one, projection_X, projection_X]
    simp only [booleanAssignment, Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr]
    cases e j <;> simp
  rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]

/-- Boolean evaluation commutes with shifting the first `p` variables past `X 0`. -/
private theorem projection_rename_shiftVarMap {p q : ℕ} (e : Fin q → Bool)
    (P : MvPolynomial (Fin (p + q)) K) :
    projection (booleanAssignment (n := p + 1) e) (rename (shiftVarMap p q) P) =
      rename Fin.succ (projection (booleanAssignment (n := p) e) P) := by
  change ((projection (booleanAssignment e)).comp (rename (shiftVarMap p q))) P =
    ((rename Fin.succ).comp (projection (booleanAssignment e))) P
  congr 1
  refine algHom_ext fun idx => ?_
  induction idx using Fin.addCases with
  | left i => simp [shiftVarMap, booleanAssignment]
  | right j => cases e j <;> simp [shiftVarMap, booleanAssignment]

/-- The `X 0 ^ k` coefficient of `booleanSum q (rename (shiftVarMap p q) P * weightTagPoly p q)` is
`weightKBooleanSum q k P`. -/
private theorem finSuccCoeff_booleanSum_weightTag {p q : ℕ} (k : ℕ)
    (P : MvPolynomial (Fin (p + q)) K) :
    finSuccCoeff k
      (booleanSum q (rename (shiftVarMap p q) P * weightTagPoly (K := K) p q)) =
      weightKBooleanSum q k P := by
  rw [booleanSum, finSuccCoeff, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  have hterm : ∀ e : Fin q → Bool,
      Polynomial.lcoeff (MvPolynomial (Fin p) K) k
        (MvPolynomial.finSuccEquiv K p
          (projection (booleanAssignment e)
            (rename (shiftVarMap p q) P * weightTagPoly (K := K) p q))) =
      if (Finset.univ.filter fun j => e j = true).card = k then
        projection (booleanAssignment e) P
      else 0 := fun e => by
    rw [Polynomial.lcoeff_apply, map_mul, projection_rename_shiftVarMap, projection_weightTagPoly,
      map_mul, map_pow, finSuccEquiv_X_zero]
    have hC : MvPolynomial.finSuccEquiv K p (rename Fin.succ (projection (booleanAssignment e) P)) =
        Polynomial.C (projection (booleanAssignment e) P) := by
      change ((MvPolynomial.finSuccEquiv K p).toAlgHom.comp (rename Fin.succ))
          (projection (booleanAssignment e) P) =
        (Polynomial.CAlgHom (R := K) (A := MvPolynomial (Fin p) K))
          (projection (booleanAssignment e) P)
      congr 1
      exact algHom_ext fun i => by simp [finSuccEquiv_X_succ]
    rw [hC, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp_all
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rfl

/-- Multiplying a polynomial-size unbounded fan-in p-family by `weightTagPoly` produces a family in
`VP K`. -/
private theorem weightTaggedFamily_mem_VP {p q : ℕ → ℕ}
    {c : ∀ n, Circuit (unboundedArithSignature K) (p n + q n) 1}
    (hp : PolynomiallyBounded p) (hq : PolynomiallyBounded q)
    (hcSize : PolynomiallyBounded fun n => unboundedSize (c n))
    (hcDeg : PolynomiallyBounded fun n => (unboundedPolynomial (c n) 0).totalDegree) :
    ({ vars := fun n => (p n + 1) + q n
       poly := fun n => rename (shiftVarMap (p n) (q n)) (unboundedPolynomial (c n) 0) *
         weightTagPoly (K := K) (p n) (q n) } : PolynomialFamily K) ∈ VP K := by
  rw [mem_VP_iff]
  refine ⟨⟨(hp.add (PolynomiallyBounded.const 1)).add hq, ?_⟩,
    fun n => (unboundedSize (c n) + 2 + (p n + q n)) + (10 * q n + 1) + 1, by fun_prop, fun n => ?_⟩
  · have hpoly : PolynomiallyBounded
        (fun n => (unboundedPolynomial (c n) 0).totalDegree + 2 * q n) := by fun_prop
    refine hpoly.mono_of_le fun n => ?_
    dsimp only [weightTagPoly]
    total_degree
    simp only [Finset.card_univ, Fintype.card_fin, show max (1 + 1) 1 = 2 by decide]
    omega
  · obtain ⟨dc, hdcPoly, hdcSize⟩ := exists_binary_circuit_of_unbounded (c n)
    have hbase : ComputedWithin (unboundedPolynomial (c n) 0)
        (unboundedSize (c n) + 2 + (p n + q n)) :=
      ⟨p n + q n, id, dc, by omega, by rw [rename_id, AlgHom.id_apply, hdcPoly]⟩
    have htag : ComputedWithin (weightTagPoly (K := K) (p n) (q n)) (10 * q n + 1) := by
      unfold weightTagPoly
      have hfac : ∀ j ∈ (Finset.univ : Finset (Fin (q n))),
          ComputedWithin
            (X (Fin.castAdd (q n) (0 : Fin (p n + 1))) * X (Fin.natAdd (p n + 1) j) +
              1 - X (Fin.natAdd (p n + 1) j) :
                MvPolynomial (Fin ((p n + 1) + q n)) K) 9 := fun j _ => by
        have hmul := (computedWithin_X (K := K) (Fin.castAdd (q n) (0 : Fin (p n + 1)))).mul
          (computedWithin_X (Fin.natAdd (p n + 1) j))
        have hadd : ComputedWithin
            (X (Fin.castAdd (q n) (0 : Fin (p n + 1))) * X (Fin.natAdd (p n + 1) j) + C 1 :
              MvPolynomial (Fin ((p n + 1) + q n)) K) 5 := hmul.add (computedWithin_C 1)
        have hneg : ComputedWithin
            (C (-1 : K) * X (Fin.natAdd (p n + 1) j) :
              MvPolynomial (Fin ((p n + 1) + q n)) K) 3 :=
          (computedWithin_C (-1)).mul (computedWithin_X _)
        simpa [sub_eq_add_neg] using hadd.add hneg
      simpa [Nat.mul_comm] using ComputedWithin.prod Finset.univ hfac
    exact (hbase.rename (shiftVarMap (p n) (q n))).mul htag

/-- **[Bläser and Engels, Theorem 6.4 and following remark][BlaserEngels2019]:** over every
commutative ring `K`, if `VNP K ⊆ VP K` (in particular if `VP K = VNP K`), then `VFPT K = VW K t`
for every `t : ℕ`. -/
theorem VFPT_eq_VW_of_VNP_subset_VP (hCollapse : VNP K ⊆ VP K) (t : ℕ) :
    VFPT K = VW K t := by
  refine Set.Subset.antisymm ?_ ?_
  · induction t with
    | zero => exact VFPT_eq_VW_zero.subset
    | succ s ih => exact ih.trans (VW_subset_VW_succ s)
  · rintro f ⟨hfP, p, q, _, c, hp, hq, hcSize, hcDeg, _, _, hsubst⟩
    have hG_VP := weightTaggedFamily_mem_VP hp hq hcSize hcDeg
    let F : PolynomialFamily K :=
      { vars := fun n => p n + 1
        poly := fun n => booleanSum (q n)
          (rename (shiftVarMap (p n) (q n)) (unboundedPolynomial (c n) 0) *
            weightTagPoly (K := K) (p n) (q n)) }
    obtain ⟨_, cF, hcFSize, hcFPoly⟩ := hCollapse (show F ∈ VNP K from ⟨q, _, hG_VP, fun _ => rfl⟩)
    let gFam : ParamPolynomialFamily K :=
      weightKSumFamily p q fun n => unboundedPolynomial (c n) 0
    have hgP : gFam.IsParamPFamily := weightKSumFamily_isParamPFamily hp hcDeg
    have hgCirc : ∀ n k, ∃ circ : Circuit (arithSignature K) (p n) 1,
        circ.polynomial 0 = gFam.poly n k ∧
        circ.size ≤ (cF n).size * (2 * (q n + 1) ^ 2 + 1) + 2 := fun n k => by
      by_cases hk : k ≤ q n
      · obtain ⟨c', hc'Poly, hc'Size⟩ :=
          exists_circuit_finSuccCoeff (m := p n) (cF n) (q n) k hk
        refine ⟨c', ?_, hc'Size⟩
        rw [hc'Poly, hcFPoly n, finSuccCoeff_booleanSum_weightTag]
        rfl
      · refine ⟨Circuit.oneGate (.const 0) Fin.elim0, ?_, by simp⟩
        simp only [Circuit.polynomial, Circuit.eval_oneGate, arithInterpretationWith, map_zero,
          gFam, weightKSumFamily, weightKBooleanSum]
        refine (Finset.sum_eq_zero fun u hu => ?_).symm
        have hcard := (Finset.mem_filter.mp hu).2
        have hle : (Finset.univ.filter fun j : Fin (q n) => u j = true).card ≤ q n := by
          simpa using (Finset.univ.filter fun j : Fin (q n) => u j = true).card_le_univ
        omega
    choose cg hcgPoly hcgSize using hgCirc
    have hpoly : PolynomiallyBounded (fun n => (cF n).size * (2 * (q n + 1) ^ 2 + 1) + 2) := by
      fun_prop
    exact VFPT.of_isFptSubstitution
      ⟨hgP, cg, (FptBounded.of_poly hpoly).mono_of_le hcgSize, hcgPoly⟩ hfP hsubst

/-- Degree-parameterized collapse: if `VNP K ⊆ VP K` over a commutative ring `K`, then
`VFPTDeg K = VWDeg K t` for every `t : ℕ`. -/
theorem VFPTDeg_eq_VWDeg_of_VNP_subset_VP (hCollapse : VNP K ⊆ VP K) (t : ℕ) :
    VFPTDeg K = VWDeg K t := by
  ext f
  simp [VFPTDeg, VWDeg, VFPT_eq_VW_of_VNP_subset_VP hCollapse t]

/-- **[Bläser and Engels, Theorem 6.4 and following remark][BlaserEngels2019]:** if
`VFPT K ≠ VW K t` for any `t : ℕ` (in particular `t = 1`, Theorem 6.4), then `VP K ≠ VNP K`. -/
theorem VP_ne_VNP_of_VFPT_ne_VW {t : ℕ} (h : VFPT K ≠ VW K t) : VP K ≠ VNP K :=
  fun hEq => h (VFPT_eq_VW_of_VNP_subset_VP hEq.symm.subset t)

end CollapseTheorem

end Cslib.Circuits.Arithmetic
