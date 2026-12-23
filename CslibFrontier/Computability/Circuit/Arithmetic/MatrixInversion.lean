/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.DivisionElimination
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Computability.Circuit.Arithmetic.Adjugate
import CslibFrontier.Computability.Circuit.CompositionLines
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Tactic.NormNum

/-!
# Matrix inversion circuits from determinant circuits

Over a field `K`, the inverse of a nonsingular matrix `A` is `A.det⁻¹ • A.adjugate`. Applying
reverse-mode differentiation (`Cslib.Circuits.Circuit.exists_gradient`, after [BaurStrassen1983])
to a division-free arithmetic circuit `c` computing `(genericMatrix K n).det` yields a single
circuit with at most `5 * c.size + 2` gates and `3 * c.program.cost ArithOp.mulCost`
multiplications that keeps the determinant at output `0` while computing every partial derivative
`pderiv (finProdFinEquiv (b, a)) (genericMatrix K n).det = adjugate (genericMatrix K n) a b`
(`Cslib.Circuits.Arithmetic.pderiv_det_genericMatrix`). Calling `exists_gradient` directly with
`pderiv_det_genericMatrix`, rather than appending a second copy of `c` to
`Cslib.Circuits.Arithmetic.exists_circuit_adjugate_of_det` (which drops output `0`), avoids
recomputing the determinant.

Embedding that circuit into `Cslib.Circuits.arithDivSignature` via
`Cslib.Circuits.ArithDivOp.ofArith` and composing with `n * n` parallel division gates gives a
circuit with division of at most `5 * c.size + n * n + 2` gates, `3` times as many multiplications
as `c`, and `n * n` divisions (`Cslib.Circuits.Arithmetic.exists_divCircuit_inv_of_det`). It is
formally division-valid (`Cslib.Circuits.Circuit.IsDivisionValid`), computes the inverse of the
generic matrix in `FractionRing (MvPolynomial (Fin (n * n)) K)`, and at every
`A : Matrix (Fin n) (Fin n) K` with `A.det ≠ 0` (entries in row-major order) has a nonzero
denominator at every division gate and evaluates to `A⁻¹`. Combining this with Bird's
division-free determinant circuits (`Cslib.Circuits.Arithmetic.exists_circuit_det`, after
[Bird2011]) gives unconditional inversion circuits of at most `15 * n ^ 4 + n ^ 2 + 22` gates and
`n * n` divisions over every field (`Cslib.Circuits.Arithmetic.exists_divCircuit_inv`), addressing
the matrix-inversion-from-determinant item of `roadmap/circuits.md` (line 21) for division-free
determinant circuits.

## Scope and cost conventions

* `Cslib.Circuits.ArithDivOp.mulCost` counts every multiplication gate (including multiplication
  by a scalar) as `1`, matching `Cslib.Circuits.ArithOp.mulCost`; `Circuit.size` counts every gate
  (additions, multiplications, divisions, and constants) at unit cost.
* Each adjugate entry is divided by the determinant directly, using `n * n` divisions and no extra
  multiplications (`0` divisions when `n = 0`). Factoring out a single `1 / det` gate followed by
  `n * n` multiplications is not packaged separately here.
* The input determinant circuit `c` is division-free (`arithSignature K`); determinant circuits
  that already contain division gates are not treated. As in `Arithmetic/Gradient` and
  `Arithmetic/Adjugate`, only gate counts are bounded, not circuit depth, uniformity, or bit
  complexity. No characteristic or cardinality hypothesis is placed on the field `K`.

## Main definitions

* `Cslib.Circuits.ArithDivOp.mulCost`: unit cost on multiplication gates of `ArithDivOp`.
* `Cslib.Circuits.ArithDivOp.divCost`: unit cost on division gates of `ArithDivOp`.

## Main results

* `Cslib.Circuits.Arithmetic.det_genericMatrix_ne_zero`: the generic determinant is nonzero over
  every nontrivial commutative ring.
* `Cslib.Circuits.Arithmetic.exists_divCircuit_inv_of_det`: matrix inversion in
  `arithDivSignature K` from a division-free determinant circuit, with at most
  `5 * c.size + n * n + 2` gates, `3 * c.program.cost ArithOp.mulCost` multiplications, and `n * n`
  divisions.
* `Cslib.Circuits.Arithmetic.exists_divCircuit_inv`: unconditional matrix inversion circuits of at
  most `15 * n ^ 4 + n ^ 2 + 22` gates and `n * n` divisions over every field.

## References

* [W. Baur and V. Strassen, *The complexity of partial derivatives*][BaurStrassen1983]
* [R. S. Bird, *A simple division-free algorithm for computing determinants*][Bird2011]
-/

public section

namespace Cslib.Circuits

/-- Multiplications cost one; additions, divisions, and constants are free. Multiplication by a
scalar still costs one, matching `ArithOp.mulCost`. -/
@[expose] def ArithDivOp.mulCost {F : Type*} : ArithDivOp F → ℕ
  | .mul => 1
  | .add | .div | .const _ => 0

/-- Divisions cost one; additions, multiplications, and constants are free. -/
@[expose] def ArithDivOp.divCost {F : Type*} : ArithDivOp F → ℕ
  | .div => 1
  | .add | .mul | .const _ => 0

namespace Arithmetic

open MvPolynomial Matrix

/-- The gradient-output index storing `∂ det / ∂ x_{b, a} = adj_{a, b}` for row-major index
`k = finProdFinEquiv (a, b)`. -/
private def transposeSucc {n : ℕ} (k : Fin (n * n)) : Fin (n * n + 1) :=
  (finProdFinEquiv ((finProdFinEquiv.symm k).2, (finProdFinEquiv.symm k).1)).succ

/-- Parallel layer of `n * n` division gates sending `(d, g₀, …)` to `k ↦ g_{transpose k} / d`. -/
private def divByFirstLayer (K : Type*) (n : ℕ) :
    Circuit (arithDivSignature K) (n * n + 1) (n * n) :=
  Circuit.pi fun k => Circuit.oneGate .div ![transposeSucc k, 0]

/-- Every gate of `divByFirstLayer K n` is a division gate whose denominator wire is input `0`. -/
private theorem lines_divByFirstLayer_denom {K : Type*} {n : ℕ}
    (k : Fin (divByFirstLayer K n).size) :
    ∃ ws : Fin 2 → Wire (n * n + 1) (divByFirstLayer K n).size,
      (divByFirstLayer K n).program.lines k = ⟨.div, ws⟩ ∧ ws 1 = .input 0 := by
  obtain ⟨j, k', f, hfin, -, hk⟩ := Circuit.exists_lines_pi _ k
  have hk' : k' = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp k'.isLt)
  subst hk'
  refine ⟨fun a => f (.input (![transposeSucc j, 0] a)), hk.trans ?_, hfin 0⟩
  dsimp only [Circuit.oneGate]
  rw [Program.lines_gate_last]
  rfl

/-- Every division gate of `(divByFirstLayer K n).comp (e.mapOp ArithDivOp.ofArith)` has
denominator evaluating to output `0` of `e.mapOp ArithDivOp.ofArith`. -/
private theorem trace_denom_comp_divByFirstLayer {K L : Type*} {n : ℕ}
    (e : Circuit (arithSignature K) (n * n) (n * n + 1))
    (I : Interpretation (arithDivSignature K) L) (x : Fin (n * n) → L)
    (k : Fin ((divByFirstLayer K n).comp (e.mapOp ArithDivOp.ofArith)).size)
    (ws : Fin 2 → Wire (n * n) ((divByFirstLayer K n).comp (e.mapOp ArithDivOp.ofArith)).size)
    (hk : ((divByFirstLayer K n).comp (e.mapOp ArithDivOp.ofArith)).program.lines k = ⟨.div, ws⟩) :
    ((divByFirstLayer K n).comp (e.mapOp ArithDivOp.ofArith)).program.trace I x (ws 1) =
      (e.mapOp ArithDivOp.ofArith).eval I x 0 := by
  let e' := e.mapOp ArithDivOp.ofArith
  let q := divByFirstLayer K n
  have hk' : (e'.program.append e'.outputs q.program).lines k = ⟨.div, ws⟩ := hk
  change (e'.program.append e'.outputs q.program).trace I x (ws 1) = e'.eval I x 0
  refine Fin.addCases (fun k₁ hk₁ => ?_) (fun k₂ hk₂ => ?_) k hk'
  · have hop := congrArg Line.op hk₁
    rw [Program.lines_append_castAdd, Line.mapWires_op] at hop
    let k₁' : Fin e.size := k₁
    have hop' : ((e.program.mapOp ArithDivOp.ofArith).lines k₁').op = .div := hop
    rw [Program.lines_mapOp, Line.mapOp_op] at hop'
    cases h : (e.program.lines k₁').op <;> rw [h] at hop' <;> cases hop'
  · obtain ⟨ws', hws', hws'1⟩ := lines_divByFirstLayer_denom (K := K) (n := n) k₂
    rw [Program.lines_append_natAdd, hws'] at hk₂
    have hws : ws = Program.appendedWire e'.outputs ∘ ws' := by
      cases hk₂
      rfl
    rw [hws, Function.comp_apply, hws'1, Program.appendedWire_input, Program.trace_append_castAdd]
    rfl

/-- Evaluating `genericMatrix K n` at the row-major entries of `A` recovers `A`. -/
private theorem mapMatrix_eval₂Hom_genericMatrix {K L : Type*} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) {n : ℕ} (A : Matrix (Fin n) (Fin n) L) :
    (eval₂Hom f (fun i => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)).mapMatrix
      (genericMatrix K n) = A := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
    coe_eval₂Hom, eval₂_X, Equiv.symm_apply_apply]

/-- Over every nontrivial commutative ring, the determinant of the generic `n × n` matrix is a
nonzero polynomial (it evaluates to `1` at the identity matrix). -/
theorem det_genericMatrix_ne_zero {K : Type*} [CommRing K] [Nontrivial K] (n : ℕ) :
    (genericMatrix K n).det ≠ 0 := by
  intro h
  let φ := eval₂Hom (RingHom.id K)
    (fun i => (1 : Matrix (Fin n) (Fin n) K) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
  have h1 : φ (genericMatrix K n).det = 1 := by
    rw [RingHom.map_det, mapMatrix_eval₂Hom_genericMatrix, Matrix.det_one]
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- Unified evaluation and nonzero-denominator guarantee for
`(divByFirstLayer K n).comp (e.mapOp ArithDivOp.ofArith)` along any ring homomorphism `f : K →+* L`
into a field `L` and any matrix `A` with `A.det ≠ 0`. -/
private theorem comp_divByFirstLayer_spec {K L : Type*} [CommRing K] [Field L] {n : ℕ}
    (e : Circuit (arithSignature K) (n * n) (n * n + 1))
    (hdet : e.polynomial 0 = (genericMatrix K n).det)
    (hadj : ∀ a b, e.polynomial (finProdFinEquiv (b, a)).succ = adjugate (genericMatrix K n) a b)
    (f : K →+* L) (A : Matrix (Fin n) (Fin n) L) (hA : A.det ≠ 0) :
    let d := (divByFirstLayer K n).comp (e.mapOp ArithDivOp.ofArith)
    let x : Fin (n * n) → L := fun i => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    (∀ (k : Fin d.size) (ws : Fin 2 → Wire (n * n) d.size),
      d.program.lines k = ⟨.div, ws⟩ →
        d.program.trace (arithDivInterpretationWith K f) x (ws 1) ≠ 0) ∧
      ∀ a b, d.eval (arithDivInterpretationWith K f) x (finProdFinEquiv (a, b)) = A⁻¹ a b := by
  intro d x
  let φ : MvPolynomial (Fin (n * n)) K →+* L := eval₂Hom f x
  have heval : ∀ i, (e.mapOp ArithDivOp.ofArith).eval (arithDivInterpretationWith K f) x i =
      φ (e.polynomial i) := fun i => by
    rw [Circuit.eval_mapOp (I := arithInterpretationWith K f)]
    exact (e.eval₂_arithInterpretationWith_mvPolynomial id f x i).symm
  have h0 : (e.mapOp ArithDivOp.ofArith).eval (arithDivInterpretationWith K f) x 0 = A.det := by
    rw [heval 0, hdet, RingHom.map_det, mapMatrix_eval₂Hom_genericMatrix]
  refine ⟨fun k ws hk => ?_, fun a b => ?_⟩
  · rw [trace_denom_comp_divByFirstLayer e _ x k ws hk, h0]
    exact hA
  · have hab : φ (adjugate (genericMatrix K n) a b) = A.adjugate a b := by
      have hm := congrFun (congrFun (φ.map_adjugate (genericMatrix K n)) a) b
      rw [mapMatrix_eval₂Hom_genericMatrix] at hm
      exact hm
    rw [Circuit.eval_comp, divByFirstLayer, Circuit.eval_pi]
    dsimp only
    rw [Circuit.eval_oneGate, arithDivInterpretationWith_div, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, transposeSucc, Equiv.symm_apply_apply, heval,
      hadj a b, hab, h0, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
      div_eq_inv_mul]

/-- **Matrix inversion from a determinant circuit** (after [BaurStrassen1983]): over any field `K`,
if a division-free arithmetic circuit `c` computes `(genericMatrix K n).det` at output `j`, then
there is an arithmetic circuit with division `d` of at most `5 * c.size + n * n + 2` gates,
`3 * c.program.cost ArithOp.mulCost` multiplications, and `n * n` divisions that is formally
division-valid, computes the inverse of the generic matrix in
`FractionRing (MvPolynomial (Fin (n * n)) K)` (output `finProdFinEquiv (a, b)` is entry `(a, b)`),
and on every `A : Matrix (Fin n) (Fin n) K` with `A.det ≠ 0` (supplied in row-major order) has a
nonzero denominator at every division gate and evaluates to `A⁻¹`. -/
theorem exists_divCircuit_inv_of_det {K : Type*} [Field K] {n m : ℕ}
    (c : Circuit (arithSignature K) (n * n) m) (j : Fin m)
    (hc : c.polynomial j = (genericMatrix K n).det) :
    ∃ d : Circuit (arithDivSignature K) (n * n) (n * n),
      d.size ≤ 5 * c.size + n * n + 2 ∧
      d.program.cost ArithDivOp.mulCost = 3 * c.program.cost ArithOp.mulCost ∧
      d.program.cost ArithDivOp.divCost = n * n ∧
      d.IsDivisionValid ∧
      (∀ a b, d.rationalFunction (finProdFinEquiv (a, b)) =
        ((genericMatrix K n).map
          (algebraMap (MvPolynomial (Fin (n * n)) K)
            (FractionRing (MvPolynomial (Fin (n * n)) K))))⁻¹ a b) ∧
      ∀ A : Matrix (Fin n) (Fin n) K, A.det ≠ 0 →
        (∀ (k : Fin d.size) (ws : Fin 2 → Wire (n * n) d.size),
          d.program.lines k = ⟨.div, ws⟩ →
            d.program.trace (arithDivInterpretationWith K id)
              (fun i => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) (ws 1) ≠ 0) ∧
        ∀ a b, d.eval (arithDivInterpretationWith K id)
          (fun i => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
          (finProdFinEquiv (a, b)) = A⁻¹ a b := by
  obtain ⟨e, hsize, hmul, h0, hgrad⟩ := c.exists_gradient j
  have hdet : e.polynomial 0 = (genericMatrix K n).det := h0.trans hc
  have hadj : ∀ a b, e.polynomial (finProdFinEquiv (b, a)).succ =
      adjugate (genericMatrix K n) a b := fun a b => by
    rw [hgrad, hc, pderiv_det_genericMatrix]
  let alg := algebraMap (MvPolynomial (Fin (n * n)) K)
    (FractionRing (MvPolynomial (Fin (n * n)) K))
  have hratDet : ((genericMatrix K n).map alg).det ≠ 0 := by
    have hmap : ((genericMatrix K n).map alg).det = alg (genericMatrix K n).det :=
      (RingHom.map_det alg (genericMatrix K n)).symm
    rw [hmap, Ne, map_eq_zero_iff alg (IsFractionRing.injective _ _)]
    exact det_genericMatrix_ne_zero n
  have hrat := comp_divByFirstLayer_spec e hdet hadj (alg.comp C)
    ((genericMatrix K n).map alg) hratDet
  have hratX : (fun i => ((genericMatrix K n).map alg) (finProdFinEquiv.symm i).1
      (finProdFinEquiv.symm i).2) = ratVar K (n * n) := by
    funext i
    simp only [Matrix.map_apply, genericMatrix, Matrix.of_apply, Prod.mk.eta,
      Equiv.apply_symm_apply, ratVar, alg]
  dsimp only at hrat
  rw [hratX] at hrat
  refine ⟨(divByFirstLayer K n).comp (e.mapOp ArithDivOp.ofArith), ?_, ?_, ?_,
    hrat.1, hrat.2, fun A hA => comp_divByFirstLayer_spec e hdet hadj (RingHom.id K) A hA⟩
  · simp only [Circuit.size_comp, Circuit.size_mapOp, divByFirstLayer, Circuit.size_pi,
      Circuit.size_oneGate, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
    omega
  · have hcomp : ArithDivOp.mulCost ∘ (ArithDivOp.ofArith (F := K)) = ArithOp.mulCost := by
      funext op
      cases op <;> rfl
    rw [Circuit.cost_program_comp, divByFirstLayer, Circuit.cost_program_pi]
    change (e.program.mapOp ArithDivOp.ofArith).cost ArithDivOp.mulCost + _ = _
    rw [Program.cost_mapOp, hcomp, hmul]
    simp only [Circuit.cost_program_oneGate, ArithDivOp.mulCost, Finset.sum_const_zero, add_zero]
  · have hcomp : ArithDivOp.divCost ∘ (ArithDivOp.ofArith (F := K)) = fun _ => 0 := by
      funext op
      cases op <;> rfl
    rw [Circuit.cost_program_comp, divByFirstLayer, Circuit.cost_program_pi]
    change (e.program.mapOp ArithDivOp.ofArith).cost ArithDivOp.divCost + _ = _
    rw [Program.cost_mapOp, hcomp, Program.cost_const]
    simp only [zero_mul, zero_add, Circuit.cost_program_oneGate, ArithDivOp.divCost,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- **Polynomial-size matrix inversion circuits** (after [BaurStrassen1983] and [Bird2011]): over
every field `K` and for every `n : ℕ`, there is an arithmetic circuit with division of at most
`15 * n ^ 4 + n ^ 2 + 22` gates and `n * n` divisions that is formally division-valid, computes the
inverse of the generic `n × n` matrix in `FractionRing (MvPolynomial (Fin (n * n)) K)`, and on
every `A : Matrix (Fin n) (Fin n) K` with `A.det ≠ 0` (supplied in row-major order) has a nonzero
denominator at every division gate and evaluates to `A⁻¹`. -/
theorem exists_divCircuit_inv {K : Type*} [Field K] (n : ℕ) :
    ∃ d : Circuit (arithDivSignature K) (n * n) (n * n),
      d.size ≤ 15 * n ^ 4 + n ^ 2 + 22 ∧
      d.program.cost ArithDivOp.divCost = n * n ∧
      d.IsDivisionValid ∧
      (∀ a b, d.rationalFunction (finProdFinEquiv (a, b)) =
        ((genericMatrix K n).map
          (algebraMap (MvPolynomial (Fin (n * n)) K)
            (FractionRing (MvPolynomial (Fin (n * n)) K))))⁻¹ a b) ∧
      ∀ A : Matrix (Fin n) (Fin n) K, A.det ≠ 0 →
        (∀ (k : Fin d.size) (ws : Fin 2 → Wire (n * n) d.size),
          d.program.lines k = ⟨.div, ws⟩ →
            d.program.trace (arithDivInterpretationWith K id)
              (fun i => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) (ws 1) ≠ 0) ∧
        ∀ a b, d.eval (arithDivInterpretationWith K id)
          (fun i => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
          (finProdFinEquiv (a, b)) = A⁻¹ a b := by
  obtain ⟨c, hc, hsize⟩ := exists_circuit_det (K := K) n
  obtain ⟨d, hd, -, hdiv, hvalid, hrat, heval⟩ := exists_divCircuit_inv_of_det c 0 hc
  refine ⟨d, ?_, hdiv, hvalid, hrat, heval⟩
  rw [sq]
  omega

end Arithmetic

end Cslib.Circuits

end

section Examples

open Cslib.Circuits Cslib.Circuits.Arithmetic

/-- Boundary witness (`n = 0`) over `ℚ`: `0` division gates, formally division-valid, and valid on
the unique `0 × 0` matrix (whose determinant is `1 ≠ 0`). -/
private example :
    ∃ d : Circuit (arithDivSignature ℚ) (0 * 0) (0 * 0),
      d.size ≤ 22 ∧ d.program.cost ArithDivOp.divCost = 0 ∧ d.IsDivisionValid ∧
      (∀ (k : Fin d.size) (ws : Fin 2 → Wire (0 * 0) d.size),
        d.program.lines k = ⟨.div, ws⟩ →
          d.program.trace (arithDivInterpretationWith ℚ id) Fin.elim0 (ws 1) ≠ 0) ∧
      ∀ a b : Fin 0,
        d.eval (arithDivInterpretationWith ℚ id) Fin.elim0 (finProdFinEquiv (a, b)) =
          (Matrix.of Fin.elim0 : Matrix (Fin 0) (Fin 0) ℚ)⁻¹ a b := by
  obtain ⟨d, hsize, hdiv, hvalid, -, heval⟩ := exists_divCircuit_inv (K := ℚ) 0
  let A : Matrix (Fin 0) (Fin 0) ℚ := Matrix.of Fin.elim0
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  obtain ⟨hdenom, hinv⟩ := heval A hA
  have hx : (fun i : Fin (0 * 0) => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) =
      Fin.elim0 := funext fun i => i.elim0
  rw [hx] at hdenom hinv
  exact ⟨d, hsize.trans_eq (by norm_num), hdiv, hvalid, hdenom, hinv⟩

/-- Direct `1 × 1` witness for `exists_divCircuit_inv_of_det` from the zero-gate wiring circuit:
at most `3` gates, `0` multiplications, `1` division, inverting `!![2]` to `1 / 2`. -/
private example :
    ∃ d : Circuit (arithDivSignature ℚ) (1 * 1) (1 * 1),
      d.size ≤ 3 ∧ d.program.cost ArithDivOp.mulCost = 0 ∧
      d.program.cost ArithDivOp.divCost = 1 ∧ d.IsDivisionValid ∧
      (∀ (k : Fin d.size) (ws : Fin 2 → Wire (1 * 1) d.size),
        d.program.lines k = ⟨.div, ws⟩ →
          d.program.trace (arithDivInterpretationWith ℚ id)
            (fun i => (!![(2 : ℚ)] : Matrix (Fin 1) (Fin 1) ℚ)
              (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) (ws 1) ≠ 0) ∧
      d.eval (arithDivInterpretationWith ℚ id)
        (fun i => (!![(2 : ℚ)] : Matrix (Fin 1) (Fin 1) ℚ)
          (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
        (finProdFinEquiv (0, 0)) = 1 / 2 := by
  let c : Circuit (arithSignature ℚ) (1 * 1) 1 := Circuit.wiring (arithSignature ℚ) id
  have hc : c.polynomial 0 = (genericMatrix ℚ 1).det := by
    rw [Matrix.det_fin_one]
    rfl
  obtain ⟨d, hsize, hmul, hdiv, hvalid, -, heval⟩ := exists_divCircuit_inv_of_det c 0 hc
  let A : Matrix (Fin 1) (Fin 1) ℚ := !![2]
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_fin_one]
    norm_num [A]
  obtain ⟨hdenom, hinv⟩ := heval A hA
  have hAinv : A⁻¹ = !![(1 / 2 : ℚ)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    norm_num [A, Matrix.mul_apply]
  refine ⟨d, hsize, hmul, hdiv, hvalid, hdenom, ?_⟩
  rw [hinv 0 0, hAinv]
  rfl

/-- Concrete asymmetric `2 × 2` witness over `ℚ`: `A = !![2, 1; 3, 4]` has `det = 5 ≠ 0` and
`A⁻¹ = !![4 / 5, -1 / 5; -3 / 5, 2 / 5]`, exercising nontrivial division and off-diagonal
transpose indexing. -/
private example :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 3, 4]
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![4 / 5, -1 / 5; -3 / 5, 2 / 5]
    ∃ d : Circuit (arithDivSignature ℚ) (2 * 2) (2 * 2),
      d.size ≤ 266 ∧ d.program.cost ArithDivOp.divCost = 4 ∧ d.IsDivisionValid ∧
      (∀ (k : Fin d.size) (ws : Fin 2 → Wire (2 * 2) d.size),
        d.program.lines k = ⟨.div, ws⟩ →
          d.program.trace (arithDivInterpretationWith ℚ id)
            (fun i => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) (ws 1) ≠ 0) ∧
      ∀ a b : Fin 2,
        d.eval (arithDivInterpretationWith ℚ id)
          (fun i => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
          (finProdFinEquiv (a, b)) = A⁻¹ a b ∧
        A⁻¹ a b = B a b := by
  intro A B
  obtain ⟨d, hsize, hdiv, hvalid, -, heval⟩ := exists_divCircuit_inv (K := ℚ) 2
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  obtain ⟨hdenom, hinv⟩ := heval A hA
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hAinv : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
  exact ⟨d, hsize.trans_eq (by norm_num), hdiv, hvalid, hdenom,
    fun a b => ⟨hinv a b, by rw [hAinv]⟩⟩

end Examples
