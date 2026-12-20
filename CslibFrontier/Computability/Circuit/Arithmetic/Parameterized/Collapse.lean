/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Parameterized.VFPT
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.TotalDegree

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

/-- Binary fold for `r`-ary addition (`isMul = false`) or multiplication (`isMul = true`). -/
private def foldBinop (isMul : Bool) : (r : ℕ) → Circuit (arithSignature K) r 1
  | 0 => Circuit.oneGate (σ := arithSignature K) (ArithOp.const (if isMul then 1 else 0)) Fin.elim0
  | r + 1 =>
    (Circuit.oneGate (σ := arithSignature K) (if isMul then ArithOp.mul else ArithOp.add)
      (by cases isMul <;> exact ![0, 1])).comp
      (Circuit.pi ![(foldBinop isMul r).comp (Circuit.wiring _ Fin.castSucc),
        Circuit.wiring _ ![Fin.last r]])

private theorem size_foldBinop (isMul : Bool) : ∀ r, (foldBinop (K := K) isMul r).size = r + 1
  | 0 => by simp [foldBinop]
  | r + 1 => by simp [foldBinop, size_foldBinop isMul r]

private theorem eval_foldBinop {A : Type*} [CommSemiring A] (φ : K →+* A) :
    ∀ (isMul : Bool) (r : ℕ) (x : Fin r → A),
      (foldBinop isMul r).eval (arithInterpretationWith K φ) x 0 =
        if isMul then ∏ i, x i else ∑ i, x i
  | isMul, 0, x => by cases isMul <;> simp [foldBinop, arithInterpretationWith]
  | isMul, r + 1, x => by
    cases isMul <;>
      simp [foldBinop, arithInterpretationWith, eval_foldBinop φ,
        Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]

/-- Every unbounded fan-in arithmetic circuit `c` over a commutative semiring `K` is simulated by a
binary arithmetic circuit of size at most `unboundedSize c + 2`. -/
theorem exists_binary_circuit_of_unbounded {m : ℕ}
    (c : Circuit (unboundedArithSignature K) m 1) :
    ∃ d : Circuit (arithSignature K) m 1,
      d.polynomial 0 = unboundedPolynomial c 0 ∧ d.size ≤ unboundedSize c + 2 := by
  let impl : ∀ op : UnboundedArithOp K, Circuit (arithSignature K) op.arity 1
    | .add r => foldBinop false r
    | .mul r => foldBinop true r
    | .const a => Circuit.oneGate (σ := arithSignature K) (ArithOp.const a) Fin.elim0
  refine ⟨c.simulate impl,
    congrFun (congrFun (c.eval_simulate impl (I := unboundedArithInterpWith C)
      (J := arithInterpretationWith K C) fun op x => funext fun j => by
        fin_cases j
        cases op <;> simp [impl, eval_foldBinop, unboundedArithInterpWith, arithInterpretationWith])
      X) 0, ?_⟩
  rw [Circuit.size_simulate, Program.cost_eq_sum]
  exact (Finset.sum_congr rfl fun i _ => by
    cases (c.program.lines i).op <;> simp [impl, size_foldBinop, UnboundedArithOp.arity]).trans_le
    (Nat.le_add_right _ 2)

/-! ### Single-variable Strassen coefficient extraction -/

/-- The `X 0 ^ r` coefficient of `P : MvPolynomial (Fin (m + 1)) K`, viewed as a polynomial in the
remaining `m` variables `X 1, …, X m` via `MvPolynomial.finSuccEquiv`. -/
noncomputable def finSuccCoeff {m : ℕ} (r : ℕ) (P : MvPolynomial (Fin (m + 1)) K) :
    MvPolynomial (Fin m) K :=
  (MvPolynomial.finSuccEquiv K m P).coeff r

/-- Circuit computing `∑ a : Fin (k + 1), x (f a).1 * x (f a).2` in `2 * k + 1` binary gates. -/
private def sumProdC {n : ℕ} :
    (k : ℕ) → (Fin (k + 1) → Fin n × Fin n) → Circuit (arithSignature K) n 1
  | 0, f => Circuit.oneGate (σ := arithSignature K) ArithOp.mul ![(f 0).1, (f 0).2]
  | k + 1, f =>
    (Circuit.oneGate (σ := arithSignature K) ArithOp.add ![0, 1]).comp
      (Circuit.pi ![sumProdC k (f ∘ Fin.castSucc),
        Circuit.oneGate (σ := arithSignature K) ArithOp.mul
          ![(f (Fin.last _)).1, (f (Fin.last _)).2]])

omit [CommSemiring K] in
private theorem size_sumProdC {n : ℕ} :
    ∀ (k : ℕ) (f : Fin (k + 1) → Fin n × Fin n), (sumProdC (K := K) k f).size = 2 * k + 1
  | 0, _ => rfl
  | k + 1, f => by simp [sumProdC, size_sumProdC k]; omega

private theorem eval_sumProdC {n : ℕ} {A : Type*} [CommSemiring A] (φ : K →+* A) :
    ∀ (k : ℕ) (f : Fin (k + 1) → Fin n × Fin n) (x : Fin n → A),
      (sumProdC k f).eval (arithInterpretationWith K φ) x 0 = ∑ a, x (f a).1 * x (f a).2
  | 0, f, x => by simp [sumProdC, arithInterpretationWith]
  | k + 1, f, x => by
    simp [sumProdC, arithInterpretationWith, eval_sumProdC φ k, Fin.sum_univ_castSucc]

/-- Gate-replacement block computing the `X 0 ^ 0, …, X 0 ^ d` coefficients of one arithmetic gate
from the coefficient wires of its arguments. -/
private def coeffBlock (d : ℕ) :
    ArithOp K → Circuit (arithSignature K) ((d + 1) + (d + 1)) (d + 1)
  | .const a => Circuit.pi fun r =>
      Circuit.oneGate (σ := arithSignature K) (ArithOp.const (if r.val = 0 then a else 0)) Fin.elim0
  | .add => Circuit.pi fun r =>
      Circuit.oneGate (σ := arithSignature K) ArithOp.add
        ![Fin.castAdd (d + 1) r, Fin.natAdd (d + 1) r]
  | .mul => Circuit.pi fun r => sumProdC r.val fun j =>
      (Fin.castAdd (d + 1) ⟨j, by omega⟩, Fin.natAdd (d + 1) ⟨r - j, by omega⟩)

private theorem size_coeffBlock_le (d : ℕ) (op : ArithOp K) :
    (coeffBlock (K := K) d op).size ≤ 2 * (d + 1) ^ 2 + 1 := by
  cases op with
  | const a | add => simp [coeffBlock]; nlinarith
  | mul =>
    simp only [coeffBlock, Circuit.size_pi, size_sumProdC]
    exact (Finset.sum_le_sum fun r _ => show 2 * r.val + 1 ≤ 2 * (d + 1) by omega).trans
      (by simp; nlinarith)

private theorem eval_coeffBlock {m : ℕ} (d : ℕ) (op : ArithOp K)
    (args : Fin (op.arity) → MvPolynomial (Fin (m + 1)) K)
    (v : Fin ((d + 1) + (d + 1)) → MvPolynomial (Fin m) K)
    (hv : ∀ (h2 : op.arity = 2) (r : Fin (d + 1)),
      v (Fin.castAdd (d + 1) r) = finSuccCoeff r.val (args (Fin.cast h2.symm 0)) ∧
      v (Fin.natAdd (d + 1) r) = finSuccCoeff r.val (args (Fin.cast h2.symm 1)))
    (r : Fin (d + 1)) :
    (coeffBlock d op).eval (arithInterpretationWith K C) v r =
      finSuccCoeff r.val (arithInterpretationWith K C op args) := by
  cases op with
  | const a => simp [coeffBlock, arithInterpretationWith, finSuccCoeff, finSuccEquiv_apply,
      Polynomial.coeff_C, apply_ite C]
  | add =>
    simp only [coeffBlock, Circuit.eval_pi, Circuit.eval_oneGate, Matrix.cons_val_zero,
      Matrix.cons_val_one, (hv rfl r).1, (hv rfl r).2, arithInterpretationWith, finSuccCoeff,
      map_add, Polynomial.coeff_add, Fin.cast_eq_self]
  | mul =>
    simp only [coeffBlock, Circuit.eval_pi, eval_sumProdC, fun j => (hv rfl j).1,
      fun j => (hv rfl j).2, arithInterpretationWith, finSuccCoeff, map_mul, Polynomial.coeff_mul,
      Fin.cast_eq_self]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      ((MvPolynomial.finSuccEquiv K m) (args 0)).coeff a *
        ((MvPolynomial.finSuccEquiv K m) (args 1)).coeff b), Finset.sum_range]

/-- Program-level single-variable coefficient extraction up to degree `d`. -/
private theorem exists_program_finSuccCoeff {m g : ℕ}
    (p : Program (arithSignature K) (m + 1) g) (d : ℕ) :
    ∃ (G : ℕ) (q : Program (arithSignature K) m G)
      (φ : Wire (m + 1) g → Fin (d + 1) → Wire m G),
      0 < G ∧
      (∀ w (r : Fin (d + 1)),
        q.trace (arithInterpretationWith K C) X (φ w r) =
          finSuccCoeff r.val (p.trace (arithInterpretationWith K C) X w)) ∧
      G ≤ g * (2 * (d + 1) ^ 2 + 1) + 2 := by
  induction p with
  | empty =>
    let q0 : Program (arithSignature K) m 2 :=
      ((Program.empty.gate ⟨ArithOp.const 0, Fin.elim0⟩).gate ⟨ArithOp.const 1, Fin.elim0⟩)
    have h0 : q0.trace (arithInterpretationWith K C) X (.gate 0) = 0 := by
      rw [show (Wire.gate 0 : Wire m 2) = (Wire.gate (Fin.last 0)).castSucc from rfl,
        Program.trace_gate_castSucc, Program.trace_gate_last]
      simp [arithInterpretationWith]
    have h1 : q0.trace (arithInterpretationWith K C) X (.gate 1) = 1 := by
      simpa [arithInterpretationWith] using Program.trace_gate_last
        (Program.empty.gate ⟨ArithOp.const 0, Fin.elim0⟩) ⟨ArithOp.const 1, Fin.elim0⟩
        (arithInterpretationWith K C) X
    refine ⟨2, q0, fun
        | .input i, r => Fin.cases (if r.val = 1 then .gate 1 else .gate 0)
            (fun j => if r.val = 0 then .input j else .gate 0) i
        | .gate j, _ => j.elim0, by omega, ?_, by simp⟩
    rintro (i | j) r
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccCoeff, finSuccEquiv_X_zero, Polynomial.coeff_X, h0, h1,
          apply_ite (q0.trace (arithInterpretationWith K C) X)]
      · simp [finSuccCoeff, finSuccEquiv_X_succ, Polynomial.coeff_C, h0,
          apply_ite (q0.trace (arithInterpretationWith K C) X)]
    · exact j.elim0
  | @gate k p line ih =>
    obtain ⟨G, q, φ, hGpos, hφ, hG⟩ := ih
    obtain ⟨op, ws⟩ := line
    let B := coeffBlock (K := K) d op
    let feed : Fin ((d + 1) + (d + 1)) → Wire m G := match op, ws with
      | .const _, _ => fun _ => .gate ⟨0, hGpos⟩
      | .add, ws | .mul, ws => Fin.append (φ (ws 0)) (φ (ws 1))
    refine ⟨G + B.size, q.append feed B.program, fun
        | .input i, r => (φ (.input i) r).castAdd B.size
        | .gate j, r => Fin.lastCases (Program.appendedWire feed (B.outputs r))
            (fun j' => (φ (.gate j') r).castAdd B.size) j,
      by omega, ?_, by nlinarith [size_coeffBlock_le (K := K) d op]⟩
    rintro (i | j) r
    · exact (Program.trace_append_castAdd ..).trans (hφ _ _)
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.lastCases_last, Program.trace_append_appendedWire, Program.trace_gate_last]
        exact eval_coeffBlock d op _ _ (fun h2 s => by
          cases op <;> cases h2 <;>
            simp only [feed, Fin.append_left, Fin.append_right, hφ, Fin.cast_eq_self, and_self]) r
      · simp only [Fin.lastCases_castSucc, Program.trace_append_castAdd, hφ]
        exact congrArg (finSuccCoeff r.val)
          (Program.trace_gate_castSucc p ⟨op, ws⟩ _ X (.gate j')).symm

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
  obtain ⟨G, q, φ, _, hφ, hG⟩ := exists_program_finSuccCoeff c.program d
  exact ⟨⟨q, fun _ => φ (c.outputs 0) ⟨r, Nat.lt_succ_of_le hr⟩⟩, hφ _ _, hG⟩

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
  rw [weightTagPoly, map_prod, Finset.prod_congr rfl fun j _ =>
    show projection (booleanAssignment (n := p + 1) e) _ =
        if e j = true then X (0 : Fin (p + 1)) else 1 by
      cases he : e j <;> simp [booleanAssignment, he],
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- Boolean evaluation commutes with shifting the first `p` variables past `X 0`. -/
private theorem projection_rename_shiftVarMap {p q : ℕ} (e : Fin q → Bool)
    (P : MvPolynomial (Fin (p + q)) K) :
    projection (booleanAssignment (n := p + 1) e) (rename (shiftVarMap p q) P) =
      rename Fin.succ (projection (booleanAssignment (n := p) e) P) :=
  AlgHom.congr_fun (show ((projection (booleanAssignment (n := p + 1) e)).comp
      (rename (shiftVarMap p q))) = (rename Fin.succ).comp (projection (booleanAssignment e)) from
    algHom_ext fun idx => by
      induction idx using Fin.addCases with
      | left i => simp [shiftVarMap, booleanAssignment]
      | right j => cases e j <;> simp [shiftVarMap, booleanAssignment]) P

/-- The `X 0 ^ k` coefficient of `booleanSum q (rename (shiftVarMap p q) P * weightTagPoly p q)` is
`weightKBooleanSum q k P`. -/
private theorem finSuccCoeff_booleanSum_weightTag {p q : ℕ} (k : ℕ)
    (P : MvPolynomial (Fin (p + q)) K) :
    finSuccCoeff k
      (booleanSum q (rename (shiftVarMap p q) P * weightTagPoly (K := K) p q)) =
      weightKBooleanSum q k P := by
  have hC (Q : MvPolynomial (Fin p) K) :
      MvPolynomial.finSuccEquiv K p (rename Fin.succ Q) = Polynomial.C Q :=
    AlgHom.congr_fun (show (MvPolynomial.finSuccEquiv K p).toAlgHom.comp (rename Fin.succ) =
        Polynomial.CAlgHom (R := K) from algHom_ext fun i => by simp [finSuccEquiv_X_succ]) Q
  rw [booleanSum, finSuccCoeff, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, map_mul, projection_rename_shiftVarMap,
    projection_weightTagPoly, map_pow, finSuccEquiv_X_zero, hC, Polynomial.coeff_C_mul_X_pow,
    eq_comm (a := k), Finset.sum_ite, Finset.sum_const_zero, add_zero]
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
  · refine (show PolynomiallyBounded fun n => (unboundedPolynomial (c n) 0).totalDegree + 2 * q n by
      fun_prop).mono_of_le fun n => ?_
    dsimp only [weightTagPoly]
    total_degree
    simp only [Finset.card_univ, Fintype.card_fin, show max (1 + 1) 1 = 2 by decide]
    omega
  · obtain ⟨dc, hdcPoly, hdcSize⟩ := exists_binary_circuit_of_unbounded (c n)
    refine ComputedWithin.mul
      ⟨p n + q n, shiftVarMap (p n) (q n), dc, by omega, by rw [hdcPoly]⟩ ?_
    simpa [weightTagPoly, Nat.mul_comm, sub_eq_add_neg] using
      ComputedWithin.prod (Finset.univ : Finset (Fin (q n))) fun j _ =>
        (((computedWithin_X (Fin.castAdd (q n) (0 : Fin (p n + 1)))).mul
          (computedWithin_X (Fin.natAdd (p n + 1) j))).add (computedWithin_C 1)).add
          ((computedWithin_C (-1 : K)).mul (computedWithin_X (Fin.natAdd (p n + 1) j)))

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
    obtain ⟨_, cF, hcFSize, hcFPoly⟩ :=
      hCollapse (⟨q, _, weightTaggedFamily_mem_VP hp hq hcSize hcDeg, fun _ => rfl⟩ :
        ({ vars := fun n => p n + 1
           poly := fun n => booleanSum (q n)
             (rename (shiftVarMap (p n) (q n)) (unboundedPolynomial (c n) 0) *
               weightTagPoly (K := K) (p n) (q n)) } : PolynomialFamily K) ∈ VNP K)
    choose cg hcgPoly hcgSize using fun n k => show ∃ circ : Circuit (arithSignature K) (p n) 1,
        circ.polynomial 0 = (weightKSumFamily p q fun n => unboundedPolynomial (c n) 0).poly n k ∧
        circ.size ≤ (cF n).size * (2 * (q n + 1) ^ 2 + 1) + 2 from by
      by_cases hk : k ≤ q n
      · obtain ⟨c', hc'Poly, hc'Size⟩ := exists_circuit_finSuccCoeff (m := p n) (cF n) (q n) k hk
        exact ⟨c', by rw [hc'Poly, hcFPoly n, finSuccCoeff_booleanSum_weightTag]; rfl, hc'Size⟩
      · refine ⟨Circuit.oneGate (.const 0) Fin.elim0, Eq.symm ?_, by simp⟩
        simpa [Circuit.polynomial, arithInterpretationWith, weightKSumFamily,
          weightKBooleanSum, weightKVectors] using Finset.sum_eq_zero fun u hu =>
            absurd (Finset.mem_filter.mp hu).2 <| Nat.ne_of_lt <| lt_of_le_of_lt
              ((Finset.univ.filter _).card_le_univ.trans_eq (Fintype.card_fin _)) (not_le.mp hk)
    exact VFPT.of_isFptSubstitution
      ⟨weightKSumFamily_isParamPFamily hp hcDeg, cg,
        (FptBounded.of_poly (by fun_prop)).mono_of_le hcgSize, hcgPoly⟩ hfP hsubst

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
