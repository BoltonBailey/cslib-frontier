/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Formula
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Effective Higman's Trick

Higman's trick [Higman1940] turns a matrix whose entries are polynomials computed by formulas into
a matrix with affine-linear entries by adding one row and one column per multiplication gate,
without changing the matrix up to invertible row and column operations. This module formalizes the
algebraic and quantitative content of the effective Higman's trick of Garg, Gurvits, Oliveira, and
Wigderson ([GargGurvitsOliveiraWigderson2020], Appendix A.1, Proposition A.2 in
arXiv:1511.03730v4).

Let `Φ` be an `r × c` matrix of division-free arithmetic formulas over `ℤ` in `m` variables, with
`k = mulCount Φ` multiplication gates in total, every entry of size `leafSize + size ≤ s`, and
integer constants of absolute value at most `M`. There are integer coefficient matrices `A₀, A_i`
whose entries have absolute value at most `s * max M 1` such that for any ring `R` and any point
`x : Fin m → R` (for example the free algebra `FreeAlgebra ℤ (Fin m)` and its generators, or a
noncommutative matrix ring), there are invertible matrices `P` and `Q` over `R` such that
`P (Φ(x) ⊕ I_k) Q` has affine-linear entries `A₀ + ∑ i, A_i x_i`.

The bound `s * max M 1` corrects the published statement, which claims that the coefficients keep
the bit complexity of the input constants: once a formula has no multiplications left it is a sum
of leaves, so for instance `x₀ + x₀` and `1 + 1` produce coefficients `2`. This module proves the
uniform algebraic linearization and coefficient bound; it does not formalize the polynomial-time
algorithmic construction or the co-nc-rank corollary of Proposition A.2.

## Main definitions

* `Cslib.Circuits.Arithmetic.Noncommutative.Higman.maxAbsConst`: the largest absolute value of an
  integer constant in a formula.
* `Cslib.Circuits.Arithmetic.Noncommutative.Higman.evalZ`: evaluation of a formula over `ℤ` in any
  ring `R`, mapping constants via `algebraMap ℤ R`.
* `Cslib.Circuits.Arithmetic.Noncommutative.Higman.mulCount`: the total number of multiplication
  gates in a matrix of formulas.
* `Cslib.Circuits.Arithmetic.Noncommutative.Higman.higmanPad`: the block matrix `A ⊕ I_k`, indexed
  by `Fin (r + k) × Fin (c + k)`.

## Main results

* `Cslib.Circuits.Arithmetic.Noncommutative.Higman.Formula.exists_linear_of_cost_eq_zero`: a
  formula without multiplications evaluates to an affine-linear form whose constant term is
  bounded by `size * maxAbsConst` and whose variable coefficients are bounded by `leafSize`.
* `Cslib.Circuits.Arithmetic.Noncommutative.Higman.Formula.exists_eval_eq_add_mul`: a formula with
  a multiplication gate is `a + b * c` for formulas `a`, `b`, `c` with one multiplication less in
  total and no larger size or constants.
* `Cslib.Circuits.Arithmetic.Noncommutative.Higman.exists_higman_linearization`: the effective
  Higman's trick (algebraic linearization with corrected coefficient bound `s * max M 1`).

## Implementation notes

The proof follows the paper's induction on the number of multiplication gates, with two changes.
First, the extra rows and columns are allocated up front: the induction runs inside the fixed
`(r + k) × (c + k)` matrix `Φ ⊕ I_k`, and each step consumes one unused identity row and column.
Second, since the arithmetic basis has no negation, each entry carries a sign bit, so the entry
`-c` created by a step costs no multiplication gate.

## References

* [A. Garg, L. Gurvits, R. Oliveira, and A. Wigderson, *Operator scaling: theory and
  applications*][GargGurvitsOliveiraWigderson2020], Foundations of Computational Mathematics 20(2),
  2020, pp. 223–290 (preliminary version FOCS 2016; arXiv:1511.03730v4, Appendix A.1,
  Proposition A.2).
* [G. Higman, *The units of group-rings*][Higman1940], Proceedings of the London Mathematical
  Society s2-46(1), 1940, pp. 231–248.
-/

public section

namespace Cslib.Circuits.Arithmetic.Noncommutative.Higman

open Cslib.Circuits Finset Matrix

variable {m : ℕ}

/-! ### Formulas over the integer arithmetic basis -/

/-- The largest absolute value of an integer constant occurring in a formula. -/
@[expose] def maxAbsConst : Formula (arithSignature ℤ) m → ℕ
  | .input _ => 0
  | .gate op args =>
    max (match op with
      | .const c => c.natAbs
      | .add => 0
      | .mul => 0) (Finset.univ.sup fun j => maxAbsConst (args j))

/-- Evaluation of a formula over `ℤ` in a ring `R`, with constants mapped by `algebraMap`. -/
@[expose] def evalZ {R : Type*} [Ring R] (x : Fin m → R) (F : Formula (arithSignature ℤ) m) : R :=
  F.eval (arithInterpretationWith ℤ (algebraMap ℤ R)) x

/-- The total number of multiplication gates in a matrix of formulas. -/
@[expose] def mulCount {r c : ℕ} (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) : ℕ :=
  ∑ i, ∑ j, (Φ i j).cost ArithOp.mulCost

/-- The block matrix `A ⊕ I_k`, indexed by `Fin (r + k)` and `Fin (c + k)`. -/
@[expose] def higmanPad {R : Type*} [Zero R] [One R] {r c : ℕ} (A : Matrix (Fin r) (Fin c) R)
    (k : ℕ) : Matrix (Fin (r + k)) (Fin (c + k)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 1)

universe u

namespace Formula

private theorem mulCost_mul : ArithOp.mulCost (F := ℤ) .mul = 1 := rfl
private theorem mulCost_add : ArithOp.mulCost (F := ℤ) .add = 0 := rfl
private theorem mulCost_const (c : ℤ) : ArithOp.mulCost (F := ℤ) (.const c) = 0 := rfl

private theorem maxAbsConst_args_le {op : ArithOp ℤ}
    {args : Fin ((arithSignature ℤ).Arity op) → Formula (arithSignature ℤ) m}
    (j : Fin ((arithSignature ℤ).Arity op)) :
    maxAbsConst (args j) ≤ maxAbsConst (.gate op args) :=
  le_max_of_le_right (Finset.le_sup (f := fun j => maxAbsConst (args j)) (mem_univ j))

/-- A formula without multiplication gates evaluates uniformly across all rings and points to an
affine-linear form `algebraMap c₀ + ∑ i, algebraMap (v i) * x i` with `|c₀| ≤ size * maxAbsConst`
and `|v i| ≤ leafSize`. -/
theorem exists_linear_of_cost_eq_zero :
    ∀ F : Formula (arithSignature ℤ) m, F.cost ArithOp.mulCost = 0 →
      ∃ c₀ : ℤ, ∃ v : Fin m → ℤ,
        (∀ {R : Type u} [Ring R] (x : Fin m → R),
          evalZ x F = algebraMap ℤ R c₀ + ∑ i, algebraMap ℤ R (v i) * x i) ∧
        |c₀| ≤ (F.size * maxAbsConst F : ℕ) ∧ ∀ i, |v i| ≤ (F.leafSize : ℕ)
  | .input i, _ =>
    ⟨0, fun j => if j = i then 1 else 0, fun x => by simp [evalZ], by simp,
      fun j => by dsimp only; split_ifs <;> simp⟩
  | .gate (.const c) args, _ =>
    ⟨c, 0, fun _ => by change algebraMap ℤ _ c = _; simp, by
      rw [show (Formula.gate (σ := arithSignature ℤ) (.const c) args).size = 1 by simp,
        one_mul, Int.abs_eq_natAbs]
      exact_mod_cast le_max_left c.natAbs (Finset.univ.sup fun j => maxAbsConst (args j)),
      fun _ => by simp⟩
  | .gate .mul args, hcost => by
    simp [Formula.cost_gate, Fin.sum_univ_two, mulCost_mul] at hcost
  | .gate .add args, hcost => by
    simp only [Formula.cost_gate, Fin.sum_univ_two, mulCost_add, add_zero] at hcost
    obtain ⟨c₁, v₁, h₁, hc₁, hv₁⟩ := exists_linear_of_cost_eq_zero (args 0) (by omega)
    obtain ⟨c₂, v₂, h₂, hc₂, hv₂⟩ := exists_linear_of_cost_eq_zero (args 1) (by omega)
    refine ⟨c₁ + c₂, v₁ + v₂, fun x => ?_, ?_, fun j => ?_⟩
    · change evalZ x (args 0) + evalZ x (args 1) = _
      simp only [h₁ x, h₂ x, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      abel
    · have hnat : (args 0).size * maxAbsConst (args 0) + (args 1).size * maxAbsConst (args 1) ≤
          (Formula.gate (σ := arithSignature ℤ) .add args).size *
            maxAbsConst (.gate (σ := arithSignature ℤ) .add args) := by
        simp only [Formula.size_gate, Fin.sum_univ_two]
        refine (Nat.add_le_add (Nat.mul_le_mul_left _ (maxAbsConst_args_le 0))
          (Nat.mul_le_mul_left _ (maxAbsConst_args_le 1))).trans ?_
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact (abs_add_le c₁ c₂).trans ((add_le_add hc₁ hc₂).trans (by exact_mod_cast hnat))
    · simp only [Formula.leafSize_gate, Fin.sum_univ_two, Pi.add_apply, Nat.cast_add]
      exact (abs_add_le (v₁ j) (v₂ j)).trans (add_le_add (hv₁ j) (hv₂ j))

/-- A formula with at least one multiplication gate decomposes uniformly as `a + b * c` for formulas
`a`, `b`, `c` built from its subformulas, with one multiplication gate less in total and no larger
sizes or constants. -/
theorem exists_eval_eq_add_mul :
    ∀ F : Formula (arithSignature ℤ) m, 1 ≤ F.cost ArithOp.mulCost →
      ∃ a b c : Formula (arithSignature ℤ) m,
        a.cost ArithOp.mulCost + b.cost ArithOp.mulCost + c.cost ArithOp.mulCost + 1 =
          F.cost ArithOp.mulCost ∧
        (∀ {R : Type u} [Ring R] (x : Fin m → R),
          evalZ x F = evalZ x a + evalZ x b * evalZ x c) ∧
        a.leafSize + a.size ≤ F.leafSize + F.size ∧ b.leafSize + b.size ≤ F.leafSize + F.size ∧
        c.leafSize + c.size ≤ F.leafSize + F.size ∧
        maxAbsConst a ≤ maxAbsConst F ∧ maxAbsConst b ≤ maxAbsConst F ∧
        maxAbsConst c ≤ maxAbsConst F
  | .input _, h => by simp at h
  | .gate (.const _) args, h => by simp [Formula.cost_gate, mulCost_const] at h
  | .gate .mul args, _ => by
    refine ⟨.gate (σ := arithSignature ℤ) (.const 0) Fin.elim0, args 0, args 1,
      by simp [Formula.cost_gate, Fin.sum_univ_two, mulCost_mul, mulCost_const],
      fun _ => by rw [evalZ, Formula.eval_gate]; simp [evalZ], ?_, ?_, ?_,
      by simp [maxAbsConst], maxAbsConst_args_le (op := .mul) 0,
      maxAbsConst_args_le (op := .mul) 1⟩ <;>
    (simp only [Formula.leafSize_gate, Formula.size_gate, Fin.sum_univ_two, univ_eq_empty,
      sum_empty]; omega)
  | .gate .add args, hcost => by
    have ⟨k, hk⟩ : ∃ k : Fin 2, 1 ≤ (args k).cost ArithOp.mulCost := by
      by_cases h0 : 1 ≤ (args 0).cost ArithOp.mulCost
      · exact ⟨0, h0⟩
      · simp only [Formula.cost_gate, Fin.sum_univ_two, mulCost_add, add_zero] at hcost
        exact ⟨1, by omega⟩
    obtain ⟨a, b, c, hc, hev, ha, hb, hcl, hMa, hMb, hMc⟩ := exists_eval_eq_add_mul (args k) hk
    refine ⟨.gate (σ := arithSignature ℤ) .add ![a, args (1 - k)], b, c, ?_, fun x => ?_,
      ?_, ?_, ?_, ?_, hMb.trans (maxAbsConst_args_le (op := .add) k),
      hMc.trans (maxAbsConst_args_le (op := .add) k)⟩
    · rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl <;>
        simp [Formula.cost_gate, Fin.sum_univ_two, mulCost_add] <;> omega
    · change evalZ x (args 0) + evalZ x (args 1) = (evalZ x a + evalZ x (args (1 - k))) + _
      rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
      · rw [hev x, show (1 : Fin 2) - 0 = 1 from rfl]
        abel
      · rw [hev x, show (1 : Fin 2) - 1 = 0 from rfl]
        abel
    · rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl <;>
        simp [Formula.leafSize_gate, Formula.size_gate, Fin.sum_univ_two] <;> omega
    · rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl <;>
        simp [Formula.leafSize_gate, Formula.size_gate, Fin.sum_univ_two] <;> omega
    · rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl <;>
        simp [Formula.leafSize_gate, Formula.size_gate, Fin.sum_univ_two] <;> omega
    · refine max_le (Nat.zero_le _) (Finset.sup_le fun j _ => ?_)
      fin_cases j
      · exact hMa.trans (maxAbsConst_args_le (op := .add) k)
      · exact maxAbsConst_args_le (op := .add) (1 - k)

end Formula

/-! ### Signed formula matrices -/

/-- A signed formula: a sign bit and a formula, with value `±` the value of the formula. -/
private abbrev SForm (m : ℕ) := Bool × Formula (arithSignature ℤ) m

section Signed

variable {R : Type*} [Ring R]

/-- Value of a signed formula. -/
private def sval (x : Fin m → R) (e : SForm m) : R :=
  if e.1 then -evalZ x e.2 else evalZ x e.2

/-- The constant formula `c`. -/
private def constF (c : ℤ) : Formula (arithSignature ℤ) m :=
  .gate (σ := arithSignature ℤ) (.const c) Fin.elim0

private def zeroS : SForm m := (false, constF 0)

private def oneS : SForm m := (false, constF 1)

variable {ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Total number of multiplication gates in a matrix of signed formulas. -/
private def totalMul [Fintype ι] [Fintype κ] (N : Matrix ι κ (SForm m)) : ℕ :=
  ∑ e, ∑ f, (N e f).2.cost ArithOp.mulCost

/-- Replace one entry of a matrix. -/
private def setEntry (N : Matrix ι κ (SForm m)) (e : ι) (f : κ) (y : SForm m) :
    Matrix ι κ (SForm m) :=
  Matrix.of fun e' f' => if e' = e ∧ f' = f then y else N e' f'

/-- One Higman matrix update: replace `(i₀, j₀)` with `(σ, a)`, `(i₀, ww)` with `(σ, b)`, and
`(uu, j₀)` with `(true, c)`. -/
private def higmanStep (N : Matrix ι κ (SForm m)) (i₀ uu : ι) (j₀ ww : κ) (σ : Bool)
    (a b c : Formula (arithSignature ℤ) m) : Matrix ι κ (SForm m) :=
  setEntry (setEntry (setEntry N i₀ j₀ (σ, a)) i₀ ww (σ, b)) uu j₀ (true, c)

private theorem totalMul_setEntry [Fintype ι] [Fintype κ] (N : Matrix ι κ (SForm m)) (e : ι)
    (f : κ) (y : SForm m) :
    totalMul (setEntry N e f y) + (N e f).2.cost ArithOp.mulCost =
      totalMul N + y.2.cost ArithOp.mulCost := by
  unfold totalMul
  rw [← Finset.add_sum_erase _ _ (mem_univ e), ← Finset.add_sum_erase _ _ (mem_univ e),
    show ∑ e' ∈ univ.erase e, ∑ f', (setEntry N e f y e' f').2.cost ArithOp.mulCost =
        ∑ e' ∈ univ.erase e, ∑ f', (N e' f').2.cost ArithOp.mulCost from
      sum_congr rfl fun e' he' => sum_congr rfl fun f' _ => by
        simp [setEntry, (mem_erase.mp he').1],
    ← Finset.add_sum_erase _ _ (mem_univ f), ← Finset.add_sum_erase _ _ (mem_univ f),
    show ∑ f' ∈ univ.erase f, (setEntry N e f y e f').2.cost ArithOp.mulCost =
        ∑ f' ∈ univ.erase f, (N e f').2.cost ArithOp.mulCost from
      sum_congr rfl fun f' hf' => by simp [setEntry, (mem_erase.mp hf').1]]
  simp only [setEntry, of_apply, and_self, ↓reduceIte]
  omega

/-- Spare row `u t` and spare column `w t` are an identity pair: `1` at `(u t, w t)`, `0`
elsewhere in that row and column. -/
private def Clean (N : Matrix ι κ (SForm m)) (u : τ → ι) (w : τ → κ) (U : Finset τ) : Prop :=
  ∀ t ∈ U, (∀ f, N (u t) f = if f = w t then oneS else zeroS) ∧
    (∀ e, N e (w t) = if e = u t then oneS else zeroS)

/-- Every entry has size at most `s` and constants of absolute value at most `M`. -/
private def Bounded (s M : ℕ) (N : Matrix ι κ (SForm m)) : Prop :=
  ∀ e f, (N e f).2.leafSize + (N e f).2.size ≤ s ∧ maxAbsConst (N e f).2 ≤ M

private theorem totalMul_higmanStep [Fintype ι] [Fintype κ] {N : Matrix ι κ (SForm m)}
    {u : τ → ι} {w : τ → κ} {U : Finset τ} (hC : Clean N u w U) {t : τ} (ht : t ∈ U)
    {i₀ : ι} {j₀ : κ} (hi : i₀ ≠ u t) (hj : j₀ ≠ w t)
    {σ : Bool} {F a b c : Formula (arithSignature ℤ) m} {T : ℕ}
    (hN0 : N i₀ j₀ = (σ, F)) (hT : totalMul N = T + 1)
    (hc : a.cost ArithOp.mulCost + b.cost ArithOp.mulCost + c.cost ArithOp.mulCost + 1 =
      F.cost ArithOp.mulCost) :
    totalMul (higmanStep N i₀ (u t) j₀ (w t) σ a b c) = T := by
  have e1 := totalMul_setEntry N i₀ j₀ (σ, a)
  have e2 := totalMul_setEntry (setEntry N i₀ j₀ (σ, a)) i₀ (w t) (σ, b)
  have e3 := totalMul_setEntry (setEntry (setEntry N i₀ j₀ (σ, a)) i₀ (w t) (σ, b)) (u t) j₀
    (true, c)
  unfold higmanStep
  simp only [setEntry, of_apply, (hC t ht).1 j₀, (hC t ht).2 i₀, hi, hj, hi.symm, hj.symm,
    hN0, hT, and_false, false_and, ↓reduceIte, zeroS, constF, Formula.cost_gate,
    univ_eq_empty, sum_empty, Formula.mulCost_const, add_zero] at e1 e2 e3 ⊢
  omega

private theorem clean_higmanStep {N : Matrix ι κ (SForm m)} {u : τ → ι} {w : τ → κ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    {U : Finset τ} [DecidableEq τ] (hC : Clean N u w U) {t : τ}
    {i₀ : ι} {j₀ : κ} (hpos : 1 ≤ (N i₀ j₀).2.cost ArithOp.mulCost)
    (σ : Bool) (a b c : Formula (arithSignature ℤ) m) :
    Clean (higmanStep N i₀ (u t) j₀ (w t) σ a b c) u w (U.erase t) := fun t' ht' => by
  obtain ⟨htt, ht'U⟩ := mem_erase.mp ht'
  have hui : u t' ≠ i₀ := fun h => by
    have h0 := (hC t' ht'U).1 j₀
    rw [h] at h0
    split_ifs at h0 <;> simp_all [oneS, zeroS, constF, Formula.mulCost_const]
  have hwj : w t' ≠ j₀ := fun h => by
    have h0 := (hC t' ht'U).2 i₀
    rw [h] at h0
    split_ifs at h0 <;> simp_all [zeroS, constF, Formula.mulCost_const]
  exact ⟨fun f => by simpa [higmanStep, setEntry, hu.ne htt, hui] using (hC t' ht'U).1 f,
    fun e => by simpa [higmanStep, setEntry, hw.ne htt, hwj] using (hC t' ht'U).2 e⟩

private theorem bounded_higmanStep {N : Matrix ι κ (SForm m)} {s M : ℕ}
    (hB : Bounded s M N) {i₀ uu : ι} {j₀ ww : κ}
    {σ : Bool} {F a b c : Formula (arithSignature ℤ) m} (hN0 : N i₀ j₀ = (σ, F))
    (ha : a.leafSize + a.size ≤ F.leafSize + F.size)
    (hb : b.leafSize + b.size ≤ F.leafSize + F.size)
    (hcl : c.leafSize + c.size ≤ F.leafSize + F.size)
    (hMa : maxAbsConst a ≤ maxAbsConst F) (hMb : maxAbsConst b ≤ maxAbsConst F)
    (hMc : maxAbsConst c ≤ maxAbsConst F) :
    Bounded s M (higmanStep N i₀ uu j₀ ww σ a b c) := fun e f => by
  have hBF := hN0 ▸ hB i₀ j₀
  dsimp only [higmanStep, setEntry, of_apply]
  split_ifs
  · exact ⟨hcl.trans hBF.1, hMc.trans hBF.2⟩
  · exact ⟨hb.trans hBF.1, hMb.trans hBF.2⟩
  · exact ⟨ha.trans hBF.1, hMa.trans hBF.2⟩
  · exact hB e f

/-- One elementary shear `1 + Matrix.single i j a` with `i ≠ j` is invertible. -/
private theorem isUnit_one_add_single {η : Type*} [Fintype η] [DecidableEq η] {i j : η}
    (hij : i ≠ j) (a : R) : IsUnit (1 + Matrix.single i j a) := by
  have hsq : Matrix.single i j a * Matrix.single i j a = 0 :=
    Matrix.single_mul_single_of_ne (h := hij.symm) ..
  refine ⟨⟨1 + Matrix.single i j a, 1 - Matrix.single i j a, ?_, ?_⟩, rfl⟩
  · simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsq]
    abel
  · simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsq]
    abel

private theorem single_mul_of_row_eq [Fintype ι] {X : Matrix ι κ R} {i₀ uu : ι} {ww : κ}
    (β : R) (hXrow : ∀ f, X uu f = if f = ww then 1 else 0) :
    Matrix.single i₀ uu β * X = Matrix.single i₀ ww β := by
  ext e f
  by_cases he : e = i₀
  · subst he
    rw [Matrix.single_mul_apply_same, hXrow f, Matrix.single_apply]
    by_cases hf : f = ww <;> simp [hf, Ne.symm]
  · simp [Matrix.single_mul_apply_of_ne (h := he), Ne.symm he]

private theorem mul_single_of_col_eq [Fintype κ] {X : Matrix ι κ R} {uu : ι} {j₀ ww : κ}
    (γ : R) (hXcol : ∀ e, X e ww = if e = uu then 1 else 0) :
    X * Matrix.single ww j₀ γ = Matrix.single uu j₀ γ := by
  ext e f
  by_cases hf : f = j₀
  · subst hf
    rw [Matrix.mul_single_apply_same, hXcol e, Matrix.single_apply]
    by_cases he : e = uu <;> simp [he, Ne.symm]
  · simp [Matrix.mul_single_apply_of_ne (hbj := hf), Ne.symm hf]

/-- The single Higman step: with an identity pair at `(uu, ww)` and `N i₀ j₀ = ±(a + b c)`,
the shears `1 + single i₀ uu β` and `1 + single ww j₀ γ` move `b` and `-c` into the spare
row and column and leave `±a` at `(i₀, j₀)`. -/
private theorem step_identity [Fintype ι] [Fintype κ] (x : Fin m → R) (N : Matrix ι κ (SForm m))
    {i₀ uu : ι} {j₀ ww : κ} (hi : i₀ ≠ uu) (hj : j₀ ≠ ww)
    (hrow : ∀ f, N uu f = if f = ww then oneS else zeroS)
    (hcol : ∀ e, N e ww = if e = uu then oneS else zeroS)
    (σ : Bool) (a b c : Formula (arithSignature ℤ) m)
    (hval : sval x (N i₀ j₀) = sval x (σ, a) + sval x (σ, b) * evalZ x c) :
    (1 + Matrix.single i₀ uu (sval x (σ, b))) * N.map (sval x) *
        (1 + Matrix.single ww j₀ (-evalZ x c)) =
      (higmanStep N i₀ uu j₀ ww σ a b c).map (sval x) := by
  set X := N.map (sval x) with hX
  have hXrow : ∀ f, X uu f = if f = ww then 1 else 0 := fun f => by
    rw [hX, map_apply, hrow f]
    split_ifs <;> simp [sval, oneS, zeroS, constF, evalZ]
  have hXcol : ∀ e, X e ww = if e = uu then 1 else 0 := fun e => by
    rw [hX, map_apply, hcol e]
    split_ifs <;> simp [sval, oneS, zeroS, constF, evalZ]
  have hexp : (1 + Matrix.single i₀ uu (sval x (σ, b))) * X *
      (1 + Matrix.single ww j₀ (-evalZ x c)) =
      X + Matrix.single i₀ ww (sval x (σ, b)) + Matrix.single uu j₀ (-evalZ x c) +
        Matrix.single i₀ j₀ (sval x (σ, b) * -evalZ x c) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      single_mul_of_row_eq _ hXrow, mul_single_of_col_eq _ hXcol, Matrix.single_mul_single_same]
    abel
  rw [hexp]
  ext e f
  simp only [higmanStep, Matrix.add_apply, Matrix.single_apply, map_apply, setEntry, of_apply]
  by_cases hA : e = uu ∧ f = j₀
  · obtain ⟨rfl, rfl⟩ := hA
    simp [hXrow f, hi, hj, sval]
  · by_cases hB : e = i₀ ∧ f = ww
    · obtain ⟨rfl, rfl⟩ := hB
      simp [hXcol e, hi, hj, hi.symm, hj.symm]
    · by_cases hC : e = i₀ ∧ f = j₀
      · obtain ⟨rfl, rfl⟩ := hC
        simp only [hi, hj, hi.symm, hj.symm, and_self, and_false, false_and, ↓reduceIte, add_zero]
        rw [show X e f = sval x (N e f) from rfl, hval, mul_neg, add_neg_cancel_right]
      · have h1 : ¬ (i₀ = e ∧ ww = f) := fun h => hB ⟨h.1.symm, h.2.symm⟩
        have h2 : ¬ (uu = e ∧ j₀ = f) := fun h => hA ⟨h.1.symm, h.2.symm⟩
        have h3 : ¬ (i₀ = e ∧ j₀ = f) := fun h => hC ⟨h.1.symm, h.2.symm⟩
        simp [hA, hB, hC, h1, h2, h3, hX]

end Signed

/-- The Higman induction inside a fixed matrix with spare identity pairs `(u t, w t)`,
`t ∈ U`: constructs the multiplication-free signed matrix `N'` once for all rings and points. -/
private theorem higman_aux {ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    (u : τ → ι) (w : τ → κ) (hu : Function.Injective u)
    (hw : Function.Injective w) (s M : ℕ) :
    ∀ (T : ℕ) (N : Matrix ι κ (SForm m)) (U : Finset τ), totalMul N = T → T ≤ U.card →
      Clean N u w U → Bounded s M N →
      ∃ N' : Matrix ι κ (SForm m),
        (∀ {R : Type u} [Ring R] (x : Fin m → R),
          ∃ (P : Matrix ι ι R) (Q : Matrix κ κ R),
            IsUnit P ∧ IsUnit Q ∧ P * N.map (sval x) * Q = N'.map (sval x)) ∧
        (∀ e f, (N' e f).2.cost ArithOp.mulCost = 0) ∧ Bounded s M N'
  | 0, N, _, hT, _, _, hB =>
    ⟨N, fun _ => ⟨1, 1, isUnit_one, isUnit_one, by simp⟩, fun e f =>
      Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hT e (mem_univ e)) f (mem_univ f), hB⟩
  | T + 1, N, U, hT, hcard, hC, hB => by
    classical
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show totalMul N ≠ 0 by omega)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi₀
    have hpos : 1 ≤ (N i₀ j₀).2.cost ArithOp.mulCost := Nat.pos_of_ne_zero hj₀
    obtain ⟨t, ht⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    rcases hN0 : N i₀ j₀ with ⟨σ, F⟩
    obtain ⟨a, b, c, hc, hev, ha, hb, hcl, hMa, hMb, hMc⟩ :=
      Formula.exists_eval_eq_add_mul.{u} F (by rwa [hN0] at hpos)
    have hi : i₀ ≠ u t := fun h => by
      have h0 := (hC t ht).1 j₀
      rw [← h] at h0
      split_ifs at h0 <;> simp_all [oneS, zeroS, constF, Formula.mulCost_const]
    have hj : j₀ ≠ w t := fun h => by
      have h0 := (hC t ht).2 i₀
      rw [← h] at h0
      split_ifs at h0 <;> simp_all [zeroS, constF, Formula.mulCost_const]
    obtain ⟨N', hPQ₁, hfree, hB'⟩ :=
      higman_aux u w hu hw s M T (higmanStep N i₀ (u t) j₀ (w t) σ a b c) (U.erase t)
        (totalMul_higmanStep hC ht hi hj hN0 hT hc) (by rw [card_erase_of_mem ht]; omega)
        (clean_higmanStep hu hw hC hpos σ a b c)
        (bounded_higmanStep hB hN0 ha hb hcl hMa hMb hMc)
    refine ⟨N', fun x => ?_, hfree, hB'⟩
    obtain ⟨P₁, Q₁, hP₁, hQ₁, hEq⟩ := hPQ₁ x
    have hval : sval x (N i₀ j₀) = sval x (σ, a) + sval x (σ, b) * evalZ x c := by
      rw [hN0]
      cases σ <;> simp [sval, hev x, neg_mul]
      abel
    refine ⟨P₁ * (1 + Matrix.single i₀ (u t) (sval x (σ, b))),
      (1 + Matrix.single (w t) j₀ (-evalZ x c)) * Q₁, hP₁.mul (isUnit_one_add_single hi _),
      (isUnit_one_add_single (Ne.symm hj) _).mul hQ₁, ?_⟩
    rw [show P₁ * (1 + Matrix.single i₀ (u t) (sval x (σ, b))) * N.map (sval x) *
          ((1 + Matrix.single (w t) j₀ (-evalZ x c)) * Q₁) =
        P₁ * ((1 + Matrix.single i₀ (u t) (sval x (σ, b))) * N.map (sval x) *
          (1 + Matrix.single (w t) j₀ (-evalZ x c))) * Q₁ by simp only [Matrix.mul_assoc],
      step_identity x N hi hj (hC t ht).1 (hC t ht).2 σ a b c hval, hEq]

/-! ### Initial padded signed matrix and effective Higman's trick -/

private def initSignedMatrix {r c : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) :
    Matrix (Fin (r + mulCount Φ)) (Fin (c + mulCount Φ)) (SForm m) :=
  reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (Φ.map fun F => (false, F)) (Matrix.of fun _ _ => zeroS)
      (Matrix.of fun _ _ => zeroS)
      (Matrix.of fun t t' => if t = t' then oneS else zeroS))

private theorem totalMul_initSignedMatrix {r c : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) :
    totalMul (initSignedMatrix Φ) = mulCount Φ := by
  unfold totalMul
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  refine (congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_eq_zero fun t _ => ?_)).trans
    (add_zero _)
  · rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp [initSignedMatrix, zeroS, constF, Formula.mulCost_const]
  · rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [initSignedMatrix, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, zeroS, constF, Formula.cost_gate,
      univ_eq_empty, sum_empty, Formula.mulCost_const, add_zero, sum_const_zero, zero_add]
    exact sum_eq_zero fun _ _ => by split_ifs <;> simp [oneS, constF, Formula.mulCost_const]

private theorem clean_initSignedMatrix {r c : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) :
    Clean (initSignedMatrix Φ) (Fin.natAdd r) (Fin.natAdd c) univ := fun t _ =>
  ⟨fun f => by
    obtain ⟨j | t', rfl⟩ := finSumFinEquiv.surjective f
    · simp [initSignedMatrix, finSumFinEquiv_symm_apply_natAdd,
        show Fin.castAdd (mulCount Φ) j ≠ Fin.natAdd c t from fun h => by
          have := congrArg Fin.val h; simp at this; omega]
    · simp only [initSignedMatrix, reindex_apply, submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂, of_apply,
        finSumFinEquiv_apply_right, Fin.natAdd_inj]
      by_cases h : t = t' <;> simp [h, Ne.symm],
   fun e => by
    obtain ⟨i | t', rfl⟩ := finSumFinEquiv.surjective e
    · simp [initSignedMatrix, finSumFinEquiv_symm_apply_natAdd,
        show Fin.castAdd (mulCount Φ) i ≠ Fin.natAdd r t from fun h => by
          have := congrArg Fin.val h; simp at this; omega]
    · simp [initSignedMatrix, finSumFinEquiv_symm_apply_natAdd, Fin.natAdd_inj]⟩

private theorem bounded_initSignedMatrix {r c : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) {s M : ℕ}
    (hs1 : 1 ≤ s) (hs : ∀ i j, (Φ i j).leafSize + (Φ i j).size ≤ s)
    (hM : ∀ i j, maxAbsConst (Φ i j) ≤ M) :
    Bounded s (max M 1) (initSignedMatrix Φ) := fun e f => by
  obtain ⟨i | t, rfl⟩ := finSumFinEquiv.surjective e <;>
    obtain ⟨j | t', rfl⟩ := finSumFinEquiv.surjective f <;>
    simp only [initSignedMatrix, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      map_apply, of_apply]
  · exact ⟨hs i j, (hM i j).trans (le_max_left _ _)⟩
  · simp [zeroS, constF, maxAbsConst, hs1]
  · simp [zeroS, constF, maxAbsConst, hs1]
  · split_ifs <;> simp [oneS, zeroS, constF, maxAbsConst, hs1]

private theorem map_sval_initSignedMatrix {R : Type*} [Ring R] {r c : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) (x : Fin m → R) :
    (initSignedMatrix Φ).map (sval x) = higmanPad (Φ.map (evalZ x)) (mulCount Φ) := by
  ext e f
  obtain ⟨i | t, rfl⟩ := finSumFinEquiv.surjective e <;>
    obtain ⟨j | t', rfl⟩ := finSumFinEquiv.surjective f <;>
    simp only [initSignedMatrix, higmanPad, map_apply, reindex_apply, submatrix_apply,
      Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, of_apply, Matrix.zero_apply, Matrix.one_apply]
  · rfl
  · simp [sval, zeroS, constF, evalZ]
  · simp [sval, zeroS, constF, evalZ]
  · split_ifs <;> simp [sval, oneS, zeroS, constF, evalZ]

private theorem exists_linear_sform_of_cost_eq_zero {s M : ℕ} (sf : SForm m)
    (hfree : sf.2.cost ArithOp.mulCost = 0)
    (hB : sf.2.leafSize + sf.2.size ≤ s ∧ maxAbsConst sf.2 ≤ max M 1) :
    ∃ c₀ : ℤ, ∃ v : Fin m → ℤ,
      (∀ {R : Type u} [Ring R] (x : Fin m → R),
        sval x sf = algebraMap ℤ R c₀ + ∑ i, algebraMap ℤ R (v i) * x i) ∧
      |c₀| ≤ (s * max M 1 : ℕ) ∧ ∀ i, |v i| ≤ (s * max M 1 : ℕ) := by
  obtain ⟨c₀, v, hev, hc₀, hv⟩ := Formula.exists_linear_of_cost_eq_zero.{u} sf.2 hfree
  have hbound : sf.2.size * maxAbsConst sf.2 ≤ s * max M 1 := Nat.mul_le_mul (by omega) hB.2
  have hleaf : sf.2.leafSize ≤ s * max M 1 :=
    (by omega : sf.2.leafSize ≤ s).trans (Nat.le_mul_of_pos_right s (by omega))
  rcases sf with ⟨_ | _, F⟩
  · exact ⟨c₀, v, fun x => by simpa [sval] using hev x, hc₀.trans (by exact_mod_cast hbound),
      fun i => (hv i).trans (by exact_mod_cast hleaf)⟩
  · exact ⟨-c₀, -v, fun x => by simp [sval, hev x, neg_mul, Finset.sum_neg_distrib]; abel,
      by simpa [abs_neg] using hc₀.trans (by exact_mod_cast hbound),
      fun i => by simpa [abs_neg] using (hv i).trans (by exact_mod_cast hleaf)⟩

/-- **Effective Higman's trick** ([GargGurvitsOliveiraWigderson2020], Appendix A.1, Proposition A.2
in arXiv:1511.03730v4, with the corrected coefficient bound). Let `Φ` be an `r × c` matrix of
division-free formulas over `ℤ` in `m` variables, with `k = mulCount Φ` multiplication gates in
total, entries of size `leafSize + size ≤ s`, and integer constants bounded by `M`. There exist
integer matrices `A₀`, `A_i` with entries of absolute value at most `s * max M 1` such that for
every ring `R` and point `x : Fin m → R`, there are invertible `P`, `Q` over `R` with
`P (Φ(x) ⊕ I_k) Q = A₀ + ∑ i, A_i x_i` entrywise. -/
theorem exists_higman_linearization {r c : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) {s M : ℕ}
    (hs : ∀ i j, (Φ i j).leafSize + (Φ i j).size ≤ s)
    (hM : ∀ i j, maxAbsConst (Φ i j) ≤ M) :
    ∃ (A₀ : Matrix (Fin (r + mulCount Φ)) (Fin (c + mulCount Φ)) ℤ)
      (A : Fin m → Matrix (Fin (r + mulCount Φ)) (Fin (c + mulCount Φ)) ℤ),
      (∀ e f, |A₀ e f| ≤ (s * max M 1 : ℕ)) ∧ (∀ i e f, |A i e f| ≤ (s * max M 1 : ℕ)) ∧
      ∀ {R : Type u} [Ring R] (x : Fin m → R),
        ∃ (P : Matrix (Fin (r + mulCount Φ)) (Fin (r + mulCount Φ)) R)
          (Q : Matrix (Fin (c + mulCount Φ)) (Fin (c + mulCount Φ)) R),
          IsUnit P ∧ IsUnit Q ∧
          ∀ e f, (P * higmanPad (Φ.map (evalZ x)) (mulCount Φ) * Q) e f =
            algebraMap ℤ R (A₀ e f) + ∑ i, algebraMap ℤ R (A i e f) * x i := by
  classical
  by_cases hrc : r = 0 ∨ c = 0
  · have hzero : mulCount Φ = 0 := by rcases hrc with rfl | rfl <;> simp [mulCount]
    have hcontra : Fin (r + mulCount Φ) → Fin (c + mulCount Φ) → False := fun e f => by
      rcases hrc with rfl | rfl
      · exact absurd e.isLt (by omega)
      · exact absurd f.isLt (by omega)
    exact ⟨0, 0, fun e f => (hcontra e f).elim, fun _ e f => (hcontra e f).elim,
      fun _ => ⟨1, 1, isUnit_one, isUnit_one, fun e f => (hcontra e f).elim⟩⟩
  · have hr : 0 < r := Nat.pos_of_ne_zero fun h => hrc (Or.inl h)
    have hc : 0 < c := Nat.pos_of_ne_zero fun h => hrc (Or.inr h)
    have hs1 : 1 ≤ s :=
      (show 1 ≤ (Φ ⟨0, hr⟩ ⟨0, hc⟩).leafSize + (Φ ⟨0, hr⟩ ⟨0, hc⟩).size by
        cases Φ ⟨0, hr⟩ ⟨0, hc⟩
        · simp
        · simp only [Formula.size_gate]; omega).trans (hs ⟨0, hr⟩ ⟨0, hc⟩)
    obtain ⟨N', hPQ, hfree, hB'⟩ :=
      higman_aux.{u} (Fin.natAdd r) (Fin.natAdd c)
        (fun _ _ h => (Fin.natAdd_inj r).mp h) (fun _ _ h => (Fin.natAdd_inj c).mp h)
        s (max M 1) (mulCount Φ) (initSignedMatrix Φ) univ
        (totalMul_initSignedMatrix Φ) (by simp)
        (clean_initSignedMatrix Φ) (bounded_initSignedMatrix Φ hs1 hs hM)
    choose A₀ A hA hA₀b hAb using
      fun e f => exists_linear_sform_of_cost_eq_zero.{u} (N' e f) (hfree e f) (hB' e f)
    refine ⟨Matrix.of A₀, fun i => Matrix.of fun e f => A e f i, hA₀b,
      fun i e f => hAb e f i, fun x => ?_⟩
    obtain ⟨P, Q, hP, hQ, hEq⟩ := hPQ x
    exact ⟨P, Q, hP, hQ, fun e f => by
      rw [← map_sval_initSignedMatrix Φ x, hEq, map_apply, hA e f x]
      rfl⟩

end Cslib.Circuits.Arithmetic.Noncommutative.Higman
