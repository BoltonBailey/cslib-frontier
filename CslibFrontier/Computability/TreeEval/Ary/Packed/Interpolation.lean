/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Reader.Arith
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Foundations.Logic.Function.Iterate

/-!
# Modular Lagrange basis evaluation

A Lagrange basis weight for the alphabet `0, …, s-1` is evaluated by a counter and a single
modular accumulator. Inverses use the existing Fermat power routine. This executable procedure
does not materialize a list of alphabet symbols or polynomial coefficients.

## Main definitions

* `Cslib.TreeEval.Ary.Packed.BasisState`: counter-loop state for modular Lagrange basis evaluation.
* `Cslib.TreeEval.Ary.Packed.basisFactor`: one factor, omitting the diagonal symbol.
* `Cslib.TreeEval.Ary.Packed.basisStep`: one counter step.
* `Cslib.TreeEval.Ary.Packed.basisWeight`: the complete basis weight.

## Main results

* `Cslib.TreeEval.Ary.Packed.cast_basisWeight`: correctness over a prime field.
* `Cslib.TreeEval.Ary.Packed.basisWeight_lt`: the result remains a reduced residue.

## References

* [R. Williams, *Simulating Time With Square-Root Space*][Williams2025], Appendix A,
  equation (6). The executable prime-field realization is an original implementation of the
  finite-grid Lagrange factors used by that extension.
-/

@[expose] public section

namespace Cslib.TreeEval.Ary.Packed

open Reader

/-- One factor of a Lagrange basis weight, with the diagonal factor replaced by one.
`unitInv p (v-1)` inverts the nonzero residue `v` when `p` is prime. -/
def basisFactor (p a j x : ℕ) : ℕ :=
  if j = a then 1 % p else
    mulMod p (addMod p x (negMod p j))
      (unitInv p (addMod p a (negMod p j) - 1))

/-- State of the counter loop evaluating a modular Lagrange basis weight. -/
@[ext]
structure BasisState where
  /-- Field modulus `p`. -/
  modulus : ℕ
  /-- Target alphabet symbol `a`. -/
  symbol : ℕ
  /-- Evaluation point `x`. -/
  point : ℕ
  /-- Current alphabet symbol index `j`. -/
  counter : ℕ
  /-- Running modular product accumulator. -/
  acc : ℕ
  deriving Inhabited

/-- One counter step of Lagrange basis evaluation. The zero-modulus branch makes every
noninitial accumulator bounded even on malformed parameters. -/
def basisStep (s : BasisState) : BasisState :=
  { s with
    counter := s.counter + 1
    acc := if s.modulus = 0 then 0 else
      mulMod s.modulus s.acc (basisFactor s.modulus s.symbol s.counter s.point) }

/-- Evaluate the basis weight by exactly `s` counter steps. -/
def basisWeight (p s a x : ℕ) : ℕ :=
  (basisStep^[s] ⟨p, a, x, 0, 1 % p⟩).acc

/-- The counter enumerates the alphabet without storing its elements, while preserving the fixed
basis parameters. -/
theorem iterate_basisStep_counter (p a x : ℕ) (n : ℕ) :
    (basisStep^[n] ⟨p, a, x, 0, 1 % p⟩).modulus = p ∧
      (basisStep^[n] ⟨p, a, x, 0, 1 % p⟩).symbol = a ∧
      (basisStep^[n] ⟨p, a, x, 0, 1 % p⟩).point = x ∧
      (basisStep^[n] ⟨p, a, x, 0, 1 % p⟩).counter = n := by
  let init : BasisState := ⟨p, a, x, 0, 1 % p⟩
  have hcounter : Function.Semiconj BasisState.counter basisStep (· + 1) := fun _ => rfl
  refine ⟨congrFun (Function.iterate_invariant (f := basisStep) (g := BasisState.modulus) rfl n)
      init,
    congrFun (Function.iterate_invariant (f := basisStep) (g := BasisState.symbol) rfl n) init,
    congrFun (Function.iterate_invariant (f := basisStep) (g := BasisState.point) rfl n) init, ?_⟩
  simpa only [Nat.zero_add, init] using hcounter.iterate_right_add_one n init

/-- Every intermediate accumulator fits within the modulus plus one, including malformed
zero-modulus inputs and the initial accumulator. -/
theorem basisWeight_le (p n a x : ℕ) : basisWeight p n a x ≤ p + 1 := by
  cases n with
  | zero => exact (Nat.mod_le _ _).trans (by omega)
  | succ n =>
    rw [basisWeight, Function.iterate_succ_apply']
    have hp := (iterate_basisStep_counter p a x n).1
    simp only [basisStep, hp]
    split_ifs with hz
    · omega
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)).le.trans (by omega)

/-- A positive modulus keeps the initial and every subsequent accumulator reduced. -/
theorem basisWeight_lt {p : ℕ} (hp : 0 < p) (n a x : ℕ) : basisWeight p n a x < p := by
  cases n with
  | zero => exact Nat.mod_lt _ hp
  | succ n =>
    rw [basisWeight, Function.iterate_succ_apply']
    simp only [basisStep, (iterate_basisStep_counter p a x n).1, hp.ne', ↓reduceIte]
    exact Nat.mod_lt _ hp

variable {p : ℕ} [Fact p.Prime]

private theorem cast_unitInv_residue {v : ℕ} (hv : 0 < v) (hvp : v < p) :
    ((unitInv p (v - 1) : ℕ) : ZMod p) = (v : ZMod p)⁻¹ := by
  rw [unitInv, cast_powMod, Nat.sub_add_cancel hv]
  refine Cslib.ForMathlib.ZMod.pow_card_sub_two_eq_inv fun h => ?_
  have := congrArg ZMod.val h
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hvp, ZMod.val_zero] at this
  omega

/-- A scalar factor agrees with the corresponding field quotient, unless `j` is another symbol
with the residue of `a`. -/
theorem cast_basisFactor {a j : ℕ} (h : j ≠ a → (a : ZMod p) ≠ (j : ZMod p)) (x : ℕ) :
    ((basisFactor p a j x : ℕ) : ZMod p) =
      if j = a then 1 else ((x : ZMod p) - j) * ((a : ZMod p) - j)⁻¹ := by
  by_cases hja : j = a
  · simp [basisFactor, hja]
  · have hdlt : addMod p a (negMod p j) < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
    have hdpos : 0 < addMod p a (negMod p j) := Nat.pos_of_ne_zero fun hz => h hja <|
      eq_of_sub_eq_zero <| by
        simpa only [sub_eq_add_neg, cast_addMod, cast_negMod, Nat.cast_zero] using
          congrArg (fun n : ℕ => (n : ZMod p)) hz
    rw [basisFactor, ite_eq_right hja, cast_mulMod, cast_addMod, cast_negMod,
      cast_unitInv_residue hdpos hdlt, cast_addMod, cast_negMod, ite_eq_right hja]
    simp only [sub_eq_add_neg]

private theorem cast_basisFactor_eq_zero {a j x : ℕ} (hja : j ≠ a)
    (hxj : (x : ZMod p) = (j : ZMod p)) :
    ((basisFactor p a j x : ℕ) : ZMod p) = 0 := by
  rw [basisFactor, ite_eq_right hja, cast_mulMod, cast_addMod, cast_negMod, hxj, add_neg_cancel,
    zero_mul]

private theorem cast_basisWeight_eq_prod (s a x : ℕ) :
    ((basisWeight p s a x : ℕ) : ZMod p) =
      ∏ j ∈ Finset.range s, ((basisFactor p a j x : ℕ) : ZMod p) := by
  induction s with
  | zero => simp [basisWeight]
  | succ s ih =>
    rw [basisWeight, Function.iterate_succ_apply']
    have hc := iterate_basisStep_counter p a x s
    simp only [basisStep, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, (Fact.out : p.Prime).ne_zero,
      ↓reduceIte, cast_mulMod, Finset.prod_range_succ, ← ih]
    rfl

private theorem cast_basisWeight_prod {s a : ℕ} (ha : a < s) (x : ℕ) :
    ((basisWeight p s a x : ℕ) : ZMod p) =
      ∏ j ∈ Finset.range s,
        if j = a then 1 else ((x : ZMod p) - j) * ((a : ZMod p) - j)⁻¹ := by
  rw [cast_basisWeight_eq_prod]
  by_cases h : ∃ j ∈ Finset.range s, j ≠ a ∧ (a : ZMod p) = (j : ZMod p)
  · obtain ⟨j₁, hj₁, hja₁, heq₁⟩ := h
    have hps : p < s := by
      by_contra! hle
      exact hja₁ (Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff a j₁ p).mp heq₁)
        (ha.trans_le hle) ((Finset.mem_range.mp hj₁).trans_le hle)).symm
    obtain ⟨j₂, hj₂, hja₂, hxj₂⟩ :
        ∃ j₂ ∈ Finset.range s, j₂ ≠ a ∧ (x : ZMod p) = (j₂ : ZMod p) := by
      by_cases hxa : x % p = a
      · exact ⟨j₁, hj₁, hja₁, by rw [← heq₁, ← hxa, ZMod.natCast_mod]⟩
      · exact ⟨x % p, Finset.mem_range.mpr ((Nat.mod_lt x (Fact.out : p.Prime).pos).trans hps),
          hxa, (ZMod.natCast_mod x p).symm⟩
    exact (Finset.prod_eq_zero hj₂ (cast_basisFactor_eq_zero hja₂ hxj₂)).trans
      (Finset.prod_eq_zero hj₁ (by simp [hja₁, heq₁])).symm
  · exact Finset.prod_congr rfl fun j hj =>
      cast_basisFactor (fun hja heq => h ⟨j, hj, hja, heq⟩) x

/-- The counter procedure evaluates the finite-grid Lagrange basis polynomial for any alphabet size
`s`: when another symbol in `0, …, s - 1` collides with `a` modulo `p`, both the basis polynomial
and the product of modular factors vanish. -/
theorem cast_basisWeight {s : ℕ} (a : Fin s) (x : ℕ) :
    ((basisWeight p s a x : ℕ) : ZMod p) =
      (Lagrange.basis Finset.univ (fun j : Fin s => (j.val : ZMod p)) a).eval (x : ZMod p) := by
  rw [cast_basisWeight_prod a.isLt, Lagrange.eval_basis, Finset.prod_range,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  simp only [↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : (j : ℕ) ≠ a.val := fun heq => (Finset.mem_erase.mp hj).1 (Fin.ext heq)
  simp [hne, div_eq_mul_inv]

end Cslib.TreeEval.Ary.Packed
