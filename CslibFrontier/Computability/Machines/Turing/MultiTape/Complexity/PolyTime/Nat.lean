/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Pairing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Polynomial-time arithmetic on unary counters

Arithmetic on `encUnary`, built from Christian Reitwiessner's encodings and machine calculus.
Addition concatenates the unary words; multiplication folds addition while keeping a quadratic
bound on the accumulator. Fixed powers and fixed polynomials follow by composition. These
operations support polynomially bounded counters and list enumeration in reductions.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.indexed_polynomial_bound`: a uniform polynomial
  bound over a polynomially bounded range of indices, without computing the selected index.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_add`, `.unary_sub`, `.unary_mul`:
  arithmetic on unary naturals.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_min`, `.unary_max`:
  the smaller and larger of two unary naturals.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_le`, `.unary_lt`, `.unary_pair`:
  comparisons and the natural-number pairing function.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_le'`, `.unary_lt'`: comparisons of computed
  operands with the intermediate unary encodings fixed for automation.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_pow`, `.unary_eval`:
  evaluation of a fixed power or polynomial, with input and output in unary.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary`:
  conversion from unary to the binary encoding `encNat`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]

The indexed bound is adapted from Cslib/Computability/Probabilistic/Encoding.lean on the cslib
`crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Interpret one Boolean as a unary zero or one. -/
@[fun_prop]
theorem bool_toUnary : ComputableInPolyTime Bool.toNat encBool encUnary := of_finite _

/-- Efficient unary values share a polynomial bound over a polynomially bounded range of
indices. Selecting an index does not require a computable choice. -/
theorem indexed_polynomial_bound {f : ℕ → ℕ → ℕ} {count : ℕ → ℕ}
    (hf : ComputableInPolyTime (fun input => f input.1 input.2)
      (encProd encUnary encUnary) encUnary)
    (hcount : Cslib.PolynomiallyBounded count) :
    ∃ c d : ℕ, ∀ n i, i < count n → f n i ≤ c * (n + 1) ^ d := by
  obtain ⟨c, d, hf⟩ := hf.polyBounded_length.exists_le
  obtain ⟨c₀, d₀, hcount⟩ := Cslib.polynomiallyBounded_iff_le.mp hcount
  refine ⟨c * (c₀ + 2) ^ d, (d₀ + 1) * d, fun n i hi => ?_⟩
  have h := hf (n, i)
  simp only [length_encProd, encUnary_apply, List.length_replicate] at h
  have hbase : 2 * n + 1 + i + 1 ≤ (c₀ + 2) * (n + 1) ^ (d₀ + 1) := by
    have hc := hcount n
    have hpow : n + 1 ≤ (n + 1) ^ (d₀ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    have hpow' : (n + 1) ^ d₀ ≤ (n + 1) ^ (d₀ + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ d₀)
    have h1 : count n ≤ c₀ * (n + 1) ^ (d₀ + 1) := hc.trans (Nat.mul_le_mul_left c₀ hpow')
    have h2 : 2 * (n + 1) ≤ 2 * (n + 1) ^ (d₀ + 1) := Nat.mul_le_mul_left 2 hpow
    calc 2 * n + 1 + i + 1 ≤ 2 * (n + 1) + count n := by omega
      _ ≤ 2 * (n + 1) ^ (d₀ + 1) + c₀ * (n + 1) ^ (d₀ + 1) := Nat.add_le_add h2 h1
      _ = (c₀ + 2) * (n + 1) ^ (d₀ + 1) := by rw [Nat.add_comm, ← Nat.add_mul]
  calc f n i ≤ c * (2 * n + 1 + i + 1) ^ d := h
    _ ≤ c * ((c₀ + 2) * (n + 1) ^ (d₀ + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase d)
    _ = c * (c₀ + 2) ^ d * (n + 1) ^ ((d₀ + 1) * d) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

/-- Addition of unary naturals, by concatenating their encodings. -/
@[fun_prop]
theorem unary_add : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
    (encProd encUnary encUnary) encUnary :=
  ((ComputableInDegree.fst encUnary encUnary).append
    (ComputableInDegree.snd encUnary encUnary)
    (fun _ => by simp only [encUnary_apply, List.replicate_add])).computableInPolyTime

/-- Multiplication of unary naturals, by repeated addition. -/
@[fun_prop]
theorem unary_mul : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
    (encProd encUnary encUnary) encUnary := by
  have hq := fst (encProd encUnary encUnary) encBool
  have h := foldlWith_of_bounded_growth (encA := encBool) (encL := encBits) (encB := encUnary)
    (par := fun p : ℕ × ℕ => p.1) (list := fun p => List.replicate p.2 true)
    (step := fun a n _ => n + a) (fst encUnary encUnary)
    ((of_eq (encIn := encUnary) (encOut := encBits) fun _ => rfl).comp (snd encUnary encUnary))
    (const 0) (unary_add.comp (hq.snd'.prod hq.fst'))
    (growth := Prod.fst) (fst encUnary encUnary).polyBounded
    (by intros; simp)
  simpa [List.foldl_const, Nat.mul_comm] using h

/-- Take the smaller of two unary naturals. -/
@[fun_prop]
theorem unary_min : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
    (encProd encUnary encUnary) encUnary :=
  (unary_le.ite (fst encUnary encUnary) (snd encUnary encUnary)).of_enc_eq fun p => by
    simp only [decide_eq_true_eq, Nat.min_def]

/-- Take the larger of two unary naturals. -/
@[fun_prop]
theorem unary_max : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
    (encProd encUnary encUnary) encUnary :=
  (unary_le.ite (snd encUnary encUnary) (fst encUnary encUnary)).of_enc_eq fun p => by
    simp only [decide_eq_true_eq, Nat.max_def]

/-- Equality of computed unary counters, fixing the intermediate encoding for proof search. -/
@[fun_prop]
theorem unary_beq {α : Type*} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encUnary)
    (hright : ComputableInPolyTime right input encUnary) :
    ComputableInPolyTime (fun a => left a == right a) input encBool :=
  ComputableInPolyTime.beq hleft hright

/-- The natural-number pairing function, with both arguments and the result in unary. -/
@[fun_prop]
theorem unary_pair : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.pair p.1 p.2)
    (encProd encUnary encUnary) encUnary := by
  have hfst := fst encUnary encUnary
  have hsnd := snd encUnary encUnary
  have hleft := unary_add.comp ((unary_mul.comp (hsnd.prod hsnd)).prod hfst)
  have hright :=
    unary_add.comp ((unary_add.comp ((unary_mul.comp (hfst.prod hfst)).prod hfst)).prod hsnd)
  exact (unary_lt.ite hleft hright).of_enc_eq fun p => by
    simp only [Nat.pair, decide_eq_true_eq, Function.comp_apply]

/-- A fixed power of a unary natural. -/
@[fun_prop]
theorem unary_pow (d : ℕ) : ComputableInPolyTime (fun n : ℕ => n ^ d)
    encUnary encUnary := by
  induction d with
  | zero => simpa using (const (encIn := encUnary) (encOut := encUnary) 1)
  | succ d ih => simpa only [pow_succ, Function.comp_def] using unary_mul.comp (ih.prod id')

/-- Evaluate a fixed polynomial on unary naturals, with its result also in unary. -/
@[fun_prop]
theorem unary_eval (p : Polynomial ℕ) : ComputableInPolyTime p.eval encUnary encUnary := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, Function.comp_def] using unary_add.comp (hp.prod hq)
  | monomial d c =>
    simpa only [Polynomial.eval_monomial, Function.comp_def] using
      unary_mul.comp ((const c).prod (unary_pow d))

end Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Plain polynomial-time automation -/

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Add two computed unary naturals with the same full input context. -/
@[fun_prop]
theorem unary_add' {α : Type*} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encUnary)
    (hright : ComputableInPolyTime right input encUnary) :
    ComputableInPolyTime (fun a => left a + right a) input encUnary :=
  unary_add.comp (hleft.prod hright)

/-- Subtract two computed unary naturals with the same full input context. -/
@[fun_prop]
theorem unary_sub' {α : Type*} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encUnary)
    (hright : ComputableInPolyTime right input encUnary) :
    ComputableInPolyTime (fun a => left a - right a) input encUnary :=
  unary_sub.comp (hleft.prod hright)

/-- Multiply two computed unary naturals with the same full input context. -/
@[fun_prop]
theorem unary_mul' {α : Type*} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encUnary)
    (hright : ComputableInPolyTime right input encUnary) :
    ComputableInPolyTime (fun a => left a * right a) input encUnary :=
  unary_mul.comp (hleft.prod hright)

end Turing.MultiTapeTM.ComputableInPolyTime
