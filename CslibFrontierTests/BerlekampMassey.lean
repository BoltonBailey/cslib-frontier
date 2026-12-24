/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.Lean.Query.Arith.BerlekampMasseyQueries
public import CslibFrontier.Foundations.Algebra.Polynomial.BerlekampMassey
public import CslibFrontier.Foundations.FieldTheory.Finite.LinearComplexity
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the Berlekamp–Massey algorithm

Two shift-register sequences over `𝔽₂` of period `127`, with the irreducible characteristic
polynomials `X ^ 7 + X ^ 6 + 1` and `X ^ 7 + X + 1` and first terms `1, 0, 0, 0, 0, 0, 0` (the
sequences `u₁` and `u₂` of `CslibFrontierTests.LinearComplexity`, given here by the same period
words), get their linear complexities from the verified Berlekamp–Massey algorithm run by the
kernel on their first `2 * 127 = 254` terms, with no certificate: `7` for the first, with minimal
polynomial `X ^ 7 + X ^ 6 + 1`, and `14` for their sum. These are the values that the Hankel
certificates of `CslibFrontierTests.LinearComplexity` give. The full linear-complexity profile of
the first `28` terms of the sum comes from the algorithm too; it contains the values `10` at `20`
and `14` at `28` that the prefix certificates there give. Over `ZMod 5`, the algorithm finds the
recurrence of the Fibonacci numbers.

The words are restated here rather than imported because the kernel cannot unfold definitions
of another test module that are not exposed.

Kernel times (`decide +kernel`, one thread, each declaration checked on its own): 1.2 s for the run
on the `254` terms of the first sequence and 3.4 s for the sum, against 77 ms and 198 ms for the
Hankel certificate checks of the same sequences; 61 ms for the profile of `28` terms, 48 ms for
the algorithm on the first `28` terms of the sum (the prefix certificate check takes 109 ms), and
6 ms for the Fibonacci example.
-/

public section

namespace CslibFrontierTests.BerlekampMassey

open Cslib Cslib.LinearRecurringSeq Polynomial

/-- One period of the sequence with characteristic polynomial `X ^ 7 + X ^ 6 + 1` and first terms
`1, 0, 0, 0, 0, 0, 0`. -/
def w₁ : ℕ := 4040834931373573182622934195791118209

/-- One period of the sequence with characteristic polynomial `X ^ 7 + X + 1` and first terms
`1, 0, 0, 0, 0, 0, 0`. -/
def w₂ : ℕ := 168363426675789975674233829124643250305

/-- The first sequence. -/
abbrev u₁ : ℕ → ZMod 2 := periodicSeq 127 w₁

/-- The second sequence. -/
abbrev u₂ : ℕ → ZMod 2 := periodicSeq 127 w₂

/-! ### Periodic binary sequences, without certificates -/

/-- The algorithm on the first `254` terms of `u₁`. -/
theorem berlekampMassey_u₁ :
    berlekampMassey ((List.range (2 * 127)).map u₁) = ([1, 0, 0, 0, 0, 0, 1, 1], 7) := by
  decide +kernel

/-- **The linear complexity of `u₁` is `7`**, by the algorithm on its first `254` terms. -/
theorem linearComplexity_u₁ : linearComplexity u₁ = 7 := by
  rw [← (berlekampMassey_eq_minpoly_of_periodic (N := 127) (by decide)
    (periodicSeq_periodic 127 w₁)).2, berlekampMassey_u₁]

/-- **The minimal polynomial of `u₁` is `X ^ 7 + X ^ 6 + 1`** (code `0b11000001`), by the
algorithm. -/
theorem minpoly_u₁ : minpoly u₁ = polyOfCode 0b11000001 := by
  rw [← (berlekampMassey_eq_minpoly_of_periodic (N := 127) (by decide)
    (periodicSeq_periodic 127 w₁)).1, berlekampMassey_u₁]
  ext i
  rw [coeff_ofCoeffList, coeff_polyOfCode]
  rcases Nat.lt_or_ge i 8 with hi | hi
  · interval_cases i <;> rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos hi))]
    rfl

/-- **The linear complexity of `u₁ + u₂` is `14`**, by the algorithm on the first `254` terms of
the sum, whose period word is `w₁ ^^^ w₂`. -/
theorem linearComplexity_u₁_add_u₂ : linearComplexity (u₁ + u₂) = 14 := by
  rw [periodicSeq_add, ← (berlekampMassey_eq_minpoly_of_periodic (N := 127) (by decide)
    (periodicSeq_periodic 127 (w₁ ^^^ w₂))).2]
  decide +kernel

/-! ### A linear-complexity profile -/

/-- **The linear-complexity profile of the first `28` terms of `u₁ + u₂`**, by the algorithm. The
first nonzero term is at index `8`, where the linear complexity jumps from `0` to `9`; the jump
from `11` to `13` at length `24` is another case of the length-change rule. -/
theorem profile_u₁_add_u₂ :
    (List.range 29).map (fun n => prefixLinearComplexity n (u₁ + u₂)) =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 13, 13,
        13, 14, 14] := by
  rw [linearComplexityProfile_map_range, periodicSeq_add]
  decide +kernel

/-- Entry `n` of the profile is the linear complexity of the first `n` terms. -/
theorem prefixLinearComplexity_of_profile {n : ℕ} (hn : n < 29) {L : ℕ}
    (h : [0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 13, 13,
        13, 14, 14][n]? = some L) : prefixLinearComplexity n (u₁ + u₂) = L := by
  have e := congrArg (·[n]?) profile_u₁_add_u₂
  simp only [List.getElem?_map, List.getElem?_range hn, Option.map_some, h] at e
  exact Option.some_injective _ e

/-- The profile gives the linear complexities `10` and `14` of the prefixes of lengths `20` and
`28`, which the prefix certificates of `CslibFrontierTests.LinearComplexity` also give. -/
example : prefixLinearComplexity 20 (u₁ + u₂) = 10 ∧ prefixLinearComplexity 28 (u₁ + u₂) = 14 :=
  ⟨prefixLinearComplexity_of_profile (by decide) rfl,
    prefixLinearComplexity_of_profile (by decide) rfl⟩

/-! ### A sequence over `ZMod 5` -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The Fibonacci numbers modulo `5`. -/
abbrev fib : ℕ → ZMod 5 := fun n => (Nat.fib n : ZMod 5)

/-- The Fibonacci numbers modulo `5` satisfy the recurrence of `X ^ 2 - X - 1`. -/
theorem aeval_fib : aeval shift (X ^ 2 - X - 1 : (ZMod 5)[X]) fib = 0 := by
  funext n
  have h2 := shift_pow_apply (K := ZMod 5) 2 fib n
  have h1 := shift_pow_apply (K := ZMod 5) 1 fib n
  rw [pow_one] at h1
  simp only [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, Pi.sub_apply, h2, h1,
    one_apply_eq_self, Pi.zero_apply]
  change (Nat.fib (n + 2) : ZMod 5) - Nat.fib (n + 1) - Nat.fib n = 0
  rw [Nat.fib_add_two, Nat.cast_add]
  ring

/-- **The minimal polynomial of the Fibonacci numbers modulo `5` is `X ^ 2 - X - 1`**: the
recurrence bounds the linear complexity by `2`, so the algorithm run by the kernel on the first
`4` terms returns the minimal polynomial. -/
theorem minpoly_fib : minpoly fib = X ^ 2 - X - 1 ∧ linearComplexity fib = 2 := by
  have hm : (X ^ 2 - X - 1 : (ZMod 5)[X]).Monic := by monicity!
  have hdeg : (X ^ 2 - X - 1 : (ZMod 5)[X]).natDegree = 2 := by compute_degree!
  have h0 := minpoly_ne_zero hm.ne_zero aeval_fib
  have hle : linearComplexity fib ≤ 2 :=
    hdeg ▸ natDegree_le_of_dvd (minpoly_dvd_iff.2 aeval_fib) hm.ne_zero
  obtain ⟨h1, h2⟩ := berlekampMassey_eq_minpoly h0 (n := 4) (by omega)
  have hbm : berlekampMassey ((List.range 4).map fib) = ([-1, -1, 1], 2) := by decide +kernel
  rw [hbm] at h1 h2
  refine ⟨h1.symm.trans ?_, h2.symm⟩
  simp only [ofCoeffList_cons, ofCoeffList_nil, map_neg, map_one]
  ring

/-! ### Parametric `FieldQuery` Berlekamp–Massey synthesis (`BerlekampMasseyQueries`) -/

section FieldQueryParametricity

open Cslib.Code.BerlekampMasseyBCHForney Cslib.Query

/-- Type-level parametricity check: `synthesizeQuery` elaborates with only
`[Zero F] [One F] [DecidableEq F]` (no `[Field F]`). -/
example {F : Type} [Zero F] [One F] [DecidableEq F] (b : ℕ → F) (n : ℕ) :
    Cslib.FreeM (FieldQuery F) (RecurrencePair.CoeffPair F) :=
  RecurrencePair.synthesizeQuery b n

/-- Involution on `ZMod 5` (`= Fin 5`) swapping `3` and `4` while fixing `0`, `1`, and `2`. -/
private def swap34Equiv : ZMod 5 ≃ ZMod 5 where
  toFun
    | ⟨3, _⟩ => ⟨4, by decide⟩
    | ⟨4, _⟩ => ⟨3, by decide⟩
    | x => x
  invFun
    | ⟨3, _⟩ => ⟨4, by decide⟩
    | ⟨4, _⟩ => ⟨3, by decide⟩
    | x => x
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Relabeled `Field` structure on `ZMod 5` (`= Fin 5`) sharing the exact same `0` and `1`
elements, obtained by transporting `ZMod 5` along `swap34Equiv`. -/
@[instance_reducible]
private def relabeledFieldFin5 : Field (ZMod 5) :=
  swap34Equiv.field

private theorem run_two_linear {F : Type} [Field F] [DecidableEq F] (c : F) :
    (RecurrencePair.run (1 + C c * X) 2).current = ⟨1 - C c * X, 1⟩ := by
  simp [RecurrencePair.run, RecurrencePair.update, RecurrencePair.shift, RecurrencePair.order,
    coeff_one]

/-- Nonzero prefix `b(X) = 1 + 2 X` over `Fin 5`: `synthesizeQuery` agrees with `RecurrencePair.run`
under the honest oracle, obeys the `17 * n * order` query bound, yields distinct outputs under
the standard vs relabeled `Field` oracles on `Fin 5`, and therefore issues strictly positive
field queries. -/
example :
    let two : ZMod 5 := ⟨2, by decide⟩
    let b : ℕ → ZMod 5 := fun j => match j with | 0 => 1 | 1 => two | _ => 0
    let bPoly : (ZMod 5)[X] := 1 + C two * X
    let prog := RecurrencePair.synthesizeQuery b 2
    let honestStd : {ι : Type} → FieldQuery (ZMod 5) ι → ι := FieldQuery.honest
    let honestRelab : {ι : Type} → FieldQuery (ZMod 5) ι → ι :=
      @FieldQuery.honest (ZMod 5) relabeledFieldFin5.toAdd relabeledFieldFin5.toSub
        relabeledFieldFin5.toMul relabeledFieldFin5.toInv
    (prog.eval honestStd).σ 1 = (⟨3, by decide⟩ : ZMod 5) ∧
    (prog.eval honestRelab).σ 1 = (⟨4, by decide⟩ : ZMod 5) ∧
    prog.eval honestStd ≠ prog.eval honestRelab ∧
    0 < prog.countQueries honestStd ∧
    prog.countQueries honestStd ≤ 17 * 2 * (RecurrencePair.run bPoly 2).current.order := by
  intro two b bPoly prog honestStd honestRelab
  have hb_std : b = bPoly.coeff := by
    funext j
    rcases j with _ | _ | j <;> simp [b, bPoly, coeff_one, coeff_X]
  have hstd : (prog.eval honestStd).σ 1 = (⟨3, by decide⟩ : ZMod 5) := by
    have he := RecurrencePair.eval_synthesizeQuery bPoly 2
    rw [← hb_std, run_two_linear] at he
    have h1 := congrArg (fun p => p.σ 1) he
    simp only [coeff_sub, coeff_one, coeff_C_mul, coeff_X, one_ne_zero, ↓reduceIte,
      mul_one, zero_sub] at h1
    exact h1.trans rfl
  have hrel : (prog.eval honestRelab).σ 1 = (⟨4, by decide⟩ : ZMod 5) := by
    let _ : Field (ZMod 5) := relabeledFieldFin5
    let pRel : (ZMod 5)[X] := 1 + C two * X
    have hb_rel : b = pRel.coeff := by
      funext j
      rcases j with _ | _ | j
      · simp only [b, pRel, coeff_add, coeff_one, coeff_C_mul, coeff_X, ↓reduceIte]
        rfl
      · simp only [b, pRel, coeff_add, coeff_one, coeff_C_mul, coeff_X, one_ne_zero, ↓reduceIte,
          mul_one, zero_add]
      · simp only [b, pRel, coeff_add, coeff_one, coeff_C_mul, coeff_X,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show j + 1 + 1 ≠ 1 by omega, mul_zero, add_zero]
        rfl
    have he := RecurrencePair.eval_synthesizeQuery pRel 2
    rw [← hb_rel, run_two_linear] at he
    have h1 := congrArg (fun p => p.σ 1) he
    simp only [coeff_sub, coeff_one, coeff_C_mul, coeff_X, one_ne_zero, ↓reduceIte,
      mul_one, zero_sub] at h1
    exact h1.trans rfl
  have hne : prog.eval honestStd ≠ prog.eval honestRelab := by
    intro h
    have h1 := congrArg (fun p => p.σ 1) h
    rw [hstd, hrel] at h1
    exact absurd h1 (by change (⟨3, by decide⟩ : ZMod 5) ≠ ⟨4, by decide⟩; decide)
  have hpos : 0 < prog.countQueries honestStd := by
    by_contra h0
    have h0' := Nat.eq_zero_of_not_pos h0
    cases hprog : prog with
    | pure x => exact hne (by simp [hprog])
    | liftBind q k => simp [hprog, Cslib.FreeM.countQueries, Cslib.FreeM.cost] at h0'
  have hle := RecurrencePair.count_synthesizeQuery_le bPoly 2
  rw [← hb_std] at hle
  exact ⟨hstd, hrel, hne, hpos, hle⟩

/-- Boundary witness: on the all-zero prefix of length `4`, `synthesizeQuery` issues `0` field
queries and returns the initial pair `(1, 0)`. -/
theorem synthesizeQuery_zero_prefix :
    let prog := RecurrencePair.synthesizeQuery (fun _ => (0 : ZMod 5)) 4
    prog.countQueries FieldQuery.honest = 0 ∧
    (prog.eval FieldQuery.honest).σ 0 = 1 ∧
    (prog.eval FieldQuery.honest).σ 1 = 0 ∧
    (prog.eval FieldQuery.honest).ω 0 = 0 := by
  intro prog
  have hzero : (fun _ => (0 : ZMod 5)) = (0 : (ZMod 5)[X]).coeff := by
    funext j
    simp
  have hrun0 : (RecurrencePair.run (0 : (ZMod 5)[X]) 4).current = ⟨1, 0⟩ := by
    simp [RecurrencePair.run, RecurrencePair.update]
  have hcnt := RecurrencePair.count_synthesizeQuery_le (0 : (ZMod 5)[X]) 4
  have heval := RecurrencePair.eval_synthesizeQuery (0 : (ZMod 5)[X]) 4
  rw [← hzero] at hcnt heval
  rw [hrun0] at hcnt heval
  have hord : (⟨1, 0⟩ : RecurrencePair (ZMod 5)).order = 0 := by
    simp [RecurrencePair.order]
  rw [hord] at hcnt
  refine ⟨Nat.eq_zero_of_le_zero hcnt, ?_, ?_, ?_⟩
  · simp [prog, heval]
  · simp [prog, heval, coeff_one]
  · simp [prog, heval]

end FieldQueryParametricity

end CslibFrontierTests.BerlekampMassey
