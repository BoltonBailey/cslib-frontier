/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorClaims
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedGlobalMonomial
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Grouping prepared contractions by exponent claims

A hidden choice contributes only if the old factors and every selected map accept it.
`claimTest_eq_some_iff` characterizes the resulting fixed-width exponent vector.
`tensor_eq_claim_fibers` groups the tensor sum by that vector, retaining the number of
successful choices as the coefficient of its monomial.

This is the local contraction identity for accepted typed histories. The counting argument
in Section 14.3 counts accepting private paths. Identifying their number with the cardinality
of each history fiber is a separate step.

## References

* [OpenAI, Section 14.3][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims

/-- Summing a weight over successful local assignments can be done by publicly claiming
the label and independently counting the private witnesses that verify it. -/
private theorem sum_by_claim {G A R : Type*} [Fintype G] [Fintype A] [Semiring R]
    (test : A → Option G) (weight : G → R) :
    ∑ x, (test x).elim 0 weight =
      ∑ g, (Nat.card {x : A // test x = some g} : R) * weight g := by
  classical
  rw [← Fintype.sum_fiberwise' test (fun g => g.elim 0 weight), Fintype.sum_option]
  simp [Nat.card_eq_fintype_card, nsmul_eq_mul]

end Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open Cslib.Circuits.Arithmetic.ParseTable CompressorClaims

variable {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    {place : V → W} {Address : W → Type}
    (eval : PreparedContraction N M place Address) (v : W)
    {k digits : ℕ} {scalar : Fin k → K} (bank : eval.ScalarBank v scalar)
    (bits : (e : F) → BitString (M.width e))

open Classical in
/-- The selected history has one claim precisely when its old factors and local maps accept.
A claim has one fixed-width word per scalar in their original physical order. -/
noncomputable def claimTest (oldFactorsAccept : eval.Hidden v → Prop)
    (width : ∀ z j, eval.claim v bank z bits j < 2 ^ digits)
    (z : eval.Hidden v) : Option (Claim k digits) :=
  if oldFactorsAccept z ∧ ∀ m, (eval.selectParameters v z bits m).isSome then
    some (fun j => ⟨eval.claim v bank z bits j, width z j⟩) else none

/-- The semantic claim read by a successful test is exactly the declared dense count. -/
theorem claimTest_eq_some_iff (oldFactorsAccept : eval.Hidden v → Prop)
    (width : ∀ z j, eval.claim v bank z bits j < 2 ^ digits)
    (z : eval.Hidden v) (word : Claim k digits) :
    eval.claimTest v bank bits oldFactorsAccept width z = some word ↔
      oldFactorsAccept z ∧ (∀ m, (eval.selectParameters v z bits m).isSome) ∧
        ∀ j, eval.claim v bank z bits j = (word j).val := by
  simp only [claimTest, Option.ite_some_none_eq_some, funext_iff, Fin.ext_iff, and_assoc]

open Classical in
/-- The original Boolean old factors and the verified local maps give exactly the sum
weighted by the number of typed histories returning each claim. -/
theorem tensor_eq_claim_fibers (oldFactorsAccept : eval.Hidden v → Prop)
    (width : ∀ z j, eval.claim v bank z bits j < 2 ^ digits)
    (oldValue : ∀ z,
      letI := Fintype.ofFinite {u : V // place u = v}
      (∏ u : {u : V // place u = v}, N.tensor u.val (eval.oldAssignment v z bits u)) =
        if oldFactorsAccept z then 1 else 0) :
    M.tensor v bits = ∑ word : Claim k digits,
      (Nat.card {z : eval.Hidden v //
        eval.claimTest v bank bits oldFactorsAccept width z = some word} : K) *
        ∏ j, scalar j ^ (word j).val := by
  let : Finite (eval.Hidden v) := eval.hiddenFinite v
  let : Fintype (eval.Hidden v) := Fintype.ofFinite _
  rw [← sum_by_claim (eval.claimTest v bank bits oldFactorsAccept width)]
  rw [eval.tensor_eq_claimProducts v bank bits]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [oldValue]
  by_cases ho : oldFactorsAccept z
  · simp only [claimTest, ho, true_and, ite_true, one_mul]
    split <;> rfl
  · simp [claimTest, ho]

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction
