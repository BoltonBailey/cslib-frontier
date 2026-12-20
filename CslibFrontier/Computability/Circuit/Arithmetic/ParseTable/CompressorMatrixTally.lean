/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorClaims
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Reducing a directory tally modulo a natural number

A directory choice and a vector of exponent claims specify a monomial. The private
machine agrees with its natural multiplicity only on admitted inputs. Assigning zero
weight to the other inputs lets us reduce the whole tally when its value is a natural
number, even if individual monomials have no natural-number representation.

## Main definitions

* `ReducesTo` asks a residue evaluator to preserve natural-valued sums of monomials
  with exponents below a strict cap.

## Main results

* `ReducesTo.directoryTally` transfers the guarded sum under a uniform bound on
  accumulated exponents.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix

open CompressorClaims

variable {s p : ℕ} {K : Type*} [CommSemiring K]

/-- Transfer a tally equal to the cast of a natural number by evaluating its monomials.
The exponent bound is exclusive. -/
@[expose] def ReducesTo (scalar : Fin s → K) (eval : (Fin s → ℕ) → ZMod p)
    (cap : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (w : ι → ℕ) (t : ι → Fin s → ℕ) (k : ℕ),
    (∀ x i, t x i < cap) →
    ∑ x, (w x : K) * ∏ i, scalar i ^ t x i = k →
    ∑ x, (w x : ZMod p) * eval (t x) = k

/-- A reduction for a larger exponent range also works on a smaller one. -/
theorem ReducesTo.mono {scalar : Fin s → K} {eval : (Fin s → ℕ) → ZMod p}
    {cap cap' : ℕ} (red : ReducesTo scalar eval cap) (h : cap' ≤ cap) :
    ReducesTo scalar eval cap' :=
  fun ι _ w t k ht => red ι w t k fun x i => (ht x i).trans_le h

/-- Pack the admission and public checks into the natural weight before reduction.
This lets the processor be specified only on valid inputs. -/
theorem ReducesTo.directoryTally {scalar : Fin s → K} {eval : (Fin s → ℕ) → ZMod p}
    {cap : ℕ} (red : ReducesTo scalar eval cap)
    {A R V : Type} [Fintype A] [Fintype R] [Fintype V] [DecidableEq V] {digits : ℕ}
    (admit : A → Prop) (pub : R → Prop) [DecidablePred admit] [DecidablePred pub]
    (count : A → R → (V → Claim s digits) → ℕ)
    (weight : A → R → (V → Claim s digits) → ℤ)
    (hw : ∀ a, admit a → ∀ r, pub r → ∀ g, weight a r g = count a r g)
    (hfit : Fintype.card V * (2 ^ digits - 1) < cap) (k : ℕ)
    (htally : (k : K) = ∑ a, if admit a then ∑ r, if pub r then
      ∑ g : V → Claim s digits, (count a r g : K) *
        ∏ i, scalar i ^ totals g i else 0 else 0) :
    (k : ZMod p) = ∑ a, if admit a then ∑ r, if pub r then
      ∑ g : V → Claim s digits, (weight a r g : ZMod p) *
        eval (totals g)
      else 0 else 0 := by
  let X := A × R × (V → Claim s digits)
  let w : X → ℕ := fun ⟨a, r, g⟩ => if admit a ∧ pub r then count a r g else 0
  let t : X → Fin s → ℕ := fun ⟨_, _, g⟩ => totals g
  have ht (x : X) (i : Fin s) : t x i < cap := by
    obtain ⟨_, _, g⟩ := x
    exact (Finset.sum_le_card_nsmul Finset.univ (fun v => (g v i).val) (2 ^ digits - 1)
      fun v _ => Nat.le_sub_one_of_lt (g v i).isLt).trans_lt (by simpa using hfit)
  refine (red X w t k ht ?_).symm.trans ?_ <;>
    simp +contextual [X, Fintype.sum_prod_type, w, t, Nat.cast_ite, ite_and, ite_mul,
      Finset.sum_ite_irrel, htally, hw]

end Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix
