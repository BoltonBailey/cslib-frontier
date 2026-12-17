/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Complexity
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Decomposition
import Mathlib.Tactic.Ring

/-!
# Counting functions of small multiplicative complexity

There is no bound on the number of free gates. Encode just the affine coefficients of
the two inputs of each AND, the output coefficients, and one activity bit per slot.
The coefficient matrices are rectangular. Counting even unused entries simplifies the
bound while preserving the square-root scale for hard tables.

## Main results

* `Cslib.Circuits.Boolean.Zhegalkin.card_multiplicativeComplexity_le`: upper bound on the number
  of `n`-bit Boolean functions of multiplicative complexity at most `M`.
* `Cslib.Circuits.Boolean.Zhegalkin.exists_lt_multiplicativeComplexity`: explicit finite threshold
  guaranteeing a Boolean function of multiplicative complexity greater than `M`.
-/

namespace Cslib.Circuits.Boolean.Zhegalkin

variable {n M : ℕ}

private theorem PaddedDecomp.determined {f g : BooleanFunction n} {k l : ℕ}
    (a : PaddedDecomp f M k) (b : PaddedDecomp g M l)
    (active : ∀ i : Fin M, i.val < k ↔ i.val < l)
    (hc : a.cH = b.cH) (hx : a.aX = b.aX) (hg : a.aG = b.aG)
    (hc' : a.outC = b.outC) (hx' : a.outX = b.outX) (hg' : a.outG = b.outG) :
    f = g := by
  have gates : a.gFn = b.gFn := by
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : i.val < k
      · funext x
        have operand (j : Fin (2 * M)) (hj : j.val / 2 = i.val) :
            linForm (a.cH j) (a.aX j) (a.aG j) a.gFn x =
              linForm (b.cH j) (b.aX j) (b.aG j) b.gFn x := by
          rw [hc, hx, hg]
          unfold linForm
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : t < i
          · rw [ih t ht]
          · rw [b.causal j t (by omega)]
            rfl
        rw [a.gFn_lt i hi x, b.gFn_lt i ((active i).mp hi) x]
        exact congrArg₂ Bool.and (operand _ (by dsimp; omega)) (operand _ (by dsimp; omega))
      · rw [a.gFn_ge i (le_of_not_gt hi), b.gFn_ge i (le_of_not_gt (mt (active i).mpr hi))]
  funext x
  rw [a.out_eq, b.out_eq, gates, hc', hx', hg']

/-- The coefficient budget suffices even for circuits with unrestricted reuse and free XOR. -/
public theorem card_multiplicativeComplexity_le (n M : ℕ) :
    Nat.card {f : BooleanFunction n // multiplicativeComplexity (single f) ≤ M} ≤
      2 ^ (M + (2 * M + 1) * (1 + n + M)) := by
  classical
  let A := {f : BooleanFunction n // multiplicativeComplexity (single f) ≤ M}
  choose c hc hcost using fun f : A => multiplicativeComplexity_le_iff.mp f.property
  let D (f : A) := Classical.choice (exists_paddedDecomp (c f) (hc f) (hcost f))
  let encode := fun f : A =>
    ((fun i : Fin M => decide (i.val < (c f).program.cost andCost)),
     (D f).cH, (D f).aX, (D f).aG, (D f).outC, (D f).outX, (D f).outG)
  have inj : Function.Injective encode := by
    intro f g he
    simp only [encode, Prod.mk.injEq] at he
    obtain ⟨e, e₁, e₂, e₃, e₄, e₅, e₆⟩ := he
    exact Subtype.ext ((D f).determined (D g) (fun i => by simpa using congrFun e i)
      e₁ e₂ e₃ e₄ e₅ e₆)
  rw [Nat.card_eq_fintype_card]
  apply (Fintype.card_le_of_injective encode inj).trans
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  apply le_of_eq
  rw [show 2 * (2 ^ n * 2 ^ M) = 2 ^ (1 + (n + M)) by rw [pow_add, pow_one, pow_add]]
  simp only [← pow_mul, ← pow_add]
  congr 1
  ring

/-- An explicit finite threshold for existence of a hard Boolean table. -/
public theorem exists_lt_multiplicativeComplexity
    (h : M + (2 * M + 1) * (1 + n + M) < 2 ^ n) :
    ∃ f : BooleanFunction n, M < multiplicativeComplexity (single f) := by
  by_contra! he
  have hle := Nat.card_le_card_of_injective
    (fun f : BooleanFunction n => (⟨f, he f⟩ : {g // multiplicativeComplexity (single g) ≤ M}))
    (fun _ _ e => congrArg Subtype.val e)
  have hh := hle.trans (card_multiplicativeComplexity_le n M)
  simp only [BooleanFunction, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool] at hh
  exact (Nat.pow_lt_pow_right Nat.one_lt_two h).not_ge hh

end Cslib.Circuits.Boolean.Zhegalkin
