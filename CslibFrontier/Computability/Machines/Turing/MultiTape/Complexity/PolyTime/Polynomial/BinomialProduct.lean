/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.BinomialProduct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD

/-!
# Polynomial time for signed binomial-product coefficients

The degree cap and the exponent pairs are in unary. All intermediate coefficients use
signed binary encoding. Their bit lengths grow at most linearly in the number of input
pairs. This certifies the arithmetic after the factor list and degree cap are supplied
[OpenAI2026HamiltonianPermanent, Theorem 11.2].

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.binomialProductTrunc`: compute the truncated table.
* `Turing.MultiTapeTM.ComputableInPolyTime.binomialProductCoeff`: compute one coefficient of the
  formal product.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

open Cslib.ForMathlib.Polynomial.CoeffList
open Cslib.ForMathlib.Polynomial (CoeffList.binomialProductTrunc)

private abbrev encExp := encProd encUnary encUnary
private abbrev encTable := encList encIntBin
private abbrev encStep := encProd (encProd encUnary encTable) encExp

private theorem shifted_polyTime {α : Type} {enc : α ↪ List Bool} {l : α → List ℤ} {k s : α → ℕ}
    (hl : ComputableInPolyTime l enc encTable) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun p => if s p ≤ k p then (l p).getD (k p - s p) 0 else 0)
      enc encIntBin := by
  simpa only [decide_eq_true_eq] using
    (unary_le' hs hk).ite (listGetDWithInput hl (unary_sub' hk hs) 0) (const 0)

private theorem mulBinomialTrunc_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List ℤ) × (ℕ × ℕ) => mulBinomialTrunc p.1.1 p.2 p.1.2)
      encStep encTable := by
  unfold mulBinomialTrunc
  apply mapWithInput (encA := encUnary)
  · fun_prop
  · apply intBin_sub' <;> apply shifted_polyTime <;> fun_prop

private theorem length_encoded_table (S : ℕ) (fs : List (ℕ × ℕ)) :
    (encTable (CoeffList.binomialProductTrunc S fs)).length ≤
      (S + 1) * (2 * (fs.length + 2) + 1) := by
  rw [← length_binomialProductTrunc S fs]
  apply length_encList_le
  intro z hz
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hz
  rw [length_encIntBin, ← he, ← List.getD_eq_getElem _ 0 hi]
  apply Nat.add_le_add_right
  apply Nat.size_le.mpr
  exact (natAbs_getD_binomialProductTrunc_le S fs i).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

/-- A multitape Turing machine computes the table in time polynomial in its unary degree
cap and the list of exponent pairs. -/
theorem binomialProductTrunc :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => CoeffList.binomialProductTrunc p.1 p.2)
      (encProd encUnary (encList (encProd encUnary encUnary))) (encList encIntBin) := by
  let encIn := encProd encUnary (encList encExp)
  let init (s : ℕ) : List ℤ := (List.range (s + 1)).map fun k => if k = 0 then 1 else 0
  have hinit : ComputableInPolyTime init encUnary encTable := by
    have hc : ComputableInPolyTime (fun k : ℕ => if k = 0 then (1 : ℤ) else 0)
        encUnary encIntBin := by
      simpa only [decide_eq_true_eq, Nat.le_zero] using
        (unary_le' id' (const (0 : ℕ))).ite
          (const (1 : ℤ) : ComputableInPolyTime _ encUnary encIntBin) (const 0)
    exact (map hc).comp (range.comp (unary_add' id' (const 1)))
  let B (p : ℕ × List (ℕ × ℕ)) := ((encIn p).length + 1) * (2 * ((encIn p).length + 2) + 1)
  have h := foldlWith (encA := encExp) (encL := encList encExp) (encB := encTable)
    (encP := encUnary) (encIn := encIn) (par := Prod.fst) (list := fun p => p.2.reverse)
    (init := fun p => init p.1) (step := fun s t f => mulBinomialTrunc s f t)
    (fst _ _) ((listReverse encExp).comp (snd _ _)) (hinit.comp (fst _ _))
    mulBinomialTrunc_polyTime (B := B)
    ((PolyBounded.self.add (.const 1)).mul
      (((PolyBounded.const 2).mul (PolyBounded.self.add (.const 2))).add (.const 1)))
    (fun p i _ => ?_)
  · convert h using 1
    funext p
    simp [CoeffList.binomialProductTrunc, init, List.foldl_reverse]
  · let fs := (p.2.reverse.take i).reverse
    have hf : (p.2.reverse.take i).foldl (fun t f => mulBinomialTrunc p.1 f t) (init p.1) =
        CoeffList.binomialProductTrunc p.1 fs := by
      simp [fs, CoeffList.binomialProductTrunc, init, List.foldr_reverse]
    rw [hf]
    refine (length_encoded_table p.1 fs).trans (Nat.mul_le_mul ?_ ?_)
    · simp only [encIn, length_encProd, encUnary_apply, List.length_replicate]
      omega
    · have hfs : fs.length ≤ p.2.length := by simp [fs]
      have hlen := length_le_length_encList encExp p.2
      simp only [encIn, length_encProd, encUnary_apply, List.length_replicate]
      omega

/-- Compute the requested coefficient of a product of monomial differences in polynomial time.
The requested degree and each exponent pair are supplied in unary. The coefficient is returned
in signed binary. -/
theorem binomialProductCoeff :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => (p.2.map binomialFactor).prod.coeff p.1)
      (encProd encUnary (encList (encProd encUnary encUnary))) encIntBin :=
  (listGetDWithInput binomialProductTrunc (fst _ _) 0).of_enc_eq fun p => by
    rw [getD_binomialProductTrunc p.2 le_rfl]

end Turing.MultiTapeTM.ComputableInPolyTime
