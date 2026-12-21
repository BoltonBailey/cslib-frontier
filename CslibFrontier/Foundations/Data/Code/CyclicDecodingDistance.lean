/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicDecoding
import CslibFrontier.Foundations.Data.Hamming

/-!
# Decoding polynomial codes with consecutive roots from a distance bound

The coefficient of degree `order i` is transmitted at position `i`. Evaluating a multiple of
the generator at a root yields a zero syndrome in this order, even when the roots live in an
extension field. Consecutive roots give exactly the checks required by the Forney decoder.

The polynomial need not divide `X ^ n - 1`. The locator order may exceed the word length,
which covers shortening by omitting high zero coefficients.

The Hamming interface imports analysis. The algebraic decoder in `CyclicDecoding` remains
independent of the real numbers.
-/

public section

namespace Cslib.Code.BerlekampMasseyBCHForney

open Polynomial

variable {F E : Type*} [Field F] [Field E] {n b t : ℕ} {α : E}

/-- Recover a polynomial codeword from a received word within the correction radius.
Errors can occur at any coordinates and the received symbols may lie in the larger field. -/
theorem bmForneyDecode_eq_of_mem_cyclicCodeOfGen_of_hammingDist_le [DecidableEq E]
    (ι : F →+* E) (order : Equiv.Perm (Fin n)) (hn : n ≤ orderOf α)
    {g : F[X]} (roots : ∀ j < 2 * t, eval₂ ι (α ^ (b + j)) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n g) {rx : Fin n → E}
    (h : hammingDist rx (fun i => ι (c (order i))) ≤ t) :
    bmForneyDecode (fun i => α ^ (order i).val) b t rx = fun i => ι (c (order i)) := by
  rw [← ForMathlib.hammingNorm_sub] at h
  simpa only [add_sub_cancel] using
    bmForneyDecode_eq_of_mem_cyclicCodeOfGen ι order hn roots hc h

end Cslib.Code.BerlekampMasseyBCHForney
