/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedColumnResources
public import CslibFrontier.Computability.Circuit.Arithmetic.DegreeComponentBorder
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedBorderColumn

/-!
# Bit budget for the prime chosen by characteristic-zero descent

The size bound covers the word length, circuit size and ceiling binary log of the
exceptional factor. The parameter count is bounded by the same polynomial budget
used for signed column advice.

## Main results

* `exists_bounded_column_of_signed_border_charZero` chooses a prime avoiding the
  exceptional factor and bounds its ceiling binary logarithm by `columnPrimeBits`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Turing.MultiTapeTM.Universal.Signed

/-- A characteristic-zero border circuit gives an effective column at a prime avoiding
the exceptional factor `E`. The same polynomial budget covers all possible input sizes
and all exceptional factors at most `2 ^ M`. -/
theorem exists_bounded_column_of_signed_border_charZero {K : Type*} [Field K] [CharZero K]
    {Q : Type*} [Fintype Q] {n s h M E : ℕ}
    (hn : 1 ≤ n) (hnM : n ≤ M) (hsM : s ≤ M) (hE : 0 < E) (hEM : Nat.clog 2 E ≤ M)
    (eParam : Param (n * 2) s n ≃ Fin h)
    (hc : ApproximatedWithinDegree
      (MvPolynomial.map (Int.castRingHom K) (polynomial n)) n s) :
    ∃ (p : ℕ) (hp : p.Prime),
      letI : Fact p.Prime := ⟨hp⟩
      ¬p ∣ E ∧ Nat.clog 2 p ≤ columnPrimeBits M ∧ HasEffectiveGraphColumn Q eParam p := by
  obtain ⟨p, hp, hsize, hgood, heff⟩ :=
    exists_effective_column_of_signed_border_charZero (Q := Q) E hE hn eParam hc
  refine ⟨p, hp, hgood, (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (hsize.trans ?_), heff⟩
  have hB : max 1 (max (n * 2) (n * (s + 1) ^ 2)) ≤ 1 + 2 * M + M * (M + 1) ^ 2 := by
    have : n * (s + 1) ^ 2 ≤ M * (M + 1) ^ 2 := by gcongr
    omega
  have hd : 2 * n - 1 ≤ 2 * M := by omega
  have hcard := card_signedColumnParam_le hnM hsM
  unfold columnPrimeBits
  dsimp only
  gcongr

end Cslib.Circuits.Arithmetic.ParseTable
