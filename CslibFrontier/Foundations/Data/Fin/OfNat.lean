/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Additive and Injectivity Lemmas for `Fin.ofNat`

Small modular-arithmetic lemmas for `Fin.ofNat n` (`[NeZero n]`): compatibility with natural-number
addition (`Cslib.ForMathlib.Fin.ofNat_add_ofNat`, `Cslib.ForMathlib.Fin.ofNat_add_one`),
injectivity below `n` (`Cslib.ForMathlib.Fin.ofNat_eq_ofNat_iff_of_lt`), and vanishing on
`{1, …, n}` (`Cslib.ForMathlib.Fin.ofNat_eq_zero_iff_of_pos_le`).

## Main results

* `Cslib.ForMathlib.Fin.ofNat_add_ofNat`, `Cslib.ForMathlib.Fin.ofNat_add_one`: `Fin.ofNat n`
  preserves natural-number addition and successor.
* `Cslib.ForMathlib.Fin.ofNat_eq_ofNat_iff_of_lt`: `Fin.ofNat n` is injective on `{0, …, n - 1}`.
* `Cslib.ForMathlib.Fin.ofNat_eq_zero_iff_of_pos_le`: for `0 < d ≤ n`, `Fin.ofNat n d = 0 ↔ d = n`.
-/

public section

namespace Cslib.ForMathlib.Fin

/-- `Fin.ofNat n` preserves natural-number addition. -/
theorem ofNat_add_ofNat {n : ℕ} [NeZero n] (a b : ℕ) :
    Fin.ofNat n a + Fin.ofNat n b = Fin.ofNat n (a + b) :=
  Fin.ext (Nat.add_mod a b n).symm

/-- Adding `1` to `Fin.ofNat n a` yields `Fin.ofNat n (a + 1)`. -/
theorem ofNat_add_one {n : ℕ} [NeZero n] (a : ℕ) :
    Fin.ofNat n a + 1 = Fin.ofNat n (a + 1) :=
  Fin.ext (Nat.add_mod a 1 n).symm

/-- `Fin.ofNat n` is injective on natural numbers strictly below `n`. -/
theorem ofNat_eq_ofNat_iff_of_lt {n a b : ℕ} [NeZero n] (ha : a < n) (hb : b < n) :
    Fin.ofNat n a = Fin.ofNat n b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hv := congrArg Fin.val h
  simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv

/-- For `0 < d ≤ n`, `Fin.ofNat n d = 0` iff `d = n`. -/
theorem ofNat_eq_zero_iff_of_pos_le {n d : ℕ} [NeZero n] (hd0 : 0 < d) (hdn : d ≤ n) :
    Fin.ofNat n d = 0 ↔ d = n := by
  refine ⟨fun h => ?_, ?_⟩
  · have hmod : d % n = 0 := congrArg Fin.val h
    exact Nat.le_antisymm hdn (Nat.le_of_not_lt fun hlt => by
      rw [Nat.mod_eq_of_lt hlt] at hmod
      omega)
  · rintro rfl
    exact Fin.ofNat_self

end Cslib.ForMathlib.Fin
