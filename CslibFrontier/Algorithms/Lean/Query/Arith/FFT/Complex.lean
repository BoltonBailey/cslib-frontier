/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Shared Complex FFT Helpers

Shared complex root of unity and zero-extension padding used by FFT-based arithmetic query
clients (`BoolConvolution`, `Toeplitz`).
-/

public section

namespace Cslib.Query

/-- Principal complex root of unity `ω = exp(π i / 2 ^ k)` satisfying `ω ^ (2 ^ k) = -1`. -/
noncomputable def complexRootPowTwo (k : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / (2 ^ k : ℂ))

theorem complexRootPowTwo_pow_eq_neg_one (k : ℕ) :
    (complexRootPowTwo k) ^ (2 ^ k) = -1 := by
  rw [complexRootPowTwo, ← Complex.exp_natCast_mul]
  have hne : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
  have hmul : ((2 ^ k : ℕ) : ℂ) * (Real.pi * Complex.I / (2 ^ k : ℂ)) = Real.pi * Complex.I := by
    push_cast
    exact mul_div_cancel₀ _ hne
  rw [hmul, Complex.exp_pi_mul_I]

/-- Zero-extend a finite vector `v : Fin n → α` to length `N`. -/
@[expose] def zeroPad {α : Type*} [Zero α] {n : ℕ} (N : ℕ) (v : Fin n → α) (i : Fin N) : α :=
  if h : i.val < n then v ⟨i.val, h⟩ else 0

end Cslib.Query
