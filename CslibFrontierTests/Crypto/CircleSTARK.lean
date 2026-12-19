/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.CircleSTARK.CircleFFT
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Checked Tests for Circle STARKs (Slice 1: Circle Group, Mersenne-31, Twin Cosets, FFT)

Exercises `CircleGroup`, `Mersenne31`, `TwinCoset`, and `CircleFFT` from an ordinary `module`
client (no `import all`) across prime fields `p ≡ 3 (mod 4)`:

1. **`ZMod 7` (`|C(𝔽_7)| = 8`):** concrete generator `(2, 2)` of exact order `8`, standard-position
   twin-coset of size `4`, explicit forward/inverse Circle FFT evaluation (`![6, 0, 1, 4]`), and
   sharpness of the circle root-count bound (`Y - 2` has `2` roots).
2. **`ZMod 31` (`|C(𝔽_31)| = 32`):** concrete generator `(2, 11)` of exact order `32`, `8`-point
   standard-position twin-coset, and top `π_x`-vanishing check.
3. **Mersenne-31 (`M31`):** external-`module` reducibility check of `m31StandardCoset` and
   `circleFFT` over `M31`.
-/

public section

namespace CslibFrontierTests.Crypto.CircleSTARK

open Cslib.Crypto.Protocols.CircleSTARK

/-! ### Part 1: `ZMod 7` (`|C(𝔽_7)| = 8`) -/

instance instPrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private example : Fintype.card (CirclePoint (ZMod 7)) = 8 := by
  simpa using CirclePoint.card_circlePoint_zmod (p := 7) (by decide)

/-- Concrete generator `(2, 2)` of `C(𝔽_7)` of order `8`. -/
@[expose] def gen7 : CirclePoint (ZMod 7) :=
  ⟨2, 2, by decide⟩

/-- `gen7` has exact order `8 = 2 ^ 3` in `CirclePoint (ZMod 7)`. -/
theorem orderOf_gen7 : orderOf gen7 = 8 := by
  have hdvd : orderOf gen7 ∣ 2 ^ 3 := by
    have hcard : Fintype.card (CirclePoint (ZMod 7)) = 2 ^ 3 := by
      simpa using CirclePoint.card_circlePoint_zmod (p := 7) (by decide)
    simpa only [hcard] using orderOf_dvd_card (x := gen7)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hnot4 : ¬ k ≤ 2 := by
    intro hle
    have hpow : gen7 ^ 4 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hk_eq ▸ Nat.pow_dvd_pow 2 hle)
    have hx : (gen7 ^ 4).x = -1 := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, CirclePoint.pow_two_pow_x]
      decide
    have h1 : (-1 : ZMod 7) = 1 := hx.symm.trans (congrArg CirclePoint.x hpow)
    exact (by decide : (-1 : ZMod 7) ≠ 1) h1
  have hk3 : k = 3 := by omega
  rw [hk_eq, hk3]; rfl

/-- Standard-position twin-coset of size `4` over `ZMod 7`. -/
@[expose] def coset7 : TwinCoset (ZMod 7) 1 :=
  TwinCoset.standard gen7 (by decide) orderOf_gen7

private example : coset7.cosetX = 0 :=
  TwinCoset.standard_cosetX gen7 (by decide) orderOf_gen7

-- Concrete forward Circle FFT on `ZMod 7` matches `1 + 2y + 3x + 4xy` at every point of `coset7`.
private example :
    let c : Fin 4 → ZMod 7 := ![1, 2, 3, 4]
    ∀ i : Fin 4,
      circleFFT coset7 c i =
        1 + 2 * (coset7.point i).y + 3 * (coset7.point i).x +
          4 * (coset7.point i).x * (coset7.point i).y := by
  intro c i
  fin_cases i <;> decide

-- Concrete forward/inverse Circle FFT round-trip and exact evaluation vector on `ZMod 7`.
private example :
    circleFFT coset7 ![1, 2, 3, 4] = ![6, 0, 1, 4] ∧
      circleIFFT coset7 ![6, 0, 1, 4] = ![1, 2, 3, 4] := by
  have hfwd : circleFFT coset7 ![1, 2, 3, 4] = ![6, 0, 1, 4] := by
    funext i; fin_cases i <;> decide
  exact ⟨hfwd, hfwd ▸ circleIFFT_circleFFT coset7 ![1, 2, 3, 4]⟩

-- Sharpness of the circle root-count bound (`card_roots_le_of_degree_lt`):
-- `f(x, y) = y - 2 ∈ circleFFTSpace (ZMod 7) 1` (`d = 1`) has `2` roots `(2, 2)` and `(5, 2)`.
private example :
    let f : CirclePoly (ZMod 7) := CirclePoly.Y - CirclePoly.C 2
    let p₁ : CirclePoint (ZMod 7) := ⟨2, 2, by decide⟩
    let p₂ : CirclePoint (ZMod 7) := ⟨5, 2, by decide⟩
    f ≠ 0 ∧ f ∈ circleFFTSpace (ZMod 7) 1 ∧
      ({p₁, p₂} : Finset (CirclePoint (ZMod 7))).card = 2 ∧
      ∀ P ∈ ({p₁, p₂} : Finset (CirclePoint (ZMod 7))), f.eval P = 0 := by
  intro f p₁ p₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg CirclePoly.oddY h0
    simp [f, CirclePoly.C] at this
  · refine ⟨?_, ?_⟩
    · simp only [f, CirclePoly.sub_evenY, CirclePoly.Y_evenY, CirclePoly.C, zero_sub,
        Polynomial.degree_neg]
      exact Polynomial.degree_C_le.trans_lt (by decide)
    · simp only [f, CirclePoly.sub_oddY, CirclePoly.Y_oddY, CirclePoly.C, sub_zero,
        Polynomial.degree_one]
      decide
  · refine Finset.card_pair fun h => ?_
    exact (by decide : (2 : ZMod 7) ≠ 5) (congrArg CirclePoint.x h)
  · intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl <;> simp [f, p₁, p₂]

/-! ### Part 2: `ZMod 31` (`|C(𝔽_31)| = 32`) -/

instance instPrime31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩

private example : Fintype.card (CirclePoint (ZMod 31)) = 32 := by
  simpa using CirclePoint.card_circlePoint_zmod (p := 31) (by decide)

/-- Concrete generator `(2, 11)` of `C(𝔽_31)` of order `32`. -/
@[expose] def gen31 : CirclePoint (ZMod 31) :=
  ⟨2, 11, by decide⟩

/-- `gen31` has exact order `32 = 2 ^ 5` in `CirclePoint (ZMod 31)`. -/
theorem orderOf_gen31 : orderOf gen31 = 32 := by
  have hdvd : orderOf gen31 ∣ 2 ^ 5 := by
    have hcard : Fintype.card (CirclePoint (ZMod 31)) = 2 ^ 5 := by
      simpa using CirclePoint.card_circlePoint_zmod (p := 31) (by decide)
    simpa only [hcard] using orderOf_dvd_card (x := gen31)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hnot16 : ¬ k ≤ 4 := by
    intro hle
    have hpow : gen31 ^ (2 ^ 4) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hk_eq ▸ Nat.pow_dvd_pow 2 hle)
    have hx : (gen31 ^ (2 ^ 4)).x = -1 := by
      rw [CirclePoint.pow_two_pow_x]; decide
    have h1 : (-1 : ZMod 31) = 1 := hx.symm.trans (congrArg CirclePoint.x hpow)
    exact (by decide : (-1 : ZMod 31) ≠ 1) h1
  have hk5 : k = 5 := by omega
  rw [hk_eq, hk5]; rfl

/-- Standard-position twin-coset of size `8` over `ZMod 31`. -/
@[expose] def coset31_8 : TwinCoset (ZMod 31) 2 :=
  TwinCoset.standard (gen31 ^ 2) (by decide) (by
    rw [orderOf_pow' _ (by decide), orderOf_gen31]; decide)

-- Top `π_x` vanishing identity on the 8-point standard-position coset over `ZMod 31`.
private example (i : Fin 4) : CirclePoint.piX^[2] (coset31_8.xCoord i) = 0 := by
  rw [coset31_8.piX_iterate_top_xCoord, coset31_8, TwinCoset.standard_cosetX]

/-! ### Part 3: Mersenne-31 (`M31`) External-`module` Usability Witness -/

/-- Standard-position twin-coset of size `8` over Mersenne-31 (`M31`). -/
@[expose] def cosetM31_8 : TwinCoset M31 2 :=
  m31StandardCoset 2 (by omega)

-- Concrete external-`module` evaluation witness on `cosetM31_8`: constant polynomial `1` evaluates
-- to `1` at every point of `cosetM31_8` via `circleFFT`.
private example (i : Fin 8) :
    circleFFT cosetM31_8 ![1, 0, 0, 0, 0, 0, 0, 0] i = 1 := by
  rw [circleFFT_eq_eval]
  simp [fftCirclePoly, fftPolyX, CirclePoly.eval]

end CslibFrontierTests.Crypto.CircleSTARK
