/-
Copyright (c) 2026 CslibFrontier Contributors, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.PolyTime.BitString.LowDegreeHSG
import CslibFrontier.Probability.Fooling.LowDegreeHSG
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.GaloisField

set_option linter.privateModule false

/-!
# Client Tests: Low-Degree Polynomial Hitting Set Generators

Exercises the public API of `CslibFrontier.Probability.Fooling.LowDegreeHSG` (plain `import`, no
`import all`, no `native_decide`):
* Concrete numerical seed-length and hitting-set cardinality wins strictly beating `n`, `|F| ^ n`,
  and `(d + 1) ^ n`.
* Genuine nontrivial-regime witnesses where seed length is strictly smaller than `n` and the
  hitting-set cardinality strictly beats `(d + 1) ^ n`, retaining the full density / `IsHittingSet`
  guarantees (`(512, 2, 1)` on `𝔽₂` with `253 < 512`; `(ZMod 11, 300, 2)` with
  `11 ^ 105 < 3 ^ 300`).
* Small-`n` concrete polynomial smoke checks (explicitly small-`n` API sanity checks where seed
  length exceeds `n`, not nontrivial-seed witnesses).
-/

namespace CslibFrontierTests.Probability.Fooling.LowDegreeHSG

open Cslib Cslib.BitString Cslib.Circuits.Arithmetic Finset

/-! ### 1. Numerical Seed-Length and Cardinality Wins -/

example : f2HSGSeedLen 512 2 1 = 253 ∧ f2HSGSeedLen 512 2 1 < 512 := by
  decide

example : f2HSGSeedLen 2048 3 3 = 567 ∧ f2HSGSeedLen 2048 3 3 < 2048 := by
  decide

example : f2HSGSeedLen 4096 4 4 = 812 ∧ f2HSGSeedLen 4096 4 4 < 4096 := by
  decide

example : largeFieldSeedExp 11 300 2 1 = 105 ∧ largeFieldSeedExp 11 300 2 1 < 300 := by
  decide

/-- At `q = 11`, `d = 2`, `t = 1`, `n = 300`, the elementary large-field HSG has seed cardinality
`11 ^ 105`, strictly beating both `11 ^ 300` and the trivial interpolation grid `(2 + 1) ^ 300`. -/
example : 11 ^ largeFieldSeedExp 11 300 2 1 < (2 + 1) ^ 300 := by
  rw [show largeFieldSeedExp 11 300 2 1 = 105 by decide]
  have h2 : 11 ^ 105 < 16 ^ 105 := Nat.pow_lt_pow_left (by decide) (by decide)
  have h3 : 16 ^ 105 = (2 ^ 7) ^ 60 := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_mul]
  have h4 : (2 ^ 7) ^ 60 < (3 ^ 5) ^ 60 := Nat.pow_lt_pow_left (by decide) (by decide)
  have h5 : (3 ^ 5) ^ 60 = (2 + 1) ^ 300 := by rw [← pow_mul]
  omega

/-! ### 2. Nontrivial-Regime Witnesses (Seed Strictly Shorter Than `n`) -/

/-- **Nontrivial-regime `𝔽₂`-HSG witness at `(n, d, t) = (512, 2, 1)`**: seed length `253 < 512`,
retaining the full universal density guarantee `(1 - 1/2) * (1/2)^2 = 1/8` for `f2LowDegreeHSG`
over all nonzero degree-`≤ 2` polynomials on `BitString 512`, and witnessing on `x₀ x₁`. -/
example :
    f2HSGSeedLen 512 2 1 = 253 ∧
    f2HSGSeedLen 512 2 1 < 512 ∧
    (∀ P : BitString 512 → ZMod 2, P ∈ lowDegree (ZMod 2) (Fin 512) 2 → P ≠ 0 →
      (1 - (1 / 2 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 2 ≤
        (#{s : BitString (f2HSGSeedLen 512 2 1) | P (f2LowDegreeHSG 512 2 1 s) = 1} : ℝ) /
          2 ^ f2HSGSeedLen 512 2 1) ∧
    (1 / 8 : ℝ) ≤
      (#{s : BitString (f2HSGSeedLen 512 2 1) |
          monomial (ZMod 2) ({0, 1} : Finset (Fin 512)) (f2LowDegreeHSG 512 2 1 s) = 1} : ℝ) /
        2 ^ f2HSGSeedLen 512 2 1 ∧
    ∃ s, monomial (ZMod 2) ({0, 1} : Finset (Fin 512)) (f2LowDegreeHSG 512 2 1 s) = 1 := by
  let P : BitString 512 → ZMod 2 := monomial (ZMod 2) ({0, 1} : Finset (Fin 512))
  have hP_mem : P ∈ lowDegree (ZMod 2) (Fin 512) 2 :=
    monomial_mem_lowDegree (R := ZMod 2) (Finset.card_le_two)
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (fun _ : Fin 512 => true)
    simp [P, monomial_apply] at h1
  have hdens := f2LowDegreeHSG_density_ge 512 2 1 hP_mem hP_ne
  have hnorm : (1 - (1 / 2 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 2 = (1 / 8 : ℝ) := by norm_num
  exact ⟨by decide, by decide, fun _ hP hP0 => f2LowDegreeHSG_density_ge 512 2 1 hP hP0,
    hnorm ▸ hdens, exists_f2_lowDegree_hitting_point (by decide) hdens⟩

/-- **Nontrivial-regime large-field `IsHittingSet` witness at `(ZMod 11, n = 300, d = 2)`**:
retains the full `IsHittingSet` guarantee with cardinality `H.card ≤ 11 ^ 105 < 3 ^ 300` (strictly
beating the trivial interpolation grid `(d + 1) ^ n`), and witnesses on `x₀ x₂ - x₁²` over
`Fin 300`. -/
example :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    largeFieldSeedExp 11 300 2 1 = 105 ∧
    (largeFieldLowDegreeHittingSet (ZMod 11) 300 2).card ≤ 11 ^ largeFieldSeedExp 11 300 2 1 ∧
    (largeFieldLowDegreeHittingSet (ZMod 11) 300 2).card < 3 ^ 300 ∧
    IsHittingSet (largeFieldLowDegreeHittingSet (ZMod 11) 300 2)
      {P : MvPolynomial (Fin 300) (ZMod 11) | P.totalDegree ≤ 2} ∧
    ∃ a ∈ largeFieldLowDegreeHittingSet (ZMod 11) 300 2, MvPolynomial.eval a
      (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 :
        MvPolynomial (Fin 300) (ZMod 11)) ≠ 0 := by
  intro _
  let Q : MvPolynomial (Fin 300) (ZMod 11) :=
    MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2
  have hQ_deg : Q.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h0 := MvPolynomial.totalDegree_X (R := ZMod 11) (0 : Fin 300)
      have h2 := MvPolynomial.totalDegree_X (R := ZMod 11) (2 : Fin 300)
      omega
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have h1 := MvPolynomial.totalDegree_X (R := ZMod 11) (1 : Fin 300)
      omega
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun i : Fin 300 => if i = 1 then (0 : ZMod 11) else 1))
      h0
    simp [Q] at hev
  have hdq : 2 < Fintype.card (ZMod 11) := by simp [ZMod.card]
  have hcard := card_largeFieldLowDegreeHittingSet_le (ZMod 11) 300 2
  have hhit := isHittingSet_largeFieldLowDegreeHittingSet (ZMod 11) 300 2 hdq
  rw [ZMod.card] at hcard
  have hexp : largeFieldSeedExp 11 300 2 1 = 105 := by decide
  have hpow_lt : 11 ^ 105 < 3 ^ 300 := by
    have h2 : 11 ^ 105 < 16 ^ 105 := Nat.pow_lt_pow_left (by decide) (by decide)
    have h3 : 16 ^ 105 = (2 ^ 7) ^ 60 := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_mul]
    have h4 : (2 ^ 7) ^ 60 < (3 ^ 5) ^ 60 := Nat.pow_lt_pow_left (by decide) (by decide)
    have h5 : (3 ^ 5) ^ 60 = 3 ^ 300 := by rw [← pow_mul]
    omega
  have hlt : (largeFieldLowDegreeHittingSet (ZMod 11) 300 2).card < 3 ^ 300 :=
    lt_of_le_of_lt hcard (hexp ▸ hpow_lt)
  exact ⟨hexp, hcard, hlt, hhit, hhit Q hQ_deg hQ_ne⟩

/-! ### 3. Small-`n` Concrete Polynomial Smoke Checks (Seed Length Exceeds `n`) -/

/-- Small-`n` polynomial smoke check (`n = 4`, where `f2HSGSeedLen 4 2 1 = 99 > 4`): checks
density bound `≥ (1 - 1/2) * (1/2)^2 = 1/8` and hitting on `x₀ x₁` for `f2LowDegreeHSG`. -/
example :
    (1 / 8 : ℝ) ≤
      (#{s : BitString (f2HSGSeedLen 4 2 1) |
          monomial (ZMod 2) ({0, 1} : Finset (Fin 4)) (f2LowDegreeHSG 4 2 1 s) = 1} : ℝ) /
        2 ^ f2HSGSeedLen 4 2 1 ∧
    ∃ s, monomial (ZMod 2) ({0, 1} : Finset (Fin 4)) (f2LowDegreeHSG 4 2 1 s) = 1 := by
  let P : BitString 4 → ZMod 2 := monomial (ZMod 2) ({0, 1} : Finset (Fin 4))
  have hP_mem : P ∈ lowDegree (ZMod 2) (Fin 4) 2 :=
    monomial_mem_lowDegree (R := ZMod 2) (by decide : ({0, 1} : Finset (Fin 4)).card ≤ 2)
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (fun _ : Fin 4 => true)
    simp [P, monomial_apply] at h1
  have hdens := f2LowDegreeHSG_density_ge 4 2 1 hP_mem hP_ne
  refine ⟨?_, exists_f2_lowDegree_hitting_point (by decide) hdens⟩
  have hnorm : (1 - (1 / 2 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 2 = (1 / 8 : ℝ) := by norm_num
  exact hnorm ▸ hdens

/-- Small-`n` polynomial smoke check (`n = 4`, where `f2HSGSeedLen 4 2 2 = 126 > 4`): checks
density bound `≥ (1 - 1/4) * (1/2)^2 = 3/16` and hitting on quadratic `x₀ x₁ + x₂ x₃` for
`f2LowDegreeHSG`. -/
example :
    (3 / 16 : ℝ) ≤
      (#{s : BitString (f2HSGSeedLen 4 2 2) |
          (monomial (ZMod 2) ({0, 1} : Finset (Fin 4)) +
            monomial (ZMod 2) ({2, 3} : Finset (Fin 4))) (f2LowDegreeHSG 4 2 2 s) = 1} : ℝ) /
        2 ^ f2HSGSeedLen 4 2 2 ∧
    ∃ s, (monomial (ZMod 2) ({0, 1} : Finset (Fin 4)) +
        monomial (ZMod 2) ({2, 3} : Finset (Fin 4))) (f2LowDegreeHSG 4 2 2 s) = 1 := by
  let P : BitString 4 → ZMod 2 :=
    monomial (ZMod 2) ({0, 1} : Finset (Fin 4)) + monomial (ZMod 2) ({2, 3} : Finset (Fin 4))
  have hP_mem : P ∈ lowDegree (ZMod 2) (Fin 4) 2 :=
    Submodule.add_mem _
      (monomial_mem_lowDegree (R := ZMod 2) (by decide : ({0, 1} : Finset (Fin 4)).card ≤ 2))
      (monomial_mem_lowDegree (R := ZMod 2) (by decide : ({2, 3} : Finset (Fin 4)).card ≤ 2))
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (fun i : Fin 4 => decide (i.val < 2))
    simp [P, monomial_apply] at h1
  have hdens := f2LowDegreeHSG_density_ge 4 2 2 hP_mem hP_ne
  refine ⟨?_, exists_f2_lowDegree_hitting_point (by decide) hdens⟩
  have hnorm : (1 - (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ 2 = (3 / 16 : ℝ) := by norm_num
  rw [← hnorm]
  exact hdens

/-- Small-`n` polynomial smoke check (`n = 4`, where `f2HSGSeedLen 4 3 1 = 135 > 4`): checks
density bound `≥ (1 - 1/2) * (1/2)^3 = 1/16` and hitting on degree-3 monomial `x₀ x₁ x₂` for
`f2LowDegreeHSG`. -/
example :
    (1 / 16 : ℝ) ≤
      (#{s : BitString (f2HSGSeedLen 4 3 1) |
          monomial (ZMod 2) ({0, 1, 2} : Finset (Fin 4)) (f2LowDegreeHSG 4 3 1 s) = 1} : ℝ) /
        2 ^ f2HSGSeedLen 4 3 1 ∧
    ∃ s, monomial (ZMod 2) ({0, 1, 2} : Finset (Fin 4)) (f2LowDegreeHSG 4 3 1 s) = 1 := by
  let P : BitString 4 → ZMod 2 := monomial (ZMod 2) ({0, 1, 2} : Finset (Fin 4))
  have hP_mem : P ∈ lowDegree (ZMod 2) (Fin 4) 3 :=
    monomial_mem_lowDegree (R := ZMod 2) (by decide : ({0, 1, 2} : Finset (Fin 4)).card ≤ 3)
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (fun _ : Fin 4 => true)
    simp [P, monomial_apply] at h1
  have hdens := f2LowDegreeHSG_density_ge 4 3 1 hP_mem hP_ne
  refine ⟨?_, exists_f2_lowDegree_hitting_point (by decide) hdens⟩
  have hnorm : (1 - (1 / 2 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 3 = (1 / 16 : ℝ) := by norm_num
  exact hnorm ▸ hdens

/-- Small-`n` direct-API smoke check (`n = 3`, `K = F = ZMod 11`, `τ = id`, zero extension field
needed since `2 * 3 ≤ 11`): exercises `largeFieldLinearGen_density_ge` directly on `x₀ x₂ - x₁²`,
achieving density `≥ (1 - 1/2) * (1 - 2/11) = 9/22`. -/
example :
    (9 / 22 : ℝ) ≤
      (#{p : (Fin (largeFieldNumDirs (Fintype.card (ZMod 11)) 2 1) → ZMod 11 × ZMod 11) ×
            (Fin (largeFieldNumDirs (Fintype.card (ZMod 11)) 2 1) → ZMod 11) |
          MvPolynomial.eval (largeFieldLinearGen (LinearMap.id : ZMod 11 →ₗ[ZMod 11] ZMod 11) p)
            (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 :
              MvPolynomial (Fin 3) (ZMod 11)) ≠ 0} : ℝ) /
        ((Fintype.card (ZMod 11 × ZMod 11) : ℝ) ^ largeFieldNumDirs (Fintype.card (ZMod 11)) 2 1 *
          (Fintype.card (ZMod 11) : ℝ) ^ largeFieldNumDirs (Fintype.card (ZMod 11)) 2 1) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let Q : MvPolynomial (Fin 3) (ZMod 11) :=
    MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2
  have hQ_deg : Q.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h0 := MvPolynomial.totalDegree_X (R := ZMod 11) (0 : Fin 3)
      have h2 := MvPolynomial.totalDegree_X (R := ZMod 11) (2 : Fin 3)
      omega
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have h1 := MvPolynomial.totalDegree_X (R := ZMod 11) (1 : Fin 3)
      omega
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![1, 0, 1]) h0
    simp [Q] at hev
  have hτ : (LinearMap.id : ZMod 11 →ₗ[ZMod 11] ZMod 11) ≠ 0 := by
    intro h0
    have := congrArg (fun f : ZMod 11 →ₗ[ZMod 11] ZMod 11 => f 1) h0
    simp at this
  have hK : 2 * 3 ≤ Fintype.card (ZMod 11) := by simp [ZMod.card]
  have hdq : 2 < Fintype.card (ZMod 11) := by simp [ZMod.card]
  have hdens := largeFieldLinearGen_density_ge (t := 1) hτ hK hdq hQ_deg hQ_ne
  have hval : (1 - (1 / 2 : ℝ) ^ 1) * (1 - (2 : ℝ) / Fintype.card (ZMod 11)) = (9 / 22 : ℝ) := by
    rw [ZMod.card]
    norm_num
  exact hval.symm.le.trans hdens

end CslibFrontierTests.Probability.Fooling.LowDegreeHSG

/-!
# Tests for `CslibFrontier.Probability.Fooling.LowDegreeHSG.F2HSG`

Concrete checks on `f2HSGNumDirs`, `f2HSGSmallBiasExp`, `f2HSGSeedLen`, `f2LowDegreeHSG`,
`iterState`, `linearCombGen`, `card_filter_lowDegree_ne_zero_ge`,
`exists_lowDegree_density_le`, `prob_pos_iterState_le`, `linearCombGen_density_ge`,
`f2LowDegreeHSG_density_ge`, and `exists_f2_lowDegree_hitting_point`.
-/

namespace CslibFrontierTests.Probability.Fooling.LowDegreeHSG.F2HSG

open Finset Cslib Cslib.BitString Cslib.Probability

example : f2HSGNumDirs 2 1 = 11 := rfl

example : f2HSGSmallBiasExp 4 = 4 := by decide

example : f2HSGSeedLen 4 2 1 = 99 := by decide

/-- Concrete executable evaluation of `f2LowDegreeHSG` at `n = 1, d = 0, t = 1`
(`f2HSGSeedLen 1 0 1 = 15`): the all-zero seed outputs `false`, while activating block 0 with
`x_0 = [true, false]`, `y_0 = [true, false]`, and selector `c_0 = true` outputs `true`. -/
example :
    f2LowDegreeHSG 1 0 1 (fun _ => false) 0 = false ∧
      f2LowDegreeHSG 1 0 1 (fun i => i.val = 0 || i.val = 2 || i.val = 4) 0 = true := by
  decide

/-- Concrete executable evaluation at coordinate `i = 1 : Fin 2` for `n = 2, d = 0, t = 1`
(`f2HSGSmallBiasExp 2 = 3`, `f2HSGSeedLen 2 0 1 = 21`), exercising `fieldMul (fieldTable 3)` in
kernel reduction: activating block 0 with `y_0 = [false, true, false]` and `c_0 = true`
distinguishes `x_0 = [false, true, false]` (`true`) from `x_0 = [true, false, false]` (`false`). -/
example :
    f2LowDegreeHSG 2 0 1 (fun i => i.val = 1 || i.val = 4 || i.val = 6) 1 = true ∧
      f2LowDegreeHSG 2 0 1 (fun i => i.val = 0 || i.val = 4 || i.val = 6) 1 = false := by
  decide

/-- Concrete executable `decide` checks for `f2LowDegreeHSGWord`: exact agreement with
`List.ofFn (f2LowDegreeHSG ...)` on `n = 1` and `n = 2` seeds (including multi-block XOR
cancellation when blocks 0 and 1 are identical and active), plus short-seed zero padding. -/
example :
    f2LowDegreeHSGWord 1 0 1 (List.ofFn (fun _ : Fin (f2HSGSeedLen 1 0 1) => false)) =
        List.ofFn (f2LowDegreeHSG 1 0 1 (fun _ => false)) ∧
      f2LowDegreeHSGWord 1 0 1
          (List.ofFn (fun i : Fin (f2HSGSeedLen 1 0 1) => i.val = 0 || i.val = 2 || i.val = 4)) =
        [true] ∧
      f2LowDegreeHSGWord 1 0 1
          (List.ofFn (fun i : Fin (f2HSGSeedLen 1 0 1) =>
            i.val = 0 || i.val = 2 || i.val = 4 || i.val = 5 || i.val = 7 || i.val = 9)) =
        [false] ∧
      f2LowDegreeHSGWord 2 0 1
          (List.ofFn (fun i : Fin (f2HSGSeedLen 2 0 1) => i.val = 1 || i.val = 4 || i.val = 6)) =
        List.ofFn (f2LowDegreeHSG 2 0 1 (fun i => i.val = 1 || i.val = 4 || i.val = 6)) ∧
      f2LowDegreeHSGWord 2 0 1 [] = [false, false] := by
  decide

private structure F2HSGEvalInput where
  n : ℕ
  d : ℕ
  t : ℕ
  seed : List Bool

open Turing.MultiTapeTM in
private enc_structure encF2HSGEvalInput : F2HSGEvalInput where
  n : encUnary, d : encUnary, t : encUnary, seed : encBits

/-- Concrete `ComputableInPolyTime` client check exercising `@[fun_prop]`
`f2LowDegreeHSGWord_polyTime` on unary `(n, d, t)` paired with a raw seed bit-string. -/
example :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : F2HSGEvalInput => f2LowDegreeHSGWord inp.n inp.d inp.t inp.seed)
      encF2HSGEvalInput Turing.MultiTapeTM.encBits := by
  polytime

example : iterState (fun (n : ℕ) (b : Bool) => if b then n - 1 else n) 2 ![true, false, true] =
    0 := rfl

example :
    linearCombGen (fun b : BitString 2 => b)
        (![![true, false], ![true, true]], ![true, true]) = ![false, true] := by
  ext i
  fin_cases i <;> decide

example :
    2 ^ 2 ≤ 2 ^ 1 * #{x : BitString 2 | bitVal (ZMod 2) (x 0) ≠ 0} := by
  refine card_filter_lowDegree_ne_zero_ge (bitVal_mem_lowDegree (R := ZMod 2) (0 : Fin 2)) ?_
  intro h0
  have h := congrFun h0 ![true, false]
  simp only [Pi.zero_apply, Matrix.cons_val_zero, bitVal] at h
  exact one_ne_zero h

/-- Exact tightness witness pairing `exists_lowDegree_density_le` with
`card_filter_lowDegree_ne_zero_ge`: under the uniform distribution on `BitString 2`, there exists
a nonzero degree-`≤ 1` polynomial whose acceptance density is equal to `1 / 2` (both `≤ 1/2` and
`≥ 1/2`). -/
example :
    ∃ P : BitString 2 → ZMod 2, P ∈ lowDegree (ZMod 2) (Fin 2) 1 ∧ P ≠ 0 ∧
      ∑ x : BitString 2, ((PMF.uniformOfFintype (BitString 2)) x).toReal *
          (if P x = 1 then (1 : ℝ) else 0) = 1 / 2 := by
  classical
  obtain ⟨P, hP, hP0, hle⟩ := exists_lowDegree_density_le (n := 2) (d := 1) (by decide)
    (PMF.uniformOfFintype (BitString 2))
  refine ⟨P, hP, hP0, le_antisymm (by simpa using hle) ?_⟩
  have hcard := card_filter_lowDegree_ne_zero_ge hP hP0
  have hcard_eq : #{x : BitString 2 | P x = 1} = #{x : BitString 2 | P x ≠ 0} := by
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    have hlt := ZMod.val_lt (P x)
    constructor
    · intro h; rw [h]; decide
    · intro h
      have hne : (P x).val ≠ 0 := fun hv => h ((ZMod.val_eq_zero _).1 hv)
      have hv1 : (P x).val = 1 := by omega
      rw [← ZMod.natCast_zmod_val (P x), hv1]; rfl
  have hsum : ∑ x : BitString 2, ((PMF.uniformOfFintype (BitString 2)) x).toReal *
        (if P x = 1 then (1 : ℝ) else 0) = (#{x : BitString 2 | P x = 1} : ℝ) / 4 := by
    have hunif (x : BitString 2) : ((PMF.uniformOfFintype (BitString 2)) x).toReal = 1 / 4 := by
      simp [PMF.uniformOfFintype_apply]
    simp_rw [hunif, ← Finset.mul_sum, Finset.sum_boole, div_eq_inv_mul]
    norm_num
  rw [hsum, hcard_eq]
  have hcardR : (4 : ℝ) ≤ 2 * (#{x : BitString 2 | P x ≠ 0} : ℝ) := by exact_mod_cast hcard
  linarith

example :
    (#{ω : Fin 2 → Bool | 0 < iterState (fun (n : ℕ) (b : Bool) => if b then n - 1 else n) 1 ω} :
      ℝ) / (Fintype.card Bool : ℝ) ^ 2 ≤ (1 - (1 / 2 : ℝ) * (1 - 1 / 2)) ^ 2 * (2 : ℝ) ^ 1 := by
  have h := prob_pos_iterState_le (S := ℕ) (Ω := Bool) (fun n => n)
    (fun n b => if b then n - 1 else n) (p := 1 / 2) (C := 2)
    (by norm_num) (by norm_num)
    (fun n b => by cases b <;> simp)
    (fun n hn => by
      have hfilt : (univ.filter fun b : Bool => (if b then n - 1 else n) < n) = {true} := by
        ext b; cases b <;> simp [hn]
      rw [hfilt, card_singleton, Fintype.card_bool]
      norm_num)
    2 1
  exact h

example :
    (1 - (1 - ((1 - (0 : ℝ)) / 2) * (1 - 1 / 2)) ^ 2 * (2 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 1 ≤
      (#{p : (Fin 2 → BitString 2) × BitString 2 |
        bitVal (ZMod 2) (linearCombGen (id : BitString 2 → BitString 2) p 0) = 1} : ℝ) /
        ((Fintype.card (BitString 2) : ℝ) ^ 2 * 2 ^ 2) := by
  have hg : IsSmallBias 0 ((PMF.uniformOfFintype (BitString 2)).map id) := by
    intro S hS
    rw [PMF.map_id, bias_uniformOfFintype, ite_eq_right hS.ne_empty, abs_zero]
  have hne : (fun x : BitString 2 => bitVal (ZMod 2) (x 0)) ≠ 0 := by
    intro h0
    have h := congrFun h0 ![true, false]
    simp only [Pi.zero_apply, Matrix.cons_val_zero, bitVal] at h
    exact one_ne_zero h
  exact linearCombGen_density_ge (id : BitString 2 → BitString 2) (ε := 0) (C := 2) (k := 2)
    (P := fun x => bitVal (ZMod 2) (x 0)) le_rfl (by norm_num) hg
    (bitVal_mem_lowDegree 0) hne

/-- Concrete compressing HSG witness at `n = 256, d = 1, t = 1`: `f2HSGSeedLen 256 1 1 = 147 < 256`,
and `f2LowDegreeHSG 256 1 1 : BitString 147 → BitString 256` achieves density `≥ 1 / 4` (and hence
hits a concrete point) on the explicit polynomial `x ↦ x 0`. -/
example :
    f2HSGSeedLen 256 1 1 = 147 ∧ f2HSGSeedLen 256 1 1 < 256 ∧
      (1 / 4 : ℝ) ≤
        (#{s : BitString (f2HSGSeedLen 256 1 1) |
            bitVal (ZMod 2) (f2LowDegreeHSG 256 1 1 s 0) = 1} : ℝ) /
          2 ^ f2HSGSeedLen 256 1 1 ∧
      ∃ s : BitString (f2HSGSeedLen 256 1 1),
        bitVal (ZMod 2) (f2LowDegreeHSG 256 1 1 s 0) = 1 := by
  have hseed : f2HSGSeedLen 256 1 1 = 147 := by decide
  refine ⟨hseed, by omega, ?_⟩
  have hne : (fun x : BitString 256 => bitVal (ZMod 2) (x 0)) ≠ 0 := by
    intro h0
    have h := congrFun h0 (fun _ => true)
    simp only [Pi.zero_apply, bitVal] at h
    exact one_ne_zero h
  have hdens := f2LowDegreeHSG_density_ge 256 1 1 (bitVal_mem_lowDegree 0) hne
  have hhit := exists_f2_lowDegree_hitting_point (n := 256) (d := 1) (t := 1)
    (P := fun x => bitVal (ZMod 2) (x 0)) le_rfl hdens
  exact ⟨(show (1 / 4 : ℝ) = (1 - (1 / 2 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 1 by norm_num).trans_le hdens,
    hhit⟩

end CslibFrontierTests.Probability.Fooling.LowDegreeHSG.F2HSG

/-!
# Tests for `CslibFrontier.Probability.Fooling.LowDegreeHSG.LargeFieldHSG`

Concrete checks on `largeFieldExtDeg`, `largeFieldStepBlock`, `largeFieldNumDirs`,
`largeFieldSeedExp`, `largeFieldLinearGen`, `exists_largeField_density_le`,
`largeFieldLinearGen_density_ge`, `isHittingSet_image_largeFieldLinearGen`,
`largeFieldLowDegreeHSG`, `largeFieldLowDegreeHSG_density_ge`,
`largeFieldLowDegreeHittingSet`, `card_largeFieldLowDegreeHittingSet_le`,
`isHittingSet_largeFieldLowDegreeHittingSet`, and `exists_n_largeField_beats_pow`.
-/

namespace CslibFrontierTests.Probability.Fooling.LowDegreeHSG.LargeFieldHSG

open Finset MvPolynomial Cslib.Circuits.Arithmetic

example : largeFieldExtDeg 5 2 = 1 := by decide

example : largeFieldExtDeg 3 2 = 2 := by decide

example : largeFieldStepBlock 5 1 = 6 := rfl

example : largeFieldNumDirs 5 1 1 = 12 := rfl

example : largeFieldSeedExp 5 2 1 1 = 36 := by decide

example :
    largeFieldLinearGen (F := ZMod 5) (K := ZMod 5) (n := 2) (k := 1)
      (LinearMap.id : ZMod 5 →ₗ[ZMod 5] ZMod 5) (![(2, 3)], ![4]) = ![2, 4] := by
  ext i
  fin_cases i <;> decide

example :
    ∃ P : MvPolynomial (Fin 2) (ZMod 3), P.totalDegree ≤ 1 ∧ P ≠ 0 ∧
      (∑ x : Fin 2 → ZMod 3,
          if MvPolynomial.eval x P ≠ 0 then ((PMF.pure (0 : Fin 2 → ZMod 3)) x).toReal else 0) ≤
        2 / 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P, hdeg, hne, hle⟩ := exists_largeField_density_le (F := ZMod 3) (n := 2) (d := 1)
    (by decide) (by rw [ZMod.card]; decide) (PMF.pure 0)
  refine ⟨P, hdeg, hne, hle.trans_eq ?_⟩
  rw [ZMod.card]
  norm_num

example :
    (2 / 5 : ℝ) ≤
      (#{p : (Fin (largeFieldNumDirs (Fintype.card (ZMod 5)) 1 1) → ZMod 5 × ZMod 5) ×
            (Fin (largeFieldNumDirs (Fintype.card (ZMod 5)) 1 1) → ZMod 5) |
          MvPolynomial.eval
            (largeFieldLinearGen (LinearMap.id : ZMod 5 →ₗ[ZMod 5] ZMod 5) p)
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)) ≠ 0} : ℝ) /
        ((Fintype.card (ZMod 5 × ZMod 5) : ℝ) ^ largeFieldNumDirs (Fintype.card (ZMod 5)) 1 1 *
          (Fintype.card (ZMod 5) : ℝ) ^ largeFieldNumDirs (Fintype.card (ZMod 5)) 1 1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hτ : (LinearMap.id : ZMod 5 →ₗ[ZMod 5] ZMod 5) ≠ 0 := fun h =>
    one_ne_zero (congrArg (fun f : ZMod 5 →ₗ[ZMod 5] ZMod 5 => f 1) h)
  have h := largeFieldLinearGen_density_ge (F := ZMod 5) (K := ZMod 5) (n := 2) (d := 1) (t := 1) hτ
    (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide)
    (MvPolynomial.totalDegree_X (0 : Fin 2)).le (MvPolynomial.X_ne_zero 0)
  refine le_trans ?_ h
  rw [ZMod.card]
  norm_num

/-- Direct witness on the named generator `largeFieldLowDegreeHSG` (no existential erasure) at
`q = 5, n = 2, d = 1, t = 1`, verifying exact density `(1 - 1 / 2) * (1 - 1 / 5) = 2 / 5` and
exhibiting the `1 / (1 - d / q)` block-length growth (`largeFieldStepBlock 5 1 = 6` vs
`largeFieldStepBlock 5 4 = 21`). -/
example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    largeFieldStepBlock 5 4 = 21 ∧
    ∀ P : MvPolynomial (Fin 2) (ZMod 5), P.totalDegree ≤ 1 → P ≠ 0 →
      (2 / 5 : ℝ) ≤
        (#{s : Fin (largeFieldSeedExp (Fintype.card (ZMod 5)) 2 1 1) → ZMod 5 |
            MvPolynomial.eval (largeFieldLowDegreeHSG (ZMod 5) 2 1 1 s) P ≠ 0} : ℝ) /
          (Fintype.card (ZMod 5) : ℝ) ^ largeFieldSeedExp (Fintype.card (ZMod 5)) 2 1 1 := by
  intro _
  refine ⟨by decide, fun P hP hP0 => le_trans ?_
    (largeFieldLowDegreeHSG_density_ge (ZMod 5) 2 1 1 (by rw [ZMod.card]; decide) hP hP0)⟩
  rw [ZMod.card]
  norm_num

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    (largeFieldLowDegreeHittingSet (ZMod 5) 2 1).card ≤ 5 ^ 36 ∧
    IsHittingSet (largeFieldLowDegreeHittingSet (ZMod 5) 2 1)
      {P : MvPolynomial (Fin 2) (ZMod 5) | P.totalDegree ≤ 1} ∧
    ∃ x ∈ largeFieldLowDegreeHittingSet (ZMod 5) 2 1,
      MvPolynomial.eval x (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)) ≠ 0 := by
  intro _
  have hcard := card_largeFieldLowDegreeHittingSet_le (ZMod 5) 2 1
  have hhit := isHittingSet_largeFieldLowDegreeHittingSet (ZMod 5) 2 1 (by rw [ZMod.card]; decide)
  have hcard' : (largeFieldLowDegreeHittingSet (ZMod 5) 2 1).card ≤ 5 ^ 36 := by
    rw [ZMod.card] at hcard
    exact hcard.trans (by decide)
  exact ⟨hcard', hhit, hhit (MvPolynomial.X 0) (MvPolynomial.totalDegree_X 0).le
    (MvPolynomial.X_ne_zero 0)⟩

/-- Concrete compressing hitting-set witness at `q = 5, n = 253, d = 1, t = 1`:
`largeFieldSeedExp 5 253 1 1 = 108 < 253` and `5 ^ 108 < 2 ^ 253`, certifying directly on
`largeFieldLowDegreeHittingSet (ZMod 5) 253 1` that its cardinality is strictly below `2 ^ 253`
and that it hits `X 0`, alongside the asymptotic dominance theorem `exists_n_largeField_beats_pow`.
-/
example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    largeFieldSeedExp 5 253 1 1 = 108 ∧
      largeFieldSeedExp 5 253 1 1 < 253 ∧
      5 ^ largeFieldSeedExp 5 253 1 1 < 2 ^ 253 ∧
      (largeFieldLowDegreeHittingSet (ZMod 5) 253 1).card < 2 ^ 253 ∧
      IsHittingSet (largeFieldLowDegreeHittingSet (ZMod 5) 253 1)
        {P : MvPolynomial (Fin 253) (ZMod 5) | P.totalDegree ≤ 1} ∧
      (∃ x ∈ largeFieldLowDegreeHittingSet (ZMod 5) 253 1, MvPolynomial.eval x
        (MvPolynomial.X (0 : Fin 253) : MvPolynomial (Fin 253) (ZMod 5)) ≠ 0) ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        largeFieldSeedExp 5 n 1 1 < n ∧ 5 ^ largeFieldSeedExp 5 n 1 1 < 2 ^ n) := by
  intro _
  have hseed : largeFieldSeedExp 5 253 1 1 = 108 := by decide
  have hpow : 5 ^ 108 < 2 ^ 253 := by
    calc 5 ^ 108 = (5 ^ 3) ^ 36 := by rw [← pow_mul]
      _ < (2 ^ 7) ^ 36 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 252 := by rw [← pow_mul]
      _ < 2 ^ 253 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hcard := card_largeFieldLowDegreeHittingSet_le (ZMod 5) 253 1
  have hhit := isHittingSet_largeFieldLowDegreeHittingSet (ZMod 5) 253 1 (by rw [ZMod.card]; decide)
  rw [ZMod.card, hseed] at hcard
  exact ⟨hseed, by omega, hseed ▸ hpow, hcard.trans_lt hpow, hhit,
    hhit (MvPolynomial.X 0) (MvPolynomial.totalDegree_X 0).le (MvPolynomial.X_ne_zero 0),
    exists_n_largeField_beats_pow (q := 5) (d := 1) (t := 1) (B := 2)
      (by decide) (by decide) (by decide)⟩

/-- Positive witness on a nontrivial proper field extension `K ≠ F` (`F = ZMod 3`,
`K = GaloisField 3 2`, `e = 2`, `|K| = 9`, `n = 2`, `2 * n = 4 > 3 = |F|`, `d = 1`): exercises
both `largeFieldLinearGen_density_ge` (density `≥ 1 / 3` at `t = 1`) and the direct hitting-set
theorem `isHittingSet_image_largeFieldLinearGen` on `X 0 - X 1`, alongside the `t = 0` boundary
where `(1 - (1 / 2) ^ 0) * (1 - 1 / 3) = 0`. -/
example :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
    let b := Module.finBasis (ZMod 3) (GaloisField 3 2)
    let τ : GaloisField 3 2 →ₗ[ZMod 3] ZMod 3 :=
      b.coord ⟨0, by rw [GaloisField.finrank 3 (by decide)]; decide⟩
    let P : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 0 - MvPolynomial.X 1
    Fintype.card (ZMod 3) < 2 * 2 ∧
      2 * 2 ≤ Fintype.card (GaloisField 3 2) ∧
      (1 / 3 : ℝ) ≤
        (#{p : (Fin (largeFieldNumDirs (Fintype.card (ZMod 3)) 1 1) →
              GaloisField 3 2 × GaloisField 3 2) ×
            (Fin (largeFieldNumDirs (Fintype.card (ZMod 3)) 1 1) → ZMod 3) |
          MvPolynomial.eval (largeFieldLinearGen τ p) P ≠ 0} : ℝ) /
          ((Fintype.card (GaloisField 3 2 × GaloisField 3 2) : ℝ) ^
              largeFieldNumDirs (Fintype.card (ZMod 3)) 1 1 *
            (Fintype.card (ZMod 3) : ℝ) ^ largeFieldNumDirs (Fintype.card (ZMod 3)) 1 1) ∧
      IsHittingSet
        (univ.image
          (largeFieldLinearGen (n := 2) (k := largeFieldNumDirs (Fintype.card (ZMod 3)) 1 1) τ))
        {Q : MvPolynomial (Fin 2) (ZMod 3) | Q.totalDegree ≤ 1} ∧
      (∃ x ∈ univ.image
          (largeFieldLinearGen (n := 2) (k := largeFieldNumDirs (Fintype.card (ZMod 3)) 1 1) τ),
        MvPolynomial.eval x P ≠ 0) ∧
      (1 - (1 / 2 : ℝ) ^ 0) * (1 - (1 : ℝ) / Fintype.card (ZMod 3)) = 0 ∧
      (0 : ℝ) ≤
        (#{p : (Fin (largeFieldNumDirs (Fintype.card (ZMod 3)) 1 0) →
              GaloisField 3 2 × GaloisField 3 2) ×
            (Fin (largeFieldNumDirs (Fintype.card (ZMod 3)) 1 0) → ZMod 3) |
          MvPolynomial.eval (largeFieldLinearGen τ p) P ≠ 0} : ℝ) /
          ((Fintype.card (GaloisField 3 2 × GaloisField 3 2) : ℝ) ^
              largeFieldNumDirs (Fintype.card (ZMod 3)) 1 0 *
            (Fintype.card (ZMod 3) : ℝ) ^ largeFieldNumDirs (Fintype.card (ZMod 3)) 1 0) := by
  intro _ _ b τ P
  have hK : Fintype.card (GaloisField 3 2) = 9 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by decide)]
    norm_num
  have hτ : τ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : GaloisField 3 2 →ₗ[ZMod 3] ZMod 3 =>
      f (b ⟨0, by rw [GaloisField.finrank 3 (by decide)]; decide⟩)) h0
    simp only [τ, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      LinearMap.zero_apply, one_ne_zero] at h1
  have hPdeg : P.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X (0 : Fin 2)).le
    · exact (MvPolynomial.totalDegree_X (1 : Fin 2)).le
  have hPne : P ≠ 0 := fun h0 => by
    have hev := congrArg (MvPolynomial.eval ![1, 0]) h0
    simp only [P, map_sub, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, map_zero, one_ne_zero] at hev
  have hdq : 1 < Fintype.card (ZMod 3) := by rw [ZMod.card]; decide
  have hK_ge : 2 * 2 ≤ Fintype.card (GaloisField 3 2) := by omega
  have hdens1 := largeFieldLinearGen_density_ge (t := 1) hτ hK_ge hdq hPdeg hPne
  have hdens0 := largeFieldLinearGen_density_ge (t := 0) hτ hK_ge hdq hPdeg hPne
  have hhit := isHittingSet_image_largeFieldLinearGen hτ hK_ge hdq
  have ht0 : (1 - (1 / 2 : ℝ) ^ 0) * (1 - (1 : ℝ) / Fintype.card (ZMod 3)) = 0 := by norm_num
  refine ⟨by rw [ZMod.card]; decide, hK_ge, ?_, hhit, hhit P hPdeg hPne, ht0,
    le_trans (by norm_num) hdens0⟩
  refine le_trans ?_ hdens1
  rw [ZMod.card]
  norm_num

end CslibFrontierTests.Probability.Fooling.LowDegreeHSG.LargeFieldHSG
