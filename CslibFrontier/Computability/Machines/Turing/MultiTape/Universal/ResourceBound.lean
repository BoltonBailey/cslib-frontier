/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine

/-!
# Polynomial resource bounds for the universal simulator

The resource functions of Christian Reitwiessner's universal simulator admit explicit polynomial
bounds in the encoded description length, encoded input length, clock length, and number of
simulated steps. These estimates are shared by unary-clock polynomial-time simulation and the
time-hierarchy construction.

The generic implementation expressions are also shared by specialization and encoded-interpreter
resource accounting; both clients use the same time and workspace formulas.

## Main results

* `Turing.MultiTapeTM.Universal.runBound_mono`: the space bound grows with the number of steps.
* `Turing.MultiTapeTM.Universal.universal_bounds_le`: for `D, N, L ≤ B` and `1 ≤ J`, the time
  expression is at most `100000 * (B + 1) ^ 4 * J ^ 2` and the space bound is at most
  `200 * (B + 1) ^ 2 * J`.
* `Turing.MultiTapeTM.Universal.computableInO_universal_polynomialBound`: the plain simulator
  certificate with polynomial input-size and clock bounds.
-/

public section

namespace Turing.MultiTapeTM.Universal

/-- The resource expression used by the native universal-machine implementation before its
constant-factor machine compilation. -/
@[expose] def universalImplementationTime (i : Desc × List ℕ × ℕ) : ℕ :=
  let (description, input, clock) := i
  (clock + 1) *
      (stepBound (descLen description) (encList encUnary input).length clock +
        runBound (descLen description) (encList encUnary input).length clock +
          ((encNat clock).length + 1) ^ 2) +
    ((eIn i).length + 1) ^ 2

/-- The workspace expression used by the native universal-machine implementation before its
constant-factor machine compilation. -/
@[expose] def universalImplementationSpace (i : Desc × List ℕ × ℕ) : ℕ :=
  let (description, input, clock) := i
  runBound (descLen description) (encList encUnary input).length clock + (eIn i).length

/-- The universal simulator's space bound grows with the number of simulated steps. -/
theorem runBound_mono {D N t t' : ℕ} (h : t ≤ t') : runBound D N t ≤ runBound D N t' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  grind

/-- **The resources of the universal run.** If the encoded description, the encoded input and the
number of digits `L` of the clock have length at most `B`, the time of the universal function on
`J ≥ 1` steps is `O((B + 1) ^ 4 * J ^ 2)` and its space `O((B + 1) ^ 2 * J)`.
Here `B` includes the encoded input length, so this is not a fixed-machine quadratic-time
simulation bound when the input length varies. The buffered logarithmic-overhead simulation
requires a different tape representation. -/
theorem universal_bounds_le {D N J B L : ℕ} (hD : D ≤ B) (hN : N ≤ B) (hL : L ≤ B) (hJ : 1 ≤ J) :
    (J + 1) * (stepBound D N J + runBound D N J + (L + 1) ^ 2) ≤ 100000 * (B + 1) ^ 4 * J ^ 2 ∧
      runBound D N J ≤ 200 * (B + 1) ^ 2 * J := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hJ
  have hrun : runBound D N (j + 1) ≤ 200 * (B + 1) ^ 2 * (j + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hD
    grind
  refine ⟨?_, hrun⟩
  have hbits := length_encNat_le_self (N + 1)
  have hfirst : (2 * D + 1) * (D + 1) * (ctxBound D N (j + 1) + 1) ≤
      402 * ((B + 1) ^ 4 * (j + 1)) :=
    (Nat.mul_le_mul (Nat.mul_le_mul (show 2 * D + 1 ≤ 2 * (B + 1) by omega)
      (show D + 1 ≤ B + 1 by omega))
      (show ctxBound D N (j + 1) + 1 ≤ 201 * ((B + 1) ^ 2 * (j + 1)) by grind)).trans_eq (by grind)
  have hlookup : (N + 1) * ((encNat (N + 1)).length + 1) ^ 2 ≤ 4 * ((B + 1) ^ 4 * (j + 1)) :=
    ((Nat.mul_le_mul (show N + 1 ≤ B + 1 by omega)
      (Nat.pow_le_pow_left (show _ ≤ 2 * (B + 1) by omega) 2)).trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos B) (Nat.succ_pos j)))).trans_eq
      (by grind)
  have := Nat.pow_le_pow_left (show L + 1 ≤ B + 1 by omega) 2
  have := Nat.mul_le_mul (show j + 1 + 1 ≤ 2 * (j + 1) by omega)
    (show stepBound D N (j + 1) + runBound D N (j + 1) + (L + 1) ^ 2 ≤
      607 * ((B + 1) ^ 4 * (j + 1)) by grind [stepBound])
  grind

attribute [local irreducible] ComputableInOWithOutput eDesc in
/-- The universal function with separate polynomial dependence on encoded input size and clock:
time `O((I + 1) ^ 4 * (t + 1) ^ 2)` and space `O((I + 1) ^ 2 * (t + 1))`.
This absorbs the detailed machine resource expressions before composing simulator certificates. -/
theorem computableInO_universal_polynomialBound : ComputableInOWithOutput universal eIn eOut
    (fun i => ((eIn i).length + 1) ^ 4 * (i.2.2 + 1) ^ 2)
    (fun i => ((eIn i).length + 1) ^ 2 * (i.2.2 + 1)) := by
  refine computableInO_universal.mono 100001 (fun ⟨d, x, t⟩ => ?_) (fun ⟨d, x, t⟩ => ?_)
  all_goals
    set I := (eIn (d, x, t)).length
    have hI : I = 2 * descLen d + 1 +
        (2 * (encList encUnary x).length + 1 + (encNat t).length) := by
      simp only [I, length_encProd, descLen]
    obtain ⟨ht, hs⟩ := universal_bounds_le (D := descLen d) (N := (encList encUnary x).length)
      (L := (encNat t).length) (J := t + 1) (B := I) (by omega) (by omega) (by omega) (by omega)
    have hrun := runBound_mono (D := descLen d) (N := (encList encUnary x).length)
      (Nat.le_add_right t 1)
  · have htime := (Nat.mul_le_mul (Nat.le_add_right (t + 1) 1) (Nat.add_le_add_right
      (Nat.add_le_add (stepBound_mono le_rfl le_rfl (Nat.le_add_right t 1)) hrun) _)).trans ht
    grind
  · grind

end Turing.MultiTapeTM.Universal
