/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.ExactLengthVerifier
public import CslibFrontier.Computability.Complexity.Classes.NQuasiP

/-!
# Verifiers with quasi-polynomially long witnesses: membership in `NQuasiP`

A verifier for a language in `NQuasiP = ⋃ₖ NTIME (2 ^ (log₂ n + 1) ^ k)`
(`Cslib.Complexity.EasyWitness.QuasiPolyVerifier`) is a verifier with witnesses of an exact
computable length (`Cslib.Complexity.EasyWitness.ExactLengthVerifier`) whose witness length is at
most `2 ^ O((log |x|) ^ k)` and which runs in time `2 ^ O((log |x|) ^ k)` on witnesses of the
right length. Its language is in `NQuasiP`
(`Cslib.Complexity.EasyWitness.QuasiPolyVerifier.language_mem_NQuasiP`). This is the
quasi-polynomial analogue of `Cslib.Complexity.EasyWitness.NEVerifier` [MurrayWilliams2018].

## Main definitions

* `Cslib.Complexity.EasyWitness.QuasiPolyVerifier`: a verifier with its bounds.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPolyVerifier.language_mem_NQuasiP`: the language
  is in `NQuasiP`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
-/

open Turing Turing.MultiTapeTM

public section

namespace Cslib.Complexity.EasyWitness

/-- **A verifier for a language in `NQuasiP`.** A verifier with witnesses of an exact computable
length, with `witnessLen x < 2 ^ (log₂ |x| + 1) ^ B` for some `B` and
`time (x, y) ≤ C 2 ^ (log₂ |x| + 1) ^ k` on the witnesses `y` of length `witnessLen x`, for some `C`
and `k`. -/
structure QuasiPolyVerifier extends ExactLengthVerifier where
  /-- The witnesses are quasi-polynomially long. -/
  witnessLen_lt : ∃ B, ∀ x, witnessLen x + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) ^ B
  /-- The verifier runs in quasi-polynomial time on witnesses of the right length. -/
  time_le : ∃ C k, ∀ x y, y.length = witnessLen x →
    time (x, y) ≤ C * 2 ^ (Nat.log 2 x.length + 1) ^ k

namespace QuasiPolyVerifier

variable (V : QuasiPolyVerifier)

/-- **Guess and verify in time `2 ^ O((log n) ^ k)`**: the language of a verifier is in
`NQuasiP`. -/
theorem language_mem_NQuasiP : V.language ∈ NQuasiP encBits := by
  obtain ⟨B, hB⟩ := V.witnessLen_lt
  obtain ⟨C₂, k₂, hT⟩ := V.time_le
  obtain ⟨dC, hNTIME⟩ := V.exists_language_mem_NTIME
  refine mem_NQuasiP_iff.mpr ⟨dC + B + k₂ + 1, hNTIME _ (2 + 2 ^ dC + C₂) fun w c hc => ?_⟩
  set n := w.length with hn
  set L := Nat.log 2 n + 1 with hL
  set P := 2 ^ L ^ (dC + B + k₂ + 1) with hP
  have hL1 : 0 < L := Nat.succ_pos _
  have hk : ∀ e, e ≤ dC + B + k₂ + 1 → 2 ^ L ^ e ≤ P := fun e he =>
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hL1 he)
  have e1 : n ≤ P :=
    calc n ≤ 2 ^ L := (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
      _ = 2 ^ L ^ 1 := by rw [pow_one]
      _ ≤ P := hk 1 (by omega)
  have e2 : (n + 1) ^ dC ≤ 2 ^ dC * P :=
    (pow_succ_le_mul_two_pow_log dC n).trans
      (Nat.mul_le_mul_left _ (hk (dC + 1) (by omega)))
  have e3 : V.witnessLen w ≤ P := by
    have hBw : V.witnessLen w + 1 ≤ 2 ^ L ^ B := hB w
    have := hk B (by omega)
    omega
  have e4 : V.time (w, c) ≤ C₂ * P :=
    (hT w c hc).trans (Nat.mul_le_mul_left _ (hk k₂ (by omega)))
  change n + ((n + 1) ^ dC + V.witnessLen w) + V.time (w, c) ≤
    (2 + 2 ^ dC + C₂) * P + (2 + 2 ^ dC + C₂)
  clear_value P
  calc n + ((n + 1) ^ dC + V.witnessLen w) + V.time (w, c)
      ≤ P + (2 ^ dC * P + P) + C₂ * P := by omega
    _ = (2 + 2 ^ dC + C₂) * P := by ring
    _ ≤ _ := Nat.le_add_right _ _

end QuasiPolyVerifier

end Cslib.Complexity.EasyWitness
