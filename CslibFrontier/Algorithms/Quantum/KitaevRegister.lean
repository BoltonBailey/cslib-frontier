/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Quantum.KitaevOrderFinding
import CslibFrontier.Computability.Circuit.Quantum.RegisterModExp

/-!
# Order finding with the modulus in the register

`Cslib.Quantum.exists_kitaevOrderFinding_phaseDecode` builds its circuits from `N` and `x`. Here
the circuits are built from a width `n` and the test counts `m` and `K` alone, with `N` and `x`
in the register: Kitaev's circuit around the controlled modular exponentiation of
`Cslib.Quantum.exists_powModRegFamily`, started in `|0…0⟩|N⟩|x⟩|1⟩|0…0⟩`. For `N > 1` and `x`
of positive order `r` modulo `N`, both below `2 ^ n`, the decoded control qubits are within
`2^-(m + 2)` of `s / r` for some `s < r` coprime to `r` with probability at least
`φ(r) / r · (1 - 4 m exp (-K / 800))` (`Cslib.Quantum.exists_kitaevRegOrderFinding_phaseDecode`).

The registers `N`, `x` and the value together hold `2^{2n} (x^k mod N) + 2^n x + N`, an orbit of
period `r` in `k`, so `Cslib.Quantum.measureProb_kitaevCodes` applies with the whole block as
its target register.

**Scope.** This is step 5b of the Shor plan (issue 20506). Moving the instance from the start of
the register, where a uniform family receives its input, and the classical post-processing are
separate steps.

## Main results

* `Cslib.Quantum.exists_kitaevRegOrderFinding_phaseDecode`: order finding with uniform circuits
  that depend only on the sizes.

## References

* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
-/

public section

namespace Cslib.Quantum

open Finset Real Cslib.BitString Turing.MultiTapeTM

/-- The distance of `x` to the nearest integer: the norm of `x` on the unit circle. -/
local notation "‖" x "‖ₒ" => ‖((x : ℝ) : UnitAddCircle)‖

/-- The low bits of `2^a v + u` are those of `u` followed by those of `v`. -/
private theorem lowBits_two_pow_mul_add (a b u v : ℕ) (hu : u < 2 ^ a) :
    lowBits (a + b) (2 ^ a * v + u) = lowBits a u ++ lowBits b v := by
  simp only [lowBits, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [Nat.testBit_two_pow_mul_add _ hu, ite_eq_left_iff.2 fun h => absurd (List.mem_range.1 hi) h]
  · refine List.map_congr_left fun j _ => ?_
    simp [Nat.testBit_two_pow_mul_add _ hu]

/-- **Order finding with the modulus in the register, phase-decoding step.** There are uniform
classical circuits `C (n, es)`, built from a width `n` (in unary) and exponents `es` (in binary)
alone, such that for `N > 1` and `x` of positive order `r` modulo `N`, both below `2 ^ n`,
measuring Kitaev's circuit around them with `K` repetitions of each test at each level `ℓ < m`,
started in `|0…0⟩|N⟩|x⟩|1⟩|0…0⟩`, and decoding the control qubits gives a phase within
`2^-(m + 2)` of `s / r` on the circle, for some `s < r` coprime to `r`, with probability at least
`φ(r) / r · (1 - 4 m exp (-K / 800))`. Recovering `r` from the phase is a separate step. -/
theorem exists_kitaevRegOrderFinding_phaseDecode :
    ∃ (w : ℕ × List ℕ → ℕ) (C : ℕ × List ℕ → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w (encProd encUnary (encList encNat)) encUnary ∧
      ComputableInPolyTime C (encProd encUnary (encList encNat)) (encList encGateCode) ∧
      (∀ n es, 2 * (es.length + 3 * n) ≤ w (n, es)) ∧
      (∀ n es, (C (n, es)).length ≤
        6 * p.eval (encProd encUnary (encList encNat) (n, es)).length + 5 * (es.length + 3 * n)) ∧
      (∀ a, GateCode.IsClassical (w a) (C a)) ∧
      ∀ (n m K W : ℕ), w (n, kitaevExps m K) ≤ W → 0 < m →
        ∀ (N x : ℕ), 1 < N → N < 2 ^ n → x < 2 ^ n →
        ∀ (r : ℕ) [NeZero r], orderOf (x : ZMod N) = r →
        (Nat.totient r / r : ℝ) * (1 - 4 * m * exp (-(K : ℝ) / 800)) ≤
          measureProb
            (Circuit.run (Circuit.ofPhaseCodes W
              (kitaevCodes (m * 2 * K) (kitaevMask m K) (C (n, kitaevExps m K))))
              (inputState W (List.replicate (m * 2 * K) false ++ lowBits n N ++ lowBits n x ++
                lowBits n 1)))
            (univ.filter fun X => ∃ s < r, Nat.Coprime s r ∧
              ‖phaseDecode (fun i k => readBit X (kitaevLayout m K (i, k))) - s / r‖ₒ ≤
                1 / 2 ^ (m + 2)) := by
  obtain ⟨w, C, p, hw, hC, hle, hlen, hcls, hket⟩ := exists_powModRegFamily
  refine ⟨w, C, p, hw, hC, hle, hlen, hcls, fun n m K W hW hm N x hN hNn hxn r _ hr => ?_⟩
  set t := m * 2 * K
  have hx : Nat.Coprime x N :=
    (ZMod.isUnit_iff_coprime x N).mp (orderOf_pos_iff.mp (by rw [hr]; exact NeZero.pos r)).isUnit
  have hlt (k : ℕ) : powMod N x k < N := by
    rw [powMod_of_ne_zero (by omega)]
    exact Nat.mod_lt _ (by omega)
  have hf0 : powMod N x 0 = 1 := by
    rw [powMod_of_ne_zero (by omega), pow_zero, Nat.mod_eq_of_lt hN]
  -- The registers `N`, `x` and the value as one number.
  let f (k : ℕ) : ℕ := 2 ^ n * (2 ^ n * powMod N x k + x) + N
  have hbits (k : ℕ) : lowBits (n + (n + n)) (f k) =
      lowBits n N ++ lowBits n x ++ lowBits n (powMod N x k) := by
    rw [lowBits_two_pow_mul_add _ _ _ _ hNn, lowBits_two_pow_mul_add _ _ _ _ hxn,
      List.append_assoc]
  have hf (k k' : ℕ) : f k = f k' ↔ k ≡ k' [MOD r] := by
    rw [← powMod_eq_powMod_iff hx hr]
    simp only [f, Nat.add_right_cancel_iff, Nat.mul_left_cancel_iff (Nat.two_pow_pos n)]
  have hfn (k : ℕ) : f k < 2 ^ (n + (n + n)) := by
    have := (hlt k).trans hNn
    simp only [f, pow_add]
    nlinarith [Nat.two_pow_pos n]
  have hWt : t + (n + (n + n)) ≤ W := by
    have := (hle n (kitaevExps m K)).trans hW
    rw [show (kitaevExps m K).length = t by simp [kitaevExps, t]] at this
    omega
  have hCb (b : Fin t → Bool) : Circuit.eval (Circuit.ofCodes W (C (n, kitaevExps m K)))
      (ket (inputState W (List.ofFn b ++ lowBits (n + (n + n)) (f 0)))) =
        ket (inputState W (List.ofFn b ++
          lowBits (n + (n + n)) (f (∑ j, if b j then kitaevExp m K j else 0)))) := by
    rw [hbits, hbits, hf0, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, hket n (kitaevExps m K) W hW N x 1 hNn hxn (by omega) (List.ofFn b)
        (by simp [kitaevExps, t]), kitaevExps, selectedSum_ofFn]
    have hcop := coprime_powMod hx (∑ j, if b j then kitaevExp m K j else 0)
    simp [mulModValue, hN, Nat.Coprime.gcd_eq_one hcop, Nat.mod_eq_of_lt (hlt _)]
  have key := measureProb_kitaevCodes (kitaevMask m K) hWt hf hfn (kitaevExp m K) hCb
  refine totient_mul_le_measureProb_kitaevLayout hm _ fun c => ?_
  have := key c
  rwa [hbits, hf0, ← List.append_assoc, ← List.append_assoc] at this

end Cslib.Quantum
