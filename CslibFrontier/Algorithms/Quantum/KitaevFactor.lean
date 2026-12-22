/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Quantum.OrderRecovery
public import CslibFrontier.Algorithms.Quantum.PhaseDecoderBits
import CslibFrontier.Algorithms.Quantum.KitaevRegister

/-!
# A factor from Kitaev's order-finding circuit

The quantum part and the classical part of Shor's algorithm for one base `x`. The circuits of
`Cslib.Quantum.exists_kitaevRegOrderFinding_phaseDecode` give, with probability at least
`φ(r) / r · (1 - 4 m exp (-K / 800))`, control qubits whose decoded phase is within `2^-(m + 2)` of
`s / r` for some `s` coprime to the order `r` of `x`. On the bits of the control qubits the decoder
is the polynomial-time `Cslib.Quantum.phaseDecodeBits`
(`Cslib.Quantum.phaseDecode_kitaevLayout_eq`), and from its output the polynomial-time
`Cslib.Quantum.orderFactor` returns a proper divisor of `N` other than `1` whenever `r` is even,
`x ^ (r / 2) ≠ -1` and `2 n ≤ m + 2` (`Cslib.Quantum.orderFactor_proper`). Together
(`Cslib.Quantum.exists_kitaevRegOrderFinding_factor`): measuring the circuit and post-processing
yields such a divisor with probability at least `φ(r) / r · (1 - 4 m exp (-K / 800))`.

**Scope.** This is step 5c of the Shor plan (issue 20506). The base `x` is fixed and good, and the
instance sits after the control qubits. Drawing `x` at random, amplification, and moving the
instance to the start of the register are separate steps.

## Main results

* `Cslib.Quantum.exists_kitaevRegOrderFinding_factor`: order finding followed by the classical
  post-processing yields a factor.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §5
* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
-/

public section

namespace Cslib.Quantum

open Finset Real Cslib.BitString Turing.MultiTapeTM

/-- **A factor from order finding.** There are uniform classical circuits `C (n, es)`, built from a
width `n` and exponents `es` alone, such that the following holds for `x` modulo `N > 1`, both below
`2 ^ n`, of even order `r` with `x ^ (r / 2) ≠ -1`. Measure Kitaev's circuit around
`C (n, kitaevExps m K)`, with `2 n ≤ m + 2`, started in `|0…0⟩|N⟩|x⟩|1⟩|0…0⟩`, and apply the
classical post-processing `orderFactor N x (phaseDecodeBits m K bits)` to the bits of the control
qubits. The output is a proper divisor of `N` other than `1` with probability at least
`φ(r) / r · (1 - 4 m exp (-K / 800))`. The width `n` is given in unary and the exponents `es` in
binary. If `x` is not a unit modulo `N` its order is `r = 0`, and the bound is `0 / 0 = 0`. -/
theorem exists_kitaevRegOrderFinding_factor :
    ∃ (w : ℕ × List ℕ → ℕ) (C : ℕ × List ℕ → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w (encProd encUnary (encList encNat)) encUnary ∧
      ComputableInPolyTime C (encProd encUnary (encList encNat)) (encList encGateCode) ∧
      (∀ n es, 2 * (es.length + 3 * n) ≤ w (n, es)) ∧
      (∀ n es, (C (n, es)).length ≤
        6 * p.eval (encProd encUnary (encList encNat) (n, es)).length + 5 * (es.length + 3 * n)) ∧
      (∀ a, GateCode.IsClassical (w a) (C a)) ∧
      ∀ (n m K W : ℕ), w (n, kitaevExps m K) ≤ W → 2 * n ≤ m + 2 →
        ∀ (N x : ℕ), 1 < N → N < 2 ^ n → x < 2 ^ n →
        ∀ r : ℕ, orderOf (x : ZMod N) = r → Even r → (x : ZMod N) ^ (r / 2) ≠ -1 →
        (Nat.totient r / r : ℝ) * (1 - 4 * m * exp (-(K : ℝ) / 800)) ≤
          measureProb
            (Circuit.run (Circuit.ofPhaseCodes W
              (kitaevCodes (m * 2 * K) (kitaevMask m K) (C (n, kitaevExps m K))))
              (inputState W (List.replicate (m * 2 * K) false ++ lowBits n N ++ lowBits n x ++
                lowBits n 1)))
            (univ.filter fun X =>
              orderFactor N x (phaseDecodeBits m K (List.ofFn fun j : Fin (m * 2 * K) =>
                readBit X j)) ∈ N.properDivisors.erase 1) := by
  obtain ⟨w, C, p, hw, hC, hwle, hlen, hcl, hrun⟩ := exists_kitaevRegOrderFinding_phaseDecode
  refine ⟨w, C, p, hw, hC, hwle, hlen, hcl, fun n m K W hW hmn N x hN hNn hxn r hr he hne => ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp only [Nat.totient_zero, CharP.cast_eq_zero, div_zero, zero_mul]
    exact measureProb_nonneg _ _
  have : NeZero r := ⟨hr0.ne'⟩
  have hclog : 2 * Nat.clog 2 N ≤ m + 2 := by
    have := Nat.clog_le_of_le_pow (b := 2) hNn.le
    omega
  have hm : 0 < m := by
    have : 1 < n := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (show 2 ^ 1 < 2 ^ n by omega)
    omega
  refine (hrun n m K W hW hm N x hN hNn hxn r hr).trans (measureProb_mono _ fun X hX => ?_)
  simp only [mem_filter, mem_univ, true_and] at hX ⊢
  obtain ⟨s, hs, hcop, hclose⟩ := hX
  rw [phaseDecode_kitaevLayout_eq (fun j : Fin (m * 2 * K) => readBit X j)] at hclose
  obtain ⟨h1, hlt, hdvd⟩ := orderFactor_proper hN hr he hne hs hcop (hclose.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hclog)))
  exact Finset.mem_erase.mpr ⟨h1.ne', Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩⟩

end Cslib.Quantum

end
