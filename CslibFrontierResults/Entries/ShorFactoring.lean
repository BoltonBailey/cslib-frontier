/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Quantum.Shor

/-!
# Collected results: Shor's factoring algorithm
-/

register_result "shor-factoring" where
  title := "Shor's theorem: factoring with bounded error by a uniform quantum circuit family"
  topic := "quantum complexity"
  sources := [
    { paper := Shor1997,
      theorem := "§5 Prime factorization (no numbered theorem): polynomial-time quantum \
        factoring with bounded error, via order finding (pp. 18–19) and Miller's reduction \
        (pp. 15–16); claim stated in the abstract",
      locator := "arXiv:quant-ph/9508027v2 (1996-01-25), §5 pp. 15–19; abstract p. 1; \
        uniformity of gate arrays §2 p. 8" }
  ]
  theorems := [
    Cslib.Quantum.exists_uniformCircuitFamily_factor
  ]
  review := .agentReviewed
  reviewNote := "Agent primary-source review on 2026-12-22 (agent review, not human review), in \
    a separate context from the author, of exists_uniformCircuitFamily_factor on branch \
    feat/shor-factoring (PR 20819) against Shor1997 arXiv:quant-ph/9508027v2 \
    (https://arxiv.org/pdf/quant-ph/9508027v2, 1996-01-25, 28 pp., SHA-256 96ba03bb…58838): \
    abstract p. 1, §2 uniformity p. 8, §4 QFT and Coppersmith approximation pp. 13–15, §5 Prime \
    factorization pp. 15–19 (no numbered theorem). Opened UniformCircuitFamily, \
    GateCode.WellFormed, Circuit.ofCodes, Circuit.run, measureProb, inputState, readBit, \
    lsbValue, ComputableInPolyTime and Nat.properDivisors. Checked the gate set and uniformity, \
    the Born-rule success probability ≥ 2/3 against Shor's per-trial bounds and O(log log r) \
    repetitions, the output (a divisor 1 < d < N on the first |x| qubits, read least \
    significant bit first), every composite N including even N and prime powers, and padded \
    inputs. #print axioms gives only propext, Classical.choice and Quot.sound. The published \
    SIAM J. Comput. 26(5) pagination and KitaevShenVyalyi2002 §13.5 (AMS GSM 47, the source of \
    the phase-estimation circuit) were not inspected."
  scope := "UniformCircuitFamily over the gate set {H, NOT, CNOT, Toffoli}, generated in \
    polynomial time from the unary input length. For every input x : List Bool with \
    lsbValue x = N composite (1 < N, N not prime), measuring the circuit's output on |x 0…0⟩ \
    gives, with probability at least 2/3, first |x| bits whose least-significant-bit-first value \
    is a divisor of N other than 1 and N. Deviations from Shor1997: a single nontrivial divisor \
    rather than a full factorization; Kitaev's phase estimation (KitaevShenVyalyi2002 §13.5) \
    with the phase gate S, compiled exactly by Aharonov's real encoding into \
    {H, NOT, CNOT, Toffoli} on one extra qubit, instead of Shor's QFT with approximated \
    rotations (no gate-approximation cost); the polynomial bound on circuit size is existential, \
    not explicit; inputs are LSB-first numerals and may carry trailing false padding; the \
    classical post-processing (continued fractions, gcd, integer roots for prime powers) runs \
    inside the circuit via Bennett's reversible simulation; repetitions are 24 n parallel \
    blocks with constant success probability 2/3. The BQP decision version and discrete \
    logarithms are not formalized here."
