/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Quantum.KitaevRandomBase
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Repeated order finding with a random base

One run of order finding with a random base finds a divisor of `N` other than `1` and `N` with
probability at least `p = (1 - 4 m exp (-K / 800)) / (6 n)`
(`Cslib.Quantum.exists_kitaevRandomBase_factor`). The repeated codes
(`Cslib.Quantum.repeatCodes`) run `k` copies of a circuit side by side on disjoint blocks of
qubits. Copies on disjoint blocks act independently, so when every block starts on the same input,
some copy succeeds with probability `1 - (1 - p) ^ k`
(`Cslib.Quantum.measureProb_run_flatMap_mapWires_exists`), and `k = O(n)` copies of the run make
this a constant (`Cslib.Quantum.exists_kitaevRepeat_factor`).

**Scope.** Step 5d of the Shor plan (issue 20506), second part. Selecting the factor of a
successful copy, deciding prime powers classically, preparing the blocks' inputs and the uniform
family are the remaining steps.

## Main definitions

* `Cslib.Quantum.repeatCodes`: `k` copies of phase-gate codes on consecutive blocks.

## Main results

* `Cslib.Quantum.exists_kitaevRepeat_factor`: `k` copies of order finding with a random base,
  each started on `N`, find a divisor of `N` other than `1` and `N` in some copy with probability
  at least `1 - (1 - p) ^ k`.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §5
-/

public section

namespace Cslib.Quantum

open Finset Real Cslib.BitString Turing.MultiTapeTM

/-- `k` copies of the phase-gate codes `gs` for `W` qubits, the copy `j` on the qubits
`o + j W, …, o + j W + W - 1`. -/
@[expose] def repeatCodes (W o k : ℕ) (gs : List PhaseGateCode) : List PhaseGateCode :=
  (List.range k).flatMap fun j => gs.map (PhaseGateCode.relabel (· + (o + j * W)))

/-- The block `j` of `W` qubits from `o + j W` on, inside `M ≥ o + k W` qubits. -/
private def repeatEmb {W o k M : ℕ} (hM : o + k * W ≤ M) (j : Fin k) : Fin W ↪ Fin M :=
  blockEmb (o + j * W) (by nlinarith [j.isLt])

private theorem ofPhaseCodes_repeatCodes {W o k M : ℕ} (hM : o + k * W ≤ M)
    {gs : List PhaseGateCode} (hgs : ∀ c ∈ gs, c.WellFormed W) :
    Circuit.ofPhaseCodes M (repeatCodes W o k gs) =
      (List.finRange k).flatMap fun j => (Circuit.ofPhaseCodes W gs).mapWires (repeatEmb hM j) := by
  rw [repeatCodes, ← List.map_coe_finRange_eq_range, List.flatMap_map, Circuit.ofPhaseCodes,
    List.filterMap_flatMap]
  exact List.flatMap_congr fun j _ =>
    Circuit.ofPhaseCodes_map_relabel (repeatEmb hM j) _ (fun _ => rfl) hgs

/-- **Repeated order finding with a random base.** Take the uniform classical circuits `C` of
`Cslib.Quantum.exists_kitaevRandomBase_factor`, and `N > 1` that is not a prime power, with
`N < 2 ^ n` and `2 n ≤ m + 2`. Place `k` copies of one run, each on `W + n` qubits, on the
consecutive blocks from qubit `o` on, and start every block on `|0…0⟩|N⟩|0…0⟩|1⟩` and `n` zero
qubits. Then with probability at least `1 - (1 - p) ^ k`, `p = (1 - 4 m exp (-K / 800)) / (6 n)`,
some copy `j < k` finds a divisor of `N` other than `1` and `N`: `gcd (x_j, N)` or
`orderFactor N x_j (phaseDecodeBits m K bits_j)`, for the base `x_j` and the control bits
`bits_j` measured in block `j`. -/
theorem exists_kitaevRepeat_factor :
    ∃ (w : ℕ × List ℕ → ℕ) (C : ℕ × List ℕ → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w (encProd encUnary (encList encNat)) encUnary ∧
      ComputableInPolyTime C (encProd encUnary (encList encNat)) (encList encGateCode) ∧
      (∀ n es, 2 * (es.length + 3 * n) ≤ w (n, es)) ∧
      (∀ n es, (C (n, es)).length ≤
        6 * p.eval (encProd encUnary (encList encNat) (n, es)).length + 5 * (es.length + 3 * n)) ∧
      (∀ a, GateCode.IsClassical (w a) (C a)) ∧
      ∀ (n m K W : ℕ), w (n, kitaevExps m K) ≤ W → 2 * n ≤ m + 2 →
        ∀ N : ℕ, 1 < N → ¬ IsPrimePow N → N < 2 ^ n →
        ∀ (k o M : ℕ), o + k * (W + n) ≤ M → ∀ X : Fin M → Bool,
        (∀ j < k, ∀ i < W + n, readBit X (o + j * (W + n) + i) =
          readBit (inputState (W + n) (List.replicate (m * 2 * K) false ++ lowBits n N ++
            lowBits n 0 ++ lowBits n 1)) i) →
        1 - (1 - 1 / (6 * n) * (1 - 4 * m * exp (-(K : ℝ) / 800))) ^ k ≤
          measureProb
            (Circuit.run (Circuit.ofPhaseCodes M (repeatCodes (W + n) o k
              ((randomBaseCodes W (m * 2 * K + n) n).map (fun g => ⟨false, g⟩) ++
                kitaevCodes (m * 2 * K) (kitaevMask m K) (C (n, kitaevExps m K))))) X)
            (univ.filter fun Y => ∃ j < k,
              Nat.gcd (lsbValue (List.ofFn fun i : Fin n =>
                readBit Y (o + j * (W + n) + (W + i)))) N ∈ N.properDivisors.erase 1 ∨
              orderFactor N (lsbValue (List.ofFn fun i : Fin n =>
                  readBit Y (o + j * (W + n) + (W + i))))
                (phaseDecodeBits m K (List.ofFn fun i : Fin (m * 2 * K) =>
                  readBit Y (o + j * (W + n) + i))) ∈ N.properDivisors.erase 1) := by
  obtain ⟨w, C, p, hw, hC, hwle, hlen, hcl, hrun⟩ := exists_kitaevRandomBase_factor
  refine ⟨w, C, p, hw, hC, hwle, hlen, hcl, fun n m K W hW hmn N hN hpp hNn k o M hM X hX => ?_⟩
  set t := m * 2 * K
  have hWw : 2 * (t + 3 * n) ≤ W := by simpa [kitaevExps, t] using (hwle n _).trans hW
  set gs := (randomBaseCodes W (t + n) n).map (fun g => ⟨false, g⟩) ++
    kitaevCodes t (kitaevMask m K) (C (n, kitaevExps m K))
  have hgs : ∀ c ∈ gs, c.WellFormed (W + n) := wellFormed_randomBase_kitaevCodes (by omega) _
    fun g hg => (hcl _ g hg).2.mono hW
  set z := inputState (W + n) (List.replicate t false ++ lowBits n N ++ lowBits n 0 ++ lowBits n 1)
  set S : Finset (Fin (W + n) → Bool) := univ.filter fun Y =>
    Nat.gcd (lsbValue (List.ofFn fun i : Fin n => readBit Y (W + i))) N ∈
      N.properDivisors.erase 1 ∨
    orderFactor N (lsbValue (List.ofFn fun i : Fin n => readBit Y (W + i)))
      (phaseDecodeBits m K (List.ofFn fun i : Fin t => readBit Y i)) ∈ N.properDivisors.erase 1
  -- reading block `j`
  have hread (Y : Fin M → Bool) (j : Fin k) (i : ℕ) (hi : i < W + n) :
      readBit (Y ∘ repeatEmb hM j) i = readBit Y (o + j * (W + n) + i) := by
    rw [readBit_of_lt _ hi, readBit_of_lt _ (by nlinarith [j.isLt])]
    exact congrArg Y (Fin.ext (by simp [repeatEmb, Nat.add_comm]))
  have hev : (univ.filter fun Y : Fin M → Bool => ∃ j < k,
      Nat.gcd (lsbValue (List.ofFn fun i : Fin n =>
        readBit Y (o + j * (W + n) + (W + i)))) N ∈ N.properDivisors.erase 1 ∨
      orderFactor N (lsbValue (List.ofFn fun i : Fin n => readBit Y (o + j * (W + n) + (W + i))))
        (phaseDecodeBits m K (List.ofFn fun i : Fin t => readBit Y (o + j * (W + n) + i))) ∈
        N.properDivisors.erase 1) = univ.filter fun Y => ∃ j, Y ∘ repeatEmb hM j ∈ S := by
    have hA (Y : Fin M → Bool) (j : Fin k) :
        (List.ofFn fun i : Fin n => readBit (Y ∘ repeatEmb hM j) (W + i)) =
          List.ofFn fun i : Fin n => readBit Y (o + j * (W + n) + (W + i)) :=
      congrArg List.ofFn (funext fun i => hread Y j _ (by omega))
    have hB (Y : Fin M → Bool) (j : Fin k) :
        (List.ofFn fun i : Fin t => readBit (Y ∘ repeatEmb hM j) i) =
          List.ofFn fun i : Fin t => readBit Y (o + j * (W + n) + i) :=
      congrArg List.ofFn (funext fun i => hread Y j _ (by omega))
    refine filter_congr fun Y _ => ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, ?_⟩, fun ⟨j, h⟩ => ⟨j, j.isLt, ?_⟩⟩
    · simpa only [S, mem_filter, mem_univ, true_and, hA, hB] using h
    · simpa only [S, mem_filter, mem_univ, true_and, hA, hB] using h
  rw [hev, ofPhaseCodes_repeatCodes hM hgs, measureProb_run_flatMap_mapWires_exists _ _
    (fun j j' hjj' i i' h => hjj' ?_) X z (fun j => funext_readBit fun i => ?_) S]
  · have hq := hrun n m K W hW hmn N hN hpp hNn
    have hq1 : measureProb (Circuit.run (Circuit.ofPhaseCodes (W + n) gs) z) S ≤ 1 := by
      have := measureProb_mono (Circuit.run (Circuit.ofPhaseCodes (W + n) gs) z) (subset_univ S)
      rwa [measureProb_univ, Circuit.norm_run, one_pow] at this
    exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hq1) (by linarith) k) 1
  · have h' : i + (o + j * (W + n)) = i' + (o + j' * (W + n)) := congrArg Fin.val h
    exact Fin.ext (Nat.mul_add_inj_right i.isLt i'.isLt (by linarith)).1
  · by_cases hi : i < W + n
    · rw [hread X j i hi, hX j j.isLt i hi]
    · rw [readBit_of_le _ (not_lt.mp hi), readBit_of_le _ (not_lt.mp hi)]

end Cslib.Quantum
