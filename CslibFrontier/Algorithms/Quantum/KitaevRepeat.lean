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
import Mathlib.Analysis.Complex.ExponentialBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

/-!
# Repeated order finding with a random base

One run of order finding with a random base finds a divisor of `N` other than `1` and `N` with
probability at least `p = (1 - 4 m exp (-K / 800)) / (6 n)`
(`Cslib.Quantum.exists_kitaevRandomBase_factor`). The repeated codes
(`Cslib.Quantum.repeatCodes`) run `k` copies of a circuit side by side on disjoint blocks of
qubits. Copies on disjoint blocks act independently, so when every block starts on the same input,
some copy succeeds with probability at least `1 - (1 - p) ^ k`
(`Cslib.Quantum.measureProb_run_flatMap_mapWires_exists`). With `K = Ω(log m)` the probability
`p` is `Ω(1 / n)`, and `k = O(n)` copies of the run make this a constant
(`Cslib.Quantum.exists_kitaevRepeat_factor`).

**Scope.** Step 5d of the Shor plan (issue 20506), second part. Shor's circuit
(`Cslib.Quantum.exists_uniformCircuitFamily_factor`) prepares the blocks' inputs and selects the
factor.

## Main definitions

* `Cslib.Quantum.repeatCodes`: `k` copies of phase-gate codes on consecutive blocks.

## Main results

* `Cslib.Quantum.wellFormed_repeatCodes`: the repeated codes are well formed.
* `Cslib.Quantum.run_repeatCodes_apply_eq_zero`: the repeated codes change only their blocks.
* `Cslib.Quantum.exists_kitaevRepeat_factor`: `k` copies of order finding with a random base,
  each started on `N`, find a divisor of `N` other than `1` and `N` in some copy with probability
  at least `1 - (1 - p) ^ k`.
* `Cslib.Quantum.two_thirds_le_kitaevRepeat_bound`: `24 n` copies make this at least `2 / 3`.
* `Cslib.Quantum.computableInPolyTime_repeatCodes`: the repeated codes are computed in
  polynomial time.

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

/-- Distinct blocks are disjoint. -/
private theorem repeatEmb_ne {W o k M : ℕ} (hM : o + k * W ≤ M) {j j' : Fin k} (hjj' : j ≠ j')
    (i i' : Fin W) : repeatEmb hM j i ≠ repeatEmb hM j' i' := fun h => hjj' <| by
  have h' : i + (o + j * W) = i' + (o + j' * W) := congrArg Fin.val h
  exact Fin.ext (Nat.mul_add_inj_right i.isLt i'.isLt (by linarith)).1

private theorem ofPhaseCodes_repeatCodes {W o k M : ℕ} (hM : o + k * W ≤ M)
    {gs : List PhaseGateCode} (hgs : ∀ c ∈ gs, c.WellFormed W) :
    Circuit.ofPhaseCodes M (repeatCodes W o k gs) =
      (List.finRange k).flatMap fun j => (Circuit.ofPhaseCodes W gs).mapWires (repeatEmb hM j) := by
  rw [repeatCodes, ← List.map_coe_finRange_eq_range, List.flatMap_map, Circuit.ofPhaseCodes,
    List.filterMap_flatMap]
  exact List.flatMap_congr fun j _ =>
    Circuit.ofPhaseCodes_map_relabel (repeatEmb hM j) _ (fun _ => rfl) hgs

/-- The repeated codes are well formed on `M ≥ o + k W` qubits when the copied codes are well
formed on `W` qubits. -/
theorem wellFormed_repeatCodes {W o k M : ℕ} (hM : o + k * W ≤ M) {gs : List PhaseGateCode}
    (hgs : ∀ c ∈ gs, c.WellFormed W) : ∀ c ∈ repeatCodes W o k gs, c.WellFormed M := by
  intro c hc
  obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
  rw [← PhaseGateCode.isSome_toPlacedGate?_iff, PhaseGateCode.toPlacedGate?_relabel
    (repeatEmb hM ⟨j, List.mem_range.mp hj⟩) _ (fun _ => rfl) (hgs c hc'), Option.isSome_map,
    PhaseGateCode.isSome_toPlacedGate?_iff]
  exact hgs c hc'

/-- **The repeated codes change only their blocks**: started on the basis state `X`, they end with
amplitude zero on every basis state `Y` that differs from `X` outside the qubits
`o, …, o + k W - 1`. -/
theorem run_repeatCodes_apply_eq_zero {W o k M : ℕ} (hM : o + k * W ≤ M)
    {gs : List PhaseGateCode} (hgs : ∀ c ∈ gs, c.WellFormed W) (X Y : Fin M → Bool) (q : Fin M)
    (hq : (q : ℕ) < o ∨ o + k * W ≤ q) (hYX : Y q ≠ X q) :
    (Circuit.run (Circuit.ofPhaseCodes M (repeatCodes W o k gs)) X).ofLp Y = 0 := by
  have hL : (List.finRange k).Pairwise fun j j' =>
      ∀ i i', repeatEmb hM j i ≠ repeatEmb hM j' i' :=
    (List.nodup_finRange k).pairwise_of_forall_ne fun j _ j' _ => repeatEmb_ne hM
  rw [Circuit.run, Circuit.eval_ket_apply, ofPhaseCodes_repeatCodes hM hgs,
    Circuit.matrix_flatMap_mapWires_indexed _ _ _ hL]
  refine ite_eq_right fun h => hYX (h q fun j _ i hi => ?_)
  have hi' : i + (o + j * W) = q := congrArg Fin.val hi
  have : (j + 1) * W ≤ k * W := Nat.mul_le_mul_right _ j.isLt
  rcases hq with hq | hq <;> nlinarith [i.isLt]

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
    (fun _ _ => repeatEmb_ne hM) X z (fun j => funext_readBit fun i => ?_) S]
  · have hq := hrun n m K W hW hmn N hN hpp hNn
    have hq1 : measureProb (Circuit.run (Circuit.ofPhaseCodes (W + n) gs) z) S ≤ 1 := by
      have := measureProb_mono (Circuit.run (Circuit.ofPhaseCodes (W + n) gs) z) (subset_univ S)
      rwa [measureProb_univ, Circuit.norm_run, one_pow] at this
    exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hq1) (by linarith) k) 1
  · by_cases hi : i < W + n
    · rw [hread X j i hi, hX j j.isLt i hi]
    · rw [readBit_of_le _ (not_lt.mp hi), readBit_of_le _ (not_lt.mp hi)]

/-- **`24 n` copies succeed with probability at least `2 / 3`**: with `m = 2 n` and
`K = 800 (n + 3)`, one copy succeeds with probability at least `1 / (12 n)`, and the bound of
`Cslib.Quantum.exists_kitaevRepeat_factor` for `k = 24 n` copies is at least `2 / 3`. -/
theorem two_thirds_le_kitaevRepeat_bound {n : ℕ} (hn : 0 < n) :
    2 / 3 ≤ 1 - (1 - 1 / (6 * (n : ℝ)) * (1 - 4 * ((2 * n : ℕ) : ℝ) *
      exp (-((800 * (n + 3) : ℕ) : ℝ) / 800))) ^ (24 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have he3 : (16 : ℝ) * n ≤ exp ((n : ℝ) + 3) := by
    rw [exp_add, show (3 : ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add]
    have h3 : (16 : ℝ) ≤ exp 1 * exp 1 * exp 1 := by nlinarith
    calc (16 : ℝ) * n ≤ (n + 1) * 16 := by linarith
      _ ≤ _ := mul_le_mul (add_one_le_exp _) h3 (by norm_num) (exp_pos _).le
  have hq : (8 : ℝ) * n * exp (-((n : ℝ) + 3)) ≤ 1 / 2 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith
  set p := 1 / (6 * (n : ℝ)) * (1 - 4 * ((2 * n : ℕ) : ℝ) *
    exp (-((800 * (n + 3) : ℕ) : ℝ) / 800))
  have hp : 1 / (12 * (n : ℝ)) ≤ p := by
    have : -((800 * (n + 3) : ℕ) : ℝ) / 800 = -((n : ℝ) + 3) := by
      push_cast
      ring
    simp only [p, this]
    push_cast
    rw [show 1 / (12 * (n : ℝ)) = 1 / (6 * n) * (1 / 2) by field_simp; norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hp1 : p ≤ 1 := by
    simp only [p]
    have : 0 ≤ exp (-((800 * (n + 3) : ℕ) : ℝ) / 800) := (exp_pos _).le
    have h6 : 1 / (6 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc _ ≤ 1 / (6 * (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left (by
            have : (0 : ℝ) ≤ 4 * ((2 * n : ℕ) : ℝ) := by positivity
            nlinarith) (by positivity)
      _ ≤ 1 := by linarith
  have h3 := Real.pow_le_one_third (δ := 1 / (12 * (n : ℝ))) (k := 24 * n) (sub_nonneg.mpr hp1)
    (by linarith) (by
      push_cast
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith)
  linarith

open Turing.MultiTapeTM in
/-- The repeated codes are computed in polynomial time. -/
theorem computableInPolyTime_repeatCodes {γ : Type} {enc : γ ↪ List Bool}
    {W o k : γ → ℕ} {gs : γ → List PhaseGateCode}
    (hW : ComputableInPolyTime W enc encUnary) (ho : ComputableInPolyTime o enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encPhaseGateCode)) :
    ComputableInPolyTime (fun a => repeatCodes (W a) (o a) (k a) (gs a)) enc
      (encList encPhaseGateCode) := by
  polytime [repeatCodes, PhaseGateCode.relabel, GateCode.relabel]

end Cslib.Quantum
