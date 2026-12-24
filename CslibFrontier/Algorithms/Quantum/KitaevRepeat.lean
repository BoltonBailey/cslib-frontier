/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
public import Mathlib.Analysis.Complex.Exponential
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
(`Cslib.Quantum.one_sub_pow_le_measureProb_repeatCodes`). With `K = Ω(log m)` the probability
`p` is `Ω(1 / n)`, and `k = O(n)` copies of the run make this a constant
(`Cslib.Quantum.two_thirds_le_kitaevRepeat_bound`).

**Scope.** Step 5d of the Shor plan (issue 20506), second part. Shor's circuit
(`Cslib.Quantum.exists_uniformCircuitFamily_factor`) prepares the blocks' inputs and selects the
factor (`Cslib.Quantum.exists_uniformCircuitFamily_repeatSelect`).

## Main definitions

* `Cslib.Quantum.repeatCodes`: `k` copies of phase-gate codes on consecutive blocks.

## Main results

* `Cslib.Quantum.wellFormed_repeatCodes`: the repeated codes are well formed.
* `Cslib.Quantum.run_repeatCodes_apply_eq_zero`: the repeated codes change only their blocks.
* `Cslib.Quantum.one_sub_pow_le_measureProb_repeatCodes`: when one run succeeds with probability
  at least `p`, some of `k` copies succeeds with probability at least `1 - (1 - p) ^ k`.
* `Cslib.Quantum.two_thirds_le_kitaevRepeat_bound`: `24 n` copies make this at least `2 / 3`.
* `Cslib.Quantum.computableInPolyTime_repeatCodes`: the repeated codes are computed in
  polynomial time.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §5
-/

public section

namespace Cslib.Quantum

open Finset Real Turing.MultiTapeTM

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

/-- **Some copy succeeds**: when every block of `X` holds the start state `z` of the codes `gs`,
and one run of `gs` from `z` reaches `S` with probability at least `q`, the `k` copies reach `S`
in some block `j < k` with probability at least `1 - (1 - q) ^ k`. -/
theorem one_sub_pow_le_measureProb_repeatCodes {W o k M : ℕ} (hM : o + k * W ≤ M)
    {gs : List PhaseGateCode} (hgs : ∀ c ∈ gs, c.WellFormed W) (z : Fin W → Bool)
    (X : Fin M → Bool) (hX : ∀ j < k, ∀ i < W, readBit X (o + j * W + i) = readBit z i)
    (S : Finset (Fin W → Bool)) {q : ℝ}
    (hq : q ≤ measureProb (Circuit.run (Circuit.ofPhaseCodes W gs) z) S) :
    1 - (1 - q) ^ k ≤
      measureProb (Circuit.run (Circuit.ofPhaseCodes M (repeatCodes W o k gs)) X)
        (univ.filter fun Y => ∃ j < k, (fun i : Fin W => readBit Y (o + j * W + i)) ∈ S) := by
  have hread (Y : Fin M → Bool) (j : Fin k) :
      Y ∘ repeatEmb hM j = fun i : Fin W => readBit Y (o + j * W + i) := by
    funext i
    rw [readBit_of_lt _ (by nlinarith [j.isLt, i.isLt])]
    exact congrArg Y (Fin.ext (by simp [repeatEmb, Nat.add_comm]))
  have hev : (univ.filter fun Y : Fin M → Bool =>
      ∃ j < k, (fun i : Fin W => readBit Y (o + j * W + i)) ∈ S) =
      univ.filter fun Y => ∃ j, Y ∘ repeatEmb hM j ∈ S :=
    filter_congr fun Y _ => ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, by rwa [hread]⟩,
      fun ⟨j, h⟩ => ⟨j, j.isLt, by rwa [hread] at h⟩⟩
  rw [hev, ofPhaseCodes_repeatCodes hM hgs, measureProb_run_flatMap_mapWires_exists _ _
    (fun _ _ => repeatEmb_ne hM) X z (fun j => ?_) S]
  · have hq1 : measureProb (Circuit.run (Circuit.ofPhaseCodes W gs) z) S ≤ 1 := by
      have := measureProb_mono (Circuit.run (Circuit.ofPhaseCodes W gs) z) (subset_univ S)
      rwa [measureProb_univ, Circuit.norm_run, one_pow] at this
    exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hq1) (by linarith) k) 1
  · rw [hread]
    exact funext fun i => (hX j j.isLt i i.isLt).trans (readBit_of_lt z i.isLt)

/-- **`24 n` copies succeed with probability at least `2 / 3`**: with `m = 2 n` and
`K = 800 (n + 3)`, one copy succeeds with probability at least `1 / (12 n)`, and the bound of
`Cslib.Quantum.one_sub_pow_le_measureProb_repeatCodes` for `k = 24 n` copies is at least `2 / 3`. -/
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
