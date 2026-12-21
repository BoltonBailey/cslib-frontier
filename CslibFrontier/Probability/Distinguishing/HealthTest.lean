/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Distinguishing.MeasuredFloor
import CslibFrontier.Probability.Distinguishing.Product
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A health test with block-gated release

A device on a board runs the floor test of `Cslib.Probability.floorAccept` before every block of
its operations: it records a window of `m` noise-only records at the attacker's tap, and runs the
block (whose leakage gives `N` attack traces) only if the window passes; otherwise it halts.
The attacker sees the test window, since it is recorded at the same tap, and then either the
block's traces or the halt (`Cslib.Probability.gate`, with the halt as `Sum.inr ()`).

Model (hypotheses):
* every board is tested on its own; within a block the noise covariance `K` of the test window is
  fixed (unknown), the attack traces have covariances `K'_j ⪰ K`, and `K` may change from block to
  block as any fixed sequence (random drift that depends on earlier outputs is not modelled);
* the test windows are noise-only records at the tap, Gaussian with mean `0` and covariance `K`,
  and independent of the secret, of the attack traces and of each other; blocks are independent.

Results:
* `Cslib.Probability.abs_measureReal_map_gate_sub_le`: a bound on the gated events of
  `Cslib.Probability.abs_measureReal_floorAccept_prod_sub_le` bounds every event of the device
  output (the halt has the same probability under both secrets).
* `Cslib.Probability.abs_measureReal_map_gate_floorAccept_sub_le`: one block has advantage at most
  `max ε β`, with `ε = √(N a² / (4 σ²))` and `β = √(q e^{1-q})^m`: if `K ⪰ σ² I` the floor
  bound holds, and otherwise the block is released with probability at most `β`.
* `Cslib.Probability.abs_measureReal_pi_map_gate_floorAccept_sub_le`: `n` blocks have advantage at
  most `n · max ε β ≤ n ε + n β`, by the subadditivity of total variation over independent blocks
  (`Cslib.Probability.abs_measureReal_pi_sub_le`): a union bound over the blocks.

A device that releases less is covered by the same bounds, since its output is a function of this
one and every event of its output is an event of this one: for instance a device that halts for
good after the first failed window, or an attacker who does not see the test windows.

Streaming release, where traces leave the device while the window that tests them is still being
recorded (the continuous health tests of NIST SP 800-90B, §4.2, need not inhibit output), gives no
bound for the traces released before the alarm, and is not modelled here.

The `√N` composition across blocks, `√(n N a² / (4 σ²)) + n β`, is not proved here (tracked in
#10769, milestone 4b): on the event that only blocks with `K ⪰ σ² I` pass, it would need the floor
bound for the passing blocks alone.

## Main definitions

* `Cslib.Probability.gate`: the device output of one block.

## Main results

* `Cslib.Probability.abs_measureReal_map_gate_floorAccept_sub_le`: one block.
* `Cslib.Probability.abs_measureReal_pi_map_gate_floorAccept_sub_le`: `n` independent blocks.

## References

* [NIST SP 800-90B] M. S. Turan et al., *Recommendation for the Entropy Sources Used for Random
  Bit Generation*, NIST SP 800-90B (2018), §4.2 (health tests).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Matrix WithLp Real Set

variable {T R : Type*}

open scoped Classical in
/-- **The device output of one block.** From the test window `t` and the block `r`, the attacker
sees `t` and then `r` (as `Sum.inl r`) if `t ∈ Acc`, or the halt `Sum.inr ()` otherwise. -/
noncomputable def gate (Acc : Set T) (p : T × R) : T × (R ⊕ Unit) :=
  (p.1, if p.1 ∈ Acc then .inl p.2 else .inr ())

/-- A passing window releases the block. -/
theorem gate_of_mem {Acc : Set T} {p : T × R} (h : p.1 ∈ Acc) :
    gate Acc p = (p.1, .inl p.2) := by
  simp [gate, h]

/-- A failing window halts the device. -/
theorem gate_of_notMem {Acc : Set T} {p : T × R} (h : p.1 ∉ Acc) :
    gate Acc p = (p.1, .inr ()) := by
  simp [gate, h]

variable [MeasurableSpace T] [MeasurableSpace R]

/-- The device output is measurable when the test is. -/
theorem measurable_gate {Acc : Set T} (hAcc : MeasurableSet Acc) :
    Measurable (gate (R := R) Acc) := by
  classical
  exact measurable_fst.prodMk (Measurable.ite (hAcc.preimage measurable_fst)
    (measurable_inl.comp measurable_snd) measurable_const)

/-- **The halt carries no information.** Let the test window `t ~ τ` be independent of the secret
and of the block `r ~ μ_b`. If every event `B` of the pair restricted to passing windows,
`B ∩ Acc ×ˢ univ`, has advantage at most `c`, then every event of the device output
`gate Acc (t, r)` has advantage at most `c`. -/
theorem abs_measureReal_map_gate_sub_le (τ : Measure T) [IsFiniteMeasure τ]
    (μ₀ μ₁ : Measure R) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {Acc : Set T}
    (hAcc : MeasurableSet Acc) {c : ℝ}
    (h : ∀ B, MeasurableSet B →
      |(τ.prod μ₀).real (B ∩ Acc ×ˢ univ) - (τ.prod μ₁).real (B ∩ Acc ×ˢ univ)| ≤ c)
    (E : Set (T × (R ⊕ Unit))) :
    |((τ.prod μ₀).map (gate Acc)).real E - ((τ.prod μ₁).map (gate Acc)).real E| ≤ c := by
  refine abs_measureReal_sub_le_of_measurableSet (fun E hE => ?_) E
  set B : Set (T × R) := (fun p => (p.1, Sum.inl p.2)) ⁻¹' E
  set C : Set T := Accᶜ ∩ (fun t => (t, Sum.inr ())) ⁻¹' E
  have hC : MeasurableSet C := hAcc.compl.inter (hE.preimage (by fun_prop))
  have hpre : gate Acc ⁻¹' E = (B ∩ Acc ×ˢ univ) ∪ C ×ˢ univ := by
    ext ⟨t, r⟩
    by_cases ht : t ∈ Acc
    · simp [gate_of_mem (p := (t, r)) ht, ht, B, C]
    · simp [gate_of_notMem (p := (t, r)) ht, ht, B, C]
  have hdisj : Disjoint (B ∩ Acc ×ˢ univ) (C ×ˢ univ) :=
    Set.disjoint_left.2 fun _ h₁ h₂ => h₂.1.1 h₁.2.1
  have key : ∀ (μ : Measure R) [IsProbabilityMeasure μ], ((τ.prod μ).map (gate Acc)).real E =
      (τ.prod μ).real (B ∩ Acc ×ˢ univ) + τ.real C := fun μ _ => by
    rw [map_measureReal_apply (measurable_gate hAcc) hE, hpre,
      measureReal_union hdisj (hC.prod .univ), measureReal_prod_prod, probReal_univ, mul_one]
  rw [key, key, add_sub_add_right_eq_sub]
  exact h B (hE.preimage (by fun_prop))

/-- **One block of a health-tested device.** A window of `m` noise-only records of `d` samples,
Gaussian with mean `0` and covariance `K` and independent of the secret and of the attack traces,
gates `N` attack traces: `s_b j` plus Gaussian noise of covariance `K' j ⪰ K`, independent across
traces, with signals differing by at most `a` per trace. The attacker sees the window and either
the traces (the floor test with margin `q ≥ 1` and level `σ² > 0` passes) or the halt. Every
event of that view has advantage at most `max (√(N a² / (4 σ²))) (√(q e^{1-q})^m)`. -/
theorem abs_measureReal_map_gate_floorAccept_sub_le {m N d : ℕ}
    {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef) {K' : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (hstat : ∀ j, (K' j - K).PosSemidef) {q σsq a : ℝ} (hq : 1 ≤ q) (hσ : 0 < σsq)
    {s₀ s₁ : Fin N → Fin d → ℝ} (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2)
    (E : Set ((Fin m → Fin d → ℝ) × ((Fin N → Fin d → ℝ) ⊕ Unit))) :
    |(((Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) (K' j)).map ofLp)).map
          (gate (floorAccept q σsq))).real E -
        (((Measure.pi fun _ : Fin m => (multivariateGaussian 0 K).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) (K' j)).map ofLp)).map
          (gate (floorAccept q σsq))).real E| ≤
      max √(N * a ^ 2 / (4 * σsq)) (√(q * exp (1 - q)) ^ m) :=
  abs_measureReal_map_gate_sub_le _ _ _ (measurableSet_floorAccept q σsq)
    (fun B _ => abs_measureReal_floorAccept_prod_sub_le hK hstat hq hσ hs B) E

/-- **A health-tested device over `n` blocks.** Block `i` is as in
`Cslib.Probability.abs_measureReal_map_gate_floorAccept_sub_le`, with its own test covariance
`K i`, attack covariances `K' i j ⪰ K i` and signals `s_b i j`, and the blocks are independent.
Every event of the attacker's view of all `n` blocks has advantage at most
`n · max (√(N a² / (4 σ²))) (√(q e^{1-q})^m)`, which is at most `n ε + n β`. -/
theorem abs_measureReal_pi_map_gate_floorAccept_sub_le {n m N d : ℕ}
    {K : Fin n → Matrix (Fin d) (Fin d) ℝ} (hK : ∀ i, (K i).PosSemidef)
    {K' : Fin n → Fin N → Matrix (Fin d) (Fin d) ℝ} (hstat : ∀ i j, (K' i j - K i).PosSemidef)
    {q σsq a : ℝ} (hq : 1 ≤ q) (hσ : 0 < σsq) {s₀ s₁ : Fin n → Fin N → Fin d → ℝ}
    (hs : ∀ i j, ∑ k, (s₀ i j k - s₁ i j k) ^ 2 ≤ a ^ 2)
    (E : Set (Fin n → (Fin m → Fin d → ℝ) × ((Fin N → Fin d → ℝ) ⊕ Unit))) :
    |(Measure.pi fun i =>
          ((Measure.pi fun _ : Fin m => (multivariateGaussian 0 (K i)).map ofLp).prod
            (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ i j)) (K' i j)).map ofLp)).map
            (gate (floorAccept q σsq))).real E -
        (Measure.pi fun i =>
          ((Measure.pi fun _ : Fin m => (multivariateGaussian 0 (K i)).map ofLp).prod
            (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ i j)) (K' i j)).map ofLp)).map
            (gate (floorAccept q σsq))).real E| ≤
      n * max √(N * a ^ 2 / (4 * σsq)) (√(q * exp (1 - q)) ^ m) := by
  refine (abs_measureReal_pi_sub_le _ _ (fun i A _ =>
    abs_measureReal_map_gate_floorAccept_sub_le (hK i) (hstat i) hq hσ (hs i) A) E).trans ?_
  simp

/-!
## Examples

One sample per trace (`d = 1`), noise variance `2` at the tap, the same in the test windows and in
the attack. Each block starts with a window of `92` noise-only samples, tested against the floor
`σ² = 1` with margin `q = 2`: noise below the floor passes a window with probability at most
`β = (2 e⁻¹)^46 ≤ 2⁻²⁰`. Each block then leaks `4` traces whose means differ by at most `2⁻¹⁰`, so
`ε = 2⁻¹⁰`, and `16` blocks have advantage at most `16 · 2⁻¹⁰ = 1/64`.
-/

/-- Sixteen health-tested blocks of four traces: advantage at most `1/64`. -/
private example {s₀ s₁ : Fin 16 → Fin 4 → Fin 1 → ℝ}
    (hs : ∀ i j, ∑ k, (s₀ i j k - s₁ i j k) ^ 2 ≤ (1 / 1024) ^ 2)
    (E : Set (Fin 16 → (Fin 92 → Fin 1 → ℝ) × ((Fin 4 → Fin 1 → ℝ) ⊕ Unit))) :
    |(Measure.pi fun i =>
          ((Measure.pi fun _ : Fin 92 => (multivariateGaussian 0 !![2]).map ofLp).prod
            (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ i j)) !![2]).map ofLp)).map
            (gate (floorAccept 2 1))).real E -
        (Measure.pi fun i =>
          ((Measure.pi fun _ : Fin 92 => (multivariateGaussian 0 !![2]).map ofLp).prod
            (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ i j)) !![2]).map ofLp)).map
            (gate (floorAccept 2 1))).real E| ≤
      1 / 64 := by
  have hK : (!![2] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
    have h : (!![2] : Matrix (Fin 1) (Fin 1) ℝ) = (2 : ℝ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [h]
    exact PosSemidef.one.smul (by norm_num)
  refine (abs_measureReal_pi_map_gate_floorAccept_sub_le (fun _ => hK)
    (fun _ _ => by rw [sub_self]; exact .zero) one_le_two one_pos hs E).trans ?_
  have hε : √((4 : ℕ) * (1 / 1024) ^ 2 / (4 * 1)) = 1 / 1024 := by
    rw [show ((4 : ℕ) : ℝ) * (1 / 1024) ^ 2 / (4 * 1) = (1 / 1024) ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  -- `β = (2 e⁻¹)^46 ≤ 2⁻²⁰`, from `e > 2.7182818`.
  have hβ : √(2 * exp (1 - 2)) ^ 92 ≤ (1 / 2) ^ 20 := by
    have h0 : 0 ≤ 2 * exp (1 - 2) := by positivity
    have he : 2 * exp (1 - 2) ≤ 2 / 2.7182818 := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by linarith [Real.exp_one_gt_d9])
    rw [show (92 : ℕ) = 2 * 46 from rfl, pow_mul, sq_sqrt h0]
    exact (pow_le_pow_left₀ h0 he 46).trans (by norm_num)
  rw [hε, max_eq_left (hβ.trans (by norm_num))]
  norm_num

end Cslib.Probability
