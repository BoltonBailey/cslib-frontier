/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage.Circuit
public import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage.Defs
import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage.Amplitude
import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage.Coherent
import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage.LowerBounds

/-!
# Unconditional constant-depth quantum advantage via the 1D magic-square relation (`QNC⁰ ⊄ RNC⁰`)

Formalizes the unconditional separation between constant-depth quantum circuits (`QNC⁰`) and
constant-depth classical circuits (`NC⁰` / `RNC⁰`) via the **1D two-track Magic Square relation**,
proving both:

1. **Quantum `QNC⁰` upper bound (depth `4`, 1D nearest-neighbor Clifford circuit, exact probability
   `1`)**: on `2 * (2 * N - 1) = 4 * N - 2` qubits arranged on two parallel 1D tracks of length
   `2 * N - 1`, a depth-`4` geometrically 1D-local circuit `bgkCircuit` (three input-independent
   layers preparing two 1D path graph states via `H` and two layers of disjoint `CZ` gates, followed
   by one strictly site-local measurement layer of 1- and 2-qubit Clifford gates) produces an output
   satisfying the 1D magic-square relation `bgkAccepts` with exact probability `1`
   (`bgkCircuit_measure_accepts_eq_one`). Moreover, compiling the 3-bit site-tag controls coherently
   yields a single input-independent depth-`6`, arity-`≤ 5` quantum circuit
   `bgkCoherentCircuit N` on `3 * N + bgkQubits N` qubits solving the same relation with exact
   probability `1` (`bgkCoherentCircuit_measure_accepts_eq_one`).
2. **Unconditional classical `NC⁰` / `RNC⁰` lower bound (`Ω(log N)` depth, `8/9 + O(L²/N)` average
   win probability)**: any deterministic classical function `C` with output-bit light-cone size at
   most `L` (in particular, any canonical `Cslib.Circuits.Circuit Boolean.signature` of depth `d`,
   which has `L = 2^d`) achieves uniform average winning probability at most
   `8 / 9 + 4 * L ^ 2 / (9 * (N - 1))` (`bgk_lightCone_avg_win_le`,
   `bgk_booleanCircuit_avg_win_le`), hence cannot solve the relation exactly unless
   `N ≤ 4 * 4 ^ d + 1` (`bgk_lightCone_not_exact`, `bgk_booleanCircuit_depth_lower_bound`). By
   averaging over random coin distributions `μ : PMF (Fin m → Bool)`, the exact same `8 / 9 +
   O(4^d / N)` upper bound holds for randomized constant-depth circuits `RNC⁰`
   (`bgk_lightCone_mixture_avg_win_le`, `bgk_randomizedBooleanCircuit_avg_win_le`).

## Relation to the source

Following Bravyi–Gosset–König–Tomamichel [BravyiGossetKonigTomamichel2020] (Section II.B–II.C,
pp. 9–18, Definitions 1–Lemma 8), the 1D Magic Square game is obtained by entangling two parallel
1D cluster states along a path of `N` sites and routing an EPR pair between arbitrary endpoints
`i₁ < i₂` via `X`-basis measurements along the interior path, shifting Alice's and Bob's
Mermin–Peres magic-square measurements by a Pauli frame computed as linear parities of the
measurement bits. On the classical side, any bounded light-cone circuit leaves almost all
endpoint pairs `(i₁, i₂)` uncoupled, reducing the winning probability on each uncoupled pair to a
classical two-prover strategy for the magic square game (`≤ 8 / 9` via
`Cslib.PCP.TwoProverGame.exists_not_accepts_magicSquare`).

## Module architecture

* `BGKShallowAdvantage.Defs`: site tags, 2-track qubit layout, symplectic Pauli frame, verifier
  `bgkAccepts`, 3-bit tag/register encodings, and classical light-cone/average-win definitions.
* `BGKShallowAdvantage.Circuit`: depth-4 1D-local circuit `bgkLayeredCircuit`/`bgkCircuit`,
  input-independent depth-6 coherent circuit `bgkCoherentLayeredCircuit`/`bgkCoherentCircuit`, and
  all structural theorems.
* `BGKShallowAdvantage.Amplitude`, `BGKShallowAdvantage.Coherent`,
  `BGKShallowAdvantage.LowerBounds`, `BGKShallowAdvantage.Internal`: private proof engines for
  Pauli-frame amplitude cancellation, coherent simulation, and classical light-cone reduction.

## Main results

* `Cslib.Quantum.bgkCircuit_measure_accepts_eq_one`: exact probability-`1` success of the depth-4
  1D-local Clifford circuit `bgkCircuit`.
* `Cslib.Quantum.bgkCoherentCircuit_measure_accepts_eq_one`: exact probability-`1` success of the
  input-independent depth-6 coherent circuit `bgkCoherentCircuit`.
* `Cslib.Quantum.bgk_lightCone_avg_win_le`, `Cslib.Quantum.bgk_lightCone_not_exact`,
  `Cslib.Quantum.bgk_lightCone_mixture_avg_win_le`: unconditional bounded light-cone lower bounds.
* `Cslib.Quantum.hasLightCone_circuit_eval`, `Cslib.Quantum.bgk_booleanCircuit_avg_win_le`,
  `Cslib.Quantum.bgk_booleanCircuit_depth_lower_bound`,
  `Cslib.Quantum.bgk_randomizedBooleanCircuit_avg_win_le`: unconditional `NC⁰` / `RNC⁰` lower
  bounds for canonical De Morgan Boolean circuits.

## References

* [S. Bravyi, D. Gosset, R. König, M. Tomamichel, *Quantum advantage with noisy shallow
  circuits*][BravyiGossetKonigTomamichel2020]
-/

public section

namespace Cslib.Quantum

open Finset Cslib.Quantum.Internal

/-! ### 1. Quantum upper bounds (depth-4 1D-local and depth-6 coherent `QNC⁰`) -/

private theorem toOuterMeasure_accepts_eq_one {m : ℕ} (c : Circuit m) (x₀ : Fin m → Bool)
    (pred : (Fin m → Bool) → Bool)
    (hzero : ∀ z, pred z = false → (Circuit.run c x₀).ofLp z = 0) :
    (Circuit.measure c x₀).toOuterMeasure {z | pred z = true} = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro z hz
  by_contra hfalse
  have h0 := hzero z (Bool.eq_false_iff.2 hfalse)
  exact (PMF.mem_support_iff _ _).1 hz (by simp [Circuit.measure_apply, h0])

private theorem bgkCircuit_eq_layers_append (N : ℕ) (τ : Fin N → BGKSiteTag) :
    bgkCircuit N τ = bgkLayer1 N ++ bgkLayer2 N ++ bgkLayer3 N ++ bgkLayer4 N τ := by
  rw [bgkCircuit, bgkLayeredCircuit_eq]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
    bgkLayer1, bgkLayer2, bgkLayer3, bgkLayer4, bgkCZLayer, bgkCZTrack]
  congr 1

/-- **Exact probability-`1` quantum success (`QNC⁰` upper bound)**: following the 1D Magic Square
protocol of [BravyiGossetKonigTomamichel2020] (see `## Relation to the source`), on every
valid input `(i₁ < i₂, r, c)`, measuring the depth-4 1D-local circuit `bgkCircuit` returns an
accepted outcome `bgkAccepts N i₁ i₂ r c z = true` with exact probability `1`. -/
theorem bgkCircuit_measure_accepts_eq_one (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂)
    (r c : Fin 3) :
    (Circuit.measure (bgkCircuit N (bgkInputTag N i₁ i₂ r c)) (fun _ => false)).toOuterMeasure
      {z | bgkAccepts N i₁ i₂ r c z = true} = 1 :=
  toOuterMeasure_accepts_eq_one _ _ _ fun _ hf => by
    rw [bgkCircuit_eq_layers_append]
    exact bgkCircuit4_run_eq_zero_of_not_accepts N hlt r c hf

/-- **Exact probability-`1` quantum success of the single input-independent coherent `QNC⁰`
circuit**: following [BravyiGossetKonigTomamichel2020] (see `## Relation to the source`),
running the fixed depth-6 circuit `bgkCoherentCircuit N` on the basis state with
`bgkEncodeTags N (bgkInputTag N i₁ i₂ r c)` on the input register `bgkInEmb N` and `|0…0⟩` on the
work register `bgkWorkEmb N` produces an accepted work-register outcome
`bgkAccepts N i₁ i₂ r c (y ∘ bgkWorkEmb N) = true` with exact probability `1`. -/
theorem bgkCoherentCircuit_measure_accepts_eq_one (N : ℕ) {i₁ i₂ : Fin N} (hlt : i₁ < i₂)
    (r c : Fin 3) :
    (Circuit.measure (bgkCoherentCircuit N)
        (glue (bgkInEmb N) (bgkEncodeTags N (bgkInputTag N i₁ i₂ r c))
          (fun _ => false))).toOuterMeasure
      {y | bgkAccepts N i₁ i₂ r c (y ∘ bgkWorkEmb N) = true} = 1 := by
  let τ := bgkInputTag N i₁ i₂ r c
  let x₀ := glue (bgkInEmb N) (bgkEncodeTags N τ) (fun _ => false)
  have hx0_in : x₀ ∘ bgkInEmb N = bgkEncodeTags N τ := glue_comp (bgkInEmb N) _ _
  have hx0_work : x₀ ∘ bgkWorkEmb N = fun _ => false := funext fun q =>
    glue_of_not (bgkInEmb N) (bgkEncodeTags N τ) (fun _ => false)
      fun i hi => (bgkInEmb_ne_workEmb N i q) hi
  refine toOuterMeasure_accepts_eq_one (bgkCoherentCircuit N) x₀
    (fun y => bgkAccepts N i₁ i₂ r c (y ∘ bgkWorkEmb N)) fun y hfalse => ?_
  change (Circuit.eval (bgkCoherentCircuit N) (ket x₀)).ofLp y = 0
  rw [Circuit.eval_ket_apply, simulatesOn_bgkCoherentCircuit N τ y x₀ hx0_in, hx0_work]
  split_ifs with hyin
  · rw [← Circuit.eval_ket_apply]
    exact bgkCircuit4_run_eq_zero_of_not_accepts N hlt r c hfalse
  · rfl

/-! ### 2. Unconditional classical bounded light-cone and `NC⁰` / `RNC⁰` lower bounds -/

private theorem card_bgkValidPairs_prod_univ (N : ℕ) :
    (bgkValidPairs N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).card =
      9 * (bgkValidPairs N).card := by
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

/-- `bgkAvgWin N C` is nonnegative for every `N` and `C`. -/
theorem bgkAvgWin_nonneg (N : ℕ) (C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)) :
    0 ≤ bgkAvgWin N C := by
  unfold bgkAvgWin
  positivity

/-- `bgkAvgWin N C` is at most `1` for every `N` and `C`. -/
theorem bgkAvgWin_le_one (N : ℕ) (C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)) :
    bgkAvgWin N C ≤ 1 := by
  unfold bgkAvgWin
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_bgkValidPairs_prod_univ N)

/-- If `C` accepts every valid input `(i₁ < i₂, r, c)` at `2 ≤ N`, then `bgkAvgWin N C = 1`. -/
theorem bgkAvgWin_eq_one_of_forall {N : ℕ} (hN : 2 ≤ N)
    {C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)}
    (hall : ∀ (i₁ i₂ : Fin N) (r c : Fin 3), i₁ < i₂ →
      bgkAccepts N i₁ i₂ r c (C (bgkInputTag N i₁ i₂ r c)) = true) :
    bgkAvgWin N C = 1 := by
  have hvp : 0 < (bgkValidPairs N).card := by
    have h2 := card_bgkValidPairs N
    have hmul : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  unfold bgkAvgWin
  rw [Finset.filter_true_of_mem fun ⟨⟨i₁, i₂⟩, ⟨r, c⟩⟩ hx =>
      hall i₁ i₂ r c (mem_filter.1 (mem_product.1 hx).1).2,
    card_bgkValidPairs_prod_univ]
  have hne : (9 * ((bgkValidPairs N).card : ℝ)) ≠ 0 := by positivity
  push_cast
  exact div_self hne

/-- **Unconditional bounded light-cone average-case lower bound**: following the 1D light-cone
reduction to the magic square game of [BravyiGossetKonigTomamichel2020] (see
`## Relation to the source`), any deterministic classical function `C` of light-cone size at most
`L` achieves uniform average winning probability at most `8 / 9 + 4 * L ^ 2 / (9 * (N - 1))` for
all `N ≥ 2`. -/
theorem bgk_lightCone_avg_win_le {N L : ℕ} (hN : 2 ≤ N)
    {C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)} (hC : HasLightCone L C) :
    bgkAvgWin N C ≤ 8 / 9 + 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1)) := by
  classical
  obtain ⟨cone, hcard, hdep⟩ := hC
  have hwinR : (((bgkValidPairs N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).filter fun
        ⟨⟨i₁, i₂⟩, ⟨r, c⟩⟩ =>
          bgkAccepts N i₁ i₂ r c (C (bgkInputTag N i₁ i₂ r c)) = true).card : ℝ) ≤
      8 * ((bgkValidPairs N).card : ℝ) +
        (((bgkValidPairs N).filter (bgkIsBadPair N cone)).card : ℝ) := by
    exact_mod_cast card_bgkWins_le hdep
  have hbadR : (((bgkValidPairs N).filter (bgkIsBadPair N cone)).card : ℝ) ≤
      2 * (N : ℝ) * (L : ℝ) ^ 2 := by
    exact_mod_cast card_bgkBadPairs_le hcard
  have hvpR : 2 * ((bgkValidPairs N).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    have hcast : (2 * (bgkValidPairs N).card : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by
      exact_mod_cast card_bgkValidPairs N
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hcast
    exact hcast
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hvp_pos : (0 : ℝ) < ((bgkValidPairs N).card : ℝ) := by nlinarith
  unfold bgkAvgWin
  rw [div_le_iff₀ (by positivity)]
  have hdiv_eq : (8 / 9 + 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1))) *
      (9 * ((bgkValidPairs N).card : ℝ)) =
      8 * ((bgkValidPairs N).card : ℝ) + 2 * (N : ℝ) * (L : ℝ) ^ 2 := by
    field_simp
    linear_combination 2 * (L : ℝ) ^ 2 * hvpR
  linarith

/-- **Exact bounded light-cone impossibility**: following [BravyiGossetKonigTomamichel2020]
(see `## Relation to the source`), whenever `4 * L ^ 2 + 1 < N`, no deterministic classical
function `C` with light-cone size at most `L` satisfies `bgkAccepts` on all valid inputs. -/
theorem bgk_lightCone_not_exact {N L : ℕ} (hN : 4 * L ^ 2 + 1 < N)
    {C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)} (hC : HasLightCone L C) :
    ∃ (i₁ i₂ : Fin N) (r c : Fin 3), i₁ < i₂ ∧
      bgkAccepts N i₁ i₂ r c (C (bgkInputTag N i₁ i₂ r c)) = false := by
  by_contra h
  push Not at h
  have hN2 : 2 ≤ N := by omega
  have hle := bgk_lightCone_avg_win_le hN2 hC
  rw [bgkAvgWin_eq_one_of_forall hN2 fun i₁ i₂ r c hlt =>
    Bool.eq_true_of_not_eq_false (h i₁ i₂ r c hlt)] at hle
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hlt1 : 4 * (L : ℝ) ^ 2 < (N : ℝ) - 1 := by
    have : 4 * (L : ℝ) ^ 2 + 1 < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hfrac : 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1)) < 1 / 9 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- **Unconditional mixture bounded light-cone lower bound**: following
[BravyiGossetKonigTomamichel2020] (see `## Relation to the source`), any finite probability
distribution `μ` over classical functions of light-cone size at most `L` has expected average
winning probability at most `8 / 9 + 4 * L ^ 2 / (9 * (N - 1))`. -/
theorem bgk_lightCone_mixture_avg_win_le {N L : ℕ} (hN : 2 ≤ N) {Ω : Type*} [Fintype Ω]
    (μ : PMF Ω) (C : Ω → (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool))
    (hC : ∀ ω, HasLightCone L (C ω)) :
    ∑ ω : Ω, (μ ω).toReal * bgkAvgWin N (C ω) ≤
      8 / 9 + 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1)) := by
  have hsum_one : ∑ ω : Ω, (μ ω).toReal = 1 := by
    have h2 := ENNReal.toReal_sum fun ω (_ : ω ∈ Finset.univ) => μ.apply_ne_top ω
    rw [show ∑ ω : Ω, μ ω = 1 by simpa [tsum_fintype] using μ.tsum_coe, ENNReal.toReal_one] at h2
    exact h2.symm
  calc ∑ ω : Ω, (μ ω).toReal * bgkAvgWin N (C ω)
      ≤ ∑ ω : Ω, (μ ω).toReal * (8 / 9 + 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1))) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (bgk_lightCone_avg_win_le hN (hC ω)) ENNReal.toReal_nonneg
    _ = 8 / 9 + 4 * (L : ℝ) ^ 2 / (9 * ((N : ℝ) - 1)) := by
        rw [← Finset.sum_mul, hsum_one, one_mul]

/-- Any canonical `Cslib.Circuits.Circuit` of fan-in at most `r` and depth `c.depth` operating on
the 3-bit-per-site input encoding `bgkEncodeTags N` has light-cone size at most
`max 1 r ^ c.depth`. -/
theorem hasLightCone_circuit_eval {σ : Cslib.Circuits.Signature} {N r : ℕ}
    (I : Cslib.Circuits.Interpretation σ Bool)
    (c : Cslib.Circuits.Circuit σ (3 * N) (bgkQubits N))
    (hr : c.FanInAtMost r) :
    HasLightCone (max 1 r ^ c.depth) (fun τ => c.eval I (bgkEncodeTags N τ)) := by
  have h := hasLightCone_circuit_eval_append (m := 0) I c hr Fin.elim0
  convert h using 1
  funext τ
  congr 1
  funext k
  exact (Fin.append_left (bgkEncodeTags N τ) Fin.elim0 k).symm

/-- **Unconditional `NC⁰` lower bound for canonical De Morgan Boolean circuits**: following the 1D
Magic Square classical lower bound of [BravyiGossetKonigTomamichel2020] (see
`## Relation to the source`), any `Cslib.Circuits.Circuit Boolean.signature` of depth `c.depth`
operating on the 3-bit-per-site tag encoding `bgkEncodeTags N` achieves uniform average winning
probability at most `8 / 9 + 4 * (2 ^ c.depth) ^ 2 / (9 * (N - 1))`. -/
theorem bgk_booleanCircuit_avg_win_le {N : ℕ} (hN : 2 ≤ N)
    (c : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (3 * N) (bgkQubits N)) :
    bgkAvgWin N (fun τ => c.eval Cslib.Circuits.Boolean.interpretation (bgkEncodeTags N τ)) ≤
      8 / 9 + 4 * ((2 ^ c.depth : ℕ) : ℝ) ^ 2 / (9 * ((N : ℝ) - 1)) := by
  have hcone := hasLightCone_circuit_eval Cslib.Circuits.Boolean.interpretation c c.fanInAtMost_two
  simpa using bgk_lightCone_avg_win_le hN hcone

/-- **Explicit logarithmic depth lower bound for exact De Morgan Boolean circuits**: following
[BravyiGossetKonigTomamichel2020] (see `## Relation to the source`), any canonical
`Cslib.Circuits.Circuit Boolean.signature` solving the 1D magic-square relation on every valid
input `(i₁ < i₂, r, c)` must satisfy `N ≤ 4 * 4 ^ c.depth + 1` (i.e., `c.depth = Ω(log N)`). -/
theorem bgk_booleanCircuit_depth_lower_bound {N : ℕ}
    (c : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (3 * N) (bgkQubits N))
    (hexact : ∀ (i₁ i₂ : Fin N), i₁ < i₂ → ∀ r c' : Fin 3,
      bgkAccepts N i₁ i₂ r c'
        (c.eval Cslib.Circuits.Boolean.interpretation
          (bgkEncodeTags N (bgkInputTag N i₁ i₂ r c'))) = true) :
    N ≤ 4 * 4 ^ c.depth + 1 := by
  by_contra hlt
  push Not at hlt
  have hcone : HasLightCone (2 ^ c.depth)
      (fun τ => c.eval Cslib.Circuits.Boolean.interpretation (bgkEncodeTags N τ)) := by
    simpa using hasLightCone_circuit_eval Cslib.Circuits.Boolean.interpretation c c.fanInAtMost_two
  have hpow : 4 * (2 ^ c.depth) ^ 2 + 1 < N := by
    have h4 : (2 ^ c.depth) ^ 2 = 4 ^ c.depth := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    omega
  obtain ⟨i₁, i₂, r, c', hlt', hfalse⟩ := bgk_lightCone_not_exact hpow hcone
  exact absurd (hexact i₁ i₂ hlt' r c') (by simp [hfalse])

/-- **Unconditional `RNC⁰` lower bound for randomized canonical De Morgan Boolean circuits**:
following [BravyiGossetKonigTomamichel2020] (see `## Relation to the source`), any
`Cslib.Circuits.Circuit Boolean.signature` of depth `c.depth` with `3 * N` encoded tag inputs and
`m` auxiliary random coin bits drawn from `μ : PMF (Fin m → Bool)` has expected average winning
probability at most `8 / 9 + 4 * (2 ^ c.depth) ^ 2 / (9 * (N - 1))`. -/
theorem bgk_randomizedBooleanCircuit_avg_win_le {N m : ℕ} (hN : 2 ≤ N)
    (c : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (3 * N + m) (bgkQubits N))
    (μ : PMF (Fin m → Bool)) :
    ∑ ω : Fin m → Bool, (μ ω).toReal *
      bgkAvgWin N (fun τ =>
        c.eval Cslib.Circuits.Boolean.interpretation (Fin.append (bgkEncodeTags N τ) ω)) ≤
      8 / 9 + 4 * ((2 ^ c.depth : ℕ) : ℝ) ^ 2 / (9 * ((N : ℝ) - 1)) :=
  bgk_lightCone_mixture_avg_win_le hN μ _ fun ω => by
    simpa using hasLightCone_circuit_eval_append Cslib.Circuits.Boolean.interpretation c
      c.fanInAtMost_two ω

end Cslib.Quantum
