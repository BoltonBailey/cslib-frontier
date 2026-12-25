/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.Mixing
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.MarkovChain.PathCoupling
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Glauber dynamics for the Ising model

The Ising model on a finite graph `G = (V, E)` at inverse temperature `β : ℝ` assigns to each spin
configuration `σ : V → Bool` (read as `±1` via `spinSign`: `true ↦ 1`, `false ↦ -1`) the Gibbs
distribution `μ(σ) = Z(β)⁻¹ exp(β · isingEnergy G σ)` (`isingGibbs`, [LevinPeres2017], Section
3.3.5 (3.9)–(3.10), printed p. 44 / PDF p. 60, and unnumbered on Chapter 15, printed p. 215 / PDF
p. 231). Here `isingEnergy G σ = (1 / 2) ∑_u ∑_{v ∼ u} σ(u) σ(v) = ∑_{{u, v} ∈ E} σ(u) σ(v)` is
the positive spin-alignment sum `-H(σ)` of Chapter 15 (p. 215), opposite in sign to the
Hamiltonian `H(σ) = -∑_{v ∼ w} σ(v) σ(w)` of Section 3.3.5 (3.8) (where `μ(σ) ∝ exp(-β H(σ))`),
so `isingGibbs` matches both `(3.9)` and Chapter 15 identically. Single-site Glauber dynamics
(`glauberIsing`, [LevinPeres2017], Section 3.3.5 (3.12), printed p. 45 / PDF p. 61, and
unnumbered on Chapter 15, printed p. 215 / PDF p. 231) updates a uniformly random vertex `w` with
`+1`-probability `p(σ, w) = (1 + tanh (β S_w(σ))) / 2` (`isingUpdate`, [LevinPeres2017],
Section 3.3.5 (3.11) and Chapter 15 (15.1), printed p. 215 / PDF p. 231), where
`S_w(σ) = ∑_{u ∼ w} σ(u)` (`isingNeighborSum`). It is reversible with respect to `isingGibbs G β`
for every `β : ℝ` (`isReversible_glauberIsing`).

**Hyperbolic tangent gap bounds** ([LevinPeres2017], Lemma 15.3, upper-bound halves of
`(15.8)`–`(15.9)`, printed p. 216 / PDF p. 232). From `tanh a - tanh b = sinh (a - b) / (cosh a *
cosh b)`, `2 cosh (a + b) cosh (a - b) = cosh (2a) + cosh (2b)`, `Real.one_le_cosh`, and
`Real.cosh_le_cosh`: for `0 ≤ β`, `tanh (β (x + 1)) - tanh (β (x - 1)) ≤ 2 tanh β`
(`tanh_sub_tanh_le_two_mul_tanh`), and `≤ tanh (2 β)` whenever `1 ≤ |x|`
(`tanh_sub_tanh_le_tanh_two_mul`, generalizing odd integers in `(15.9)` to all real `|x| ≥ 1`).

**High-temperature rapid mixing** ([LevinPeres2017], Theorem 15.1(i)–(ii), printed pp. 215–217 /
PDF pp. 231–233). Path coupling ([LevinPeres2017], Theorem 14.6, printed p. 203 / PDF p. 219;
Corollary 14.8, printed p. 204 / PDF p. 220) on Hamming distance yields:

* **General graphs** (Theorem 15.1(i), `(15.3)`-`(15.4)`, printed p. 216 / PDF p. 232; statement
  opens on printed p. 215 / PDF p. 231, proof on printed pp. 216-217 / PDF pp. 232-233): for
  `0 ≤ β`, `d(t) ≤ (1 - (1 - Δ tanh β) / n) ^ t * n` (`distToStationary_glauberIsing_le`), and
  when `Δ tanh β < 1`, `t_mix(ε) ≤ ⌈(1 / (1 - Δ tanh β)) n (log n - log ε)⌉`
  (`mixingTime_glauberIsing_le`). The relaxation-time bound `(15.2)` (`t_rel ≤ n / c(β)`) of
  Theorem 15.1(i) is not formalized here.
* **Even-degree graphs** (Theorem 15.1(ii), `(15.6)`–`(15.7)`, printed p. 216 / PDF p. 232; proof
  p. 217 / PDF p. 233): when every vertex has even degree and `0 ≤ β`,
  `d(t) ≤ (1 - (1 - (Δ / 2) tanh (2 β)) / n) ^ t * n`
  (`distToStationary_glauberIsing_le_of_even_degree`), and when `(Δ / 2) tanh (2 β) < 1`,
  `t_mix(ε) ≤ ⌈(1 / (1 - (Δ / 2) tanh (2 β))) n (log n - log ε)⌉`
  (`mixingTime_glauberIsing_le_of_even_degree`). The relaxation-time bound `(15.5)`
  (`t_rel ≤ n / c_e(β)`) of Theorem 15.1(ii) is not formalized here.

## Main definitions

* `Cslib.Probability.MarkovChain.spinSign`, `isingNeighborSum`, `isingEnergy`: spins and
  positive alignment sum `-H(σ)`.
* `Cslib.Probability.MarkovChain.isingGibbs`, `isingUpdate`, `glauberIsing`: Gibbs measure,
  heat-bath update, and Glauber dynamics.

## Main results

* `Cslib.Probability.MarkovChain.isingEnergy_update_sub`: single-site alignment-sum difference.
* `Cslib.Probability.MarkovChain.isReversible_glauberIsing`, `isStationary_glauberIsing`: detailed
  balance and stationarity for all `β : ℝ`.
* `Cslib.Probability.MarkovChain.tanh_sub_tanh_le_two_mul_tanh`, `tanh_sub_tanh_le_tanh_two_mul`:
  [LevinPeres2017], Lemma 15.3 (upper-bound halves of `(15.8)`–`(15.9)`).
* `Cslib.Probability.MarkovChain.exists_coupling_glauberIsing`,
  `exists_coupling_glauberIsing_of_even_degree`: one-step path coupling contractions.
* `Cslib.Probability.MarkovChain.distToStationary_glauberIsing_le`, `mixingTime_glauberIsing_le`:
  [LevinPeres2017], Theorem 15.1(i), `(15.3)`–`(15.4)` (`(15.2)` omitted).
* `Cslib.Probability.MarkovChain.distToStationary_glauberIsing_le_of_even_degree`,
  `mixingTime_glauberIsing_le_of_even_degree`: [LevinPeres2017], Theorem 15.1(ii),
  `(15.6)`–`(15.7)` (`(15.5)` omitted).

## References

* [LevinPeres2017], Section 3.3.5 (`(3.8)`–`(3.12)`, printed pp. 44–45 / PDF pp. 60–61),
  Theorem 14.6 (printed p. 203 / PDF p. 219), Corollary 14.8 (printed p. 204 / PDF p. 220),
  Theorem 15.1 (`(15.1)`, `(15.3)`–`(15.4)`, and `(15.6)`–`(15.7)`, printed pp. 215–217 / PDF
  pp. 231–233; relaxation-time bounds `(15.2)` and `(15.5)` are not formalized here), and
  Lemma 15.3 (upper-bound halves of `(15.8)`–`(15.9)`, printed p. 216 / PDF p. 232).
-/

public section

open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Probability.MarkovChain

open Cslib.Probability.PMF SimpleGraph

/-! ### Spins and hyperbolic tangent gap bounds (Levin–Peres Lemma 15.3) -/

/-- Spin value of a Boolean state: `true ↦ 1` (spin up) and `false ↦ -1` (spin down). -/
@[expose] def spinSign (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp] theorem spinSign_true : spinSign true = 1 := rfl
@[simp] theorem spinSign_false : spinSign false = -1 := rfl

@[simp] theorem spinSign_not (b : Bool) : spinSign (!b) = -spinSign b := by
  cases b <;> simp

private theorem tanh_sub_tanh_eq_two_mul_sinh_div (β x : ℝ) :
    Real.tanh (β * (x + 1)) - Real.tanh (β * (x - 1)) =
      2 * Real.sinh (2 * β) / (Real.cosh (2 * (β * x)) + Real.cosh (2 * β)) := by
  have h1 : Real.cosh (β * (x + 1)) ≠ 0 := (Real.cosh_pos _).ne'
  have h2 : Real.cosh (β * (x - 1)) ≠ 0 := (Real.cosh_pos _).ne'
  have hdiff : Real.tanh (β * (x + 1)) - Real.tanh (β * (x - 1)) =
      Real.sinh (2 * β) / (Real.cosh (β * (x + 1)) * Real.cosh (β * (x - 1))) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      show 2 * β = β * (x + 1) - β * (x - 1) by ring, Real.sinh_sub]
    field_simp
  have hprod : 2 * (Real.cosh (β * (x + 1)) * Real.cosh (β * (x - 1))) =
      Real.cosh (2 * (β * x)) + Real.cosh (2 * β) := by
    rw [show β * (x + 1) = β * x + β by ring, show β * (x - 1) = β * x - β by ring,
      Real.cosh_add, Real.cosh_sub, Real.cosh_two_mul, Real.cosh_two_mul]
    have hsq1 := Real.cosh_sq (β * x)
    have hsq2 := Real.cosh_sq β
    linear_combination
      2 * Real.cosh β ^ 2 * hsq1 + 2 * Real.sinh (β * x) ^ 2 * hsq2 + hsq2 - hsq1
  rw [hdiff, ← hprod, mul_div_mul_left _ _ two_ne_zero]

private theorem tanh_sub_tanh_nonneg {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) :
    0 ≤ Real.tanh (β * (x + 1)) - Real.tanh (β * (x - 1)) := by
  rw [tanh_sub_tanh_eq_two_mul_sinh_div]
  exact div_nonneg (mul_nonneg two_pos.le (Real.sinh_nonneg_iff.2 (by linarith)))
    (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).le

/-- **Hyperbolic tangent gap bound** ([LevinPeres2017], Lemma 15.3, upper-bound half of `(15.8)`,
printed p. 216 / PDF p. 232): for `0 ≤ β` and every real `x`,
`tanh (β * (x + 1)) - tanh (β * (x - 1)) ≤ 2 * tanh β`. -/
theorem tanh_sub_tanh_le_two_mul_tanh {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) :
    Real.tanh (β * (x + 1)) - Real.tanh (β * (x - 1)) ≤ 2 * Real.tanh β := by
  rw [tanh_sub_tanh_eq_two_mul_sinh_div]
  have hden : 2 * Real.cosh β ^ 2 ≤ Real.cosh (2 * (β * x)) + Real.cosh (2 * β) := by
    rw [Real.cosh_two_mul β]
    linarith [Real.one_le_cosh (2 * (β * x)), Real.cosh_sq_sub_sinh_sq β]
  calc 2 * Real.sinh (2 * β) / (Real.cosh (2 * (β * x)) + Real.cosh (2 * β))
      ≤ 2 * Real.sinh (2 * β) / (2 * Real.cosh β ^ 2) :=
        div_le_div_of_nonneg_left
          (mul_nonneg two_pos.le (Real.sinh_nonneg_iff.2 (by linarith))) (by positivity) hden
    _ = 2 * Real.tanh β := by
        rw [Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
        have hc : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
        field_simp

/-- **Sharpened hyperbolic tangent gap bound** ([LevinPeres2017], Lemma 15.3, upper-bound half of
`(15.9)`, printed p. 216 / PDF p. 232, generalizing odd integers to `|x| ≥ 1`): for `0 ≤ β` and
`1 ≤ |x|`, `tanh (β * (x + 1)) - tanh (β * (x - 1)) ≤ tanh (2 * β)`. -/
theorem tanh_sub_tanh_le_tanh_two_mul {β x : ℝ} (hβ : 0 ≤ β) (hx : 1 ≤ |x|) :
    Real.tanh (β * (x + 1)) - Real.tanh (β * (x - 1)) ≤ Real.tanh (2 * β) := by
  rw [tanh_sub_tanh_eq_two_mul_sinh_div]
  have hcosh_le : Real.cosh (2 * β) ≤ Real.cosh (2 * (β * x)) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith), abs_mul, abs_mul,
      abs_of_nonneg two_pos.le, abs_of_nonneg hβ]
    nlinarith
  calc 2 * Real.sinh (2 * β) / (Real.cosh (2 * (β * x)) + Real.cosh (2 * β))
      ≤ 2 * Real.sinh (2 * β) / (2 * Real.cosh (2 * β)) :=
        div_le_div_of_nonneg_left
          (mul_nonneg two_pos.le (Real.sinh_nonneg_iff.2 (by linarith))) (by positivity)
          (by linarith)
    _ = Real.tanh (2 * β) := by
        rw [mul_div_mul_left _ _ two_ne_zero, Real.tanh_eq_sinh_div_cosh]

private theorem one_add_spinSign_mul_tanh_div_two (b : Bool) (x : ℝ) :
    (1 + spinSign b * Real.tanh x) / 2 =
      Real.exp (spinSign b * x) / (Real.exp x + Real.exp (-x)) := by
  have hpos : Real.exp x + Real.exp (-x) ≠ 0 :=
    (add_pos (Real.exp_pos x) (Real.exp_pos (-x))).ne'
  cases b
  · rw [spinSign_false, Real.tanh_eq, neg_one_mul]
    field_simp
    ring
  · rw [spinSign_true, Real.tanh_eq, one_mul]
    field_simp
    ring

private theorem one_le_abs_sum_spinSign_of_odd {V : Type*} {A : Finset V} (hA : Odd A.card)
    (σ : V → Bool) : 1 ≤ |∑ u ∈ A, spinSign (σ u)| := by
  set k : ℤ := ∑ u ∈ A, if σ u then (1 : ℤ) else 0
  have hcast : ∑ u ∈ A, spinSign (σ u) = ((2 * k - (A.card : ℤ) : ℤ) : ℝ) := by
    push_cast [k]
    rw [Finset.mul_sum, ← mul_one (A.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases σ u
    · simp only [spinSign_false, Bool.false_eq_true, ↓reduceIte]
      ring
    · simp only [spinSign_true, ↓reduceIte]
      ring
  rw [hcast]
  obtain ⟨m, hm⟩ := hA
  exact_mod_cast Int.one_le_abs (show (2 * k - (A.card : ℤ)) ≠ 0 by omega)

/-! ### Ising Gibbs distribution and Glauber dynamics -/

section Ising

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Sum of neighbor spins of `w` in configuration `σ`: `S_w(σ) = ∑_{u ∼ w} σ(u)`. -/
@[expose] def isingNeighborSum (σ : V → Bool) (w : V) : ℝ :=
  ∑ u ∈ G.neighborFinset w, spinSign (σ u)

omit [DecidableEq V] in
/-- Positive spin-alignment sum `(1 / 2) ∑_u ∑_{v ∼ u} σ(u) σ(v) = ∑_{{u, v} ∈ E} σ(u) σ(v)` over
undirected edges of `G`, matching `-H(σ)` in [LevinPeres2017], Chapter 15 (printed p. 215 / PDF
p. 231) — opposite in sign to the Hamiltonian `H(σ) = -∑_{v ∼ w} σ(v) σ(w)` of Section 3.3.5
`(3.8)` (printed p. 44 / PDF p. 60). -/
@[expose] noncomputable def isingEnergy (σ : V → Bool) : ℝ :=
  (1 / 2) * ∑ u, ∑ v ∈ G.neighborFinset u, spinSign (σ u) * spinSign (σ v)

omit [DecidableEq V] in
theorem isingNeighborSum_congr {σ τ : V → Bool} {w : V} (h : ∀ u, G.Adj w u → σ u = τ u) :
    isingNeighborSum G σ w = isingNeighborSum G τ w :=
  Finset.sum_congr rfl fun u hu => by rw [h u ((G.mem_neighborFinset w u).1 hu)]

/-- Updating the spin at `w` changes the Ising energy by
`(spinSign b - spinSign (σ w)) * isingNeighborSum G σ w`. -/
theorem isingEnergy_update_sub (σ : V → Bool) (w : V) (b : Bool) :
    isingEnergy G (Function.update σ w b) - isingEnergy G σ =
      (spinSign b - spinSign (σ w)) * isingNeighborSum G σ w := by
  set τ := Function.update σ w b
  set δ := spinSign b - spinSign (σ w)
  have h1 : ∑ v ∈ G.neighborFinset w, (spinSign (τ w) * spinSign (τ v) -
      spinSign (σ w) * spinSign (σ v)) = δ * isingNeighborSum G σ w := by
    rw [isingNeighborSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvw : v ≠ w := (G.ne_of_adj ((G.mem_neighborFinset w v).1 hv)).symm
    simp only [τ, δ, Function.update_self, Function.update_of_ne hvw]
    ring
  have h2_pt (u : V) (hu : u ∈ Finset.univ.erase w) :
      ∑ v ∈ G.neighborFinset u, (spinSign (τ u) * spinSign (τ v) -
        spinSign (σ u) * spinSign (σ v)) =
      if u ∈ G.neighborFinset w then δ * spinSign (σ u) else 0 := by
    have hτu : τ u = σ u := Function.update_of_ne (Finset.ne_of_mem_erase hu) ..
    split_ifs with hmem
    · have hwu : w ∈ G.neighborFinset u :=
        (G.mem_neighborFinset u w).2 ((G.mem_neighborFinset w u).1 hmem).symm
      rw [Finset.sum_eq_single w (fun v _ hvw => by simp [τ, hτu, Function.update_of_ne hvw])
        (fun h => absurd hwu h)]
      simp only [τ, δ, hτu, Function.update_self]
      ring
    · refine Finset.sum_eq_zero fun v hv => ?_
      have hvw : v ≠ w := fun h =>
        hmem ((G.mem_neighborFinset w u).2 (h ▸ (G.mem_neighborFinset u v).1 hv).symm)
      simp [τ, hτu, Function.update_of_ne hvw]
  have h2 : ∑ u ∈ Finset.univ.erase w, ∑ v ∈ G.neighborFinset u,
      (spinSign (τ u) * spinSign (τ v) - spinSign (σ u) * spinSign (σ v)) =
      δ * isingNeighborSum G σ w := by
    rw [Finset.sum_congr rfl h2_pt, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      isingNeighborSum, Finset.mul_sum]
    refine Finset.sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true, and_iff_right_iff_imp]
    exact fun hu => (G.ne_of_adj ((G.mem_neighborFinset w u).1 hu)).symm
  rw [isingEnergy, isingEnergy, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), h1, h2]
  ring

private theorem isingPartition_pos (β : ℝ) :
    0 < ∑ τ : V → Bool, Real.exp (β * isingEnergy G τ) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩

/-- The Ising model Gibbs distribution on `G` at inverse temperature `β`:
`μ(σ) = Z(β)⁻¹ exp(β · isingEnergy G σ)` ([LevinPeres2017], Section 3.3.5 `(3.9)`–`(3.10)`,
printed p. 44 / PDF p. 60, and unnumbered on Chapter 15, printed p. 215 / PDF p. 231; since
`isingEnergy G σ = -H(σ)`, this matches `Z(β)⁻¹ exp(-β H(σ))` identically). -/
noncomputable def isingGibbs (β : ℝ) : PMF (V → Bool) :=
  let Z : ℝ := ∑ σ : V → Bool, Real.exp (β * isingEnergy G σ)
  PMF.ofFintype (fun σ => ENNReal.ofReal (Real.exp (β * isingEnergy G σ) / Z)) (by
    have hZ : 0 < Z := isingPartition_pos G β
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => div_nonneg (Real.exp_pos _).le hZ.le),
      ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one])

theorem isingGibbs_apply (β : ℝ) (σ : V → Bool) :
    isingGibbs G β σ =
      ENNReal.ofReal (Real.exp (β * isingEnergy G σ) /
        ∑ τ : V → Bool, Real.exp (β * isingEnergy G τ)) := by
  rw [isingGibbs, PMF.ofFintype_apply]

theorem isingGibbs_apply_toReal (β : ℝ) (σ : V → Bool) :
    (isingGibbs G β σ).toReal =
      Real.exp (β * isingEnergy G σ) / ∑ τ : V → Bool, Real.exp (β * isingEnergy G τ) := by
  rw [isingGibbs_apply,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (isingPartition_pos G β).le)]

theorem isingGibbs_pos (β : ℝ) (σ : V → Bool) : 0 < isingGibbs G β σ := by
  rw [isingGibbs_apply]
  exact ENNReal.ofReal_pos.2 (div_pos (Real.exp_pos _) (isingPartition_pos G β))

omit [DecidableEq V] in
private noncomputable def isingSpinProb (β : ℝ) (σ : V → Bool) (w : V) : unitInterval :=
  ⟨(1 + Real.tanh (β * isingNeighborSum G σ w)) / 2,
    ⟨by linarith [Real.neg_one_lt_tanh (β * isingNeighborSum G σ w)],
     by linarith [Real.tanh_lt_one (β * isingNeighborSum G σ w)]⟩⟩

/-- Single-site heat-bath update at `w` for the Ising model at inverse temperature `β`: redraw
`σ w` as `true` with probability `(1 + tanh (β S_w(σ))) / 2` and `false` with probability
`(1 - tanh (β S_w(σ))) / 2` ([LevinPeres2017], Section 3.3.5 `(3.11)`, printed p. 45 / PDF p. 61,
and Chapter 15 `(15.1)`, printed p. 215 / PDF p. 231). -/
noncomputable def isingUpdate (β : ℝ) (σ : V → Bool) (w : V) : PMF (V → Bool) :=
  (coin (isingSpinProb G β σ w)).map (Function.update σ w)

theorem isingUpdate_apply (β : ℝ) (σ : V → Bool) (w : V) (τ : V → Bool) :
    isingUpdate G β σ w τ =
      if Function.update σ w (τ w) = τ then
        ENNReal.ofReal ((1 + spinSign (τ w) * Real.tanh (β * isingNeighborSum G σ w)) / 2)
      else 0 := by
  rw [isingUpdate, PMF.map_apply, tsum_eq_single (τ w)]
  · rw [coin_apply]
    by_cases hτ : Function.update σ w (τ w) = τ
    · rw [ite_eq_left hτ.symm, ite_eq_left hτ]
      cases τ w
      · simp only [Bool.false_eq_true, ↓reduceIte, isingSpinProb, spinSign_false]
        congr 1
        ring
      · simp only [↓reduceIte, isingSpinProb, spinSign_true, one_mul]
    · simp [hτ, Ne.symm]
  · exact fun b hb => ite_eq_right fun h => hb (by rw [h, Function.update_self])

/-- **Glauber dynamics for the Ising model** ([LevinPeres2017], Section 3.3.5 `(3.12)`, printed
p. 45 / PDF p. 61, and unnumbered on Chapter 15, printed p. 215 / PDF p. 231): choose a vertex
uniformly at random and update its spin from the conditional Gibbs law given its neighbors. -/
noncomputable def glauberIsing [Nonempty V] (β : ℝ) : MarkovChain (V → Bool) where
  step σ := (uniformOfFintype V).bind (isingUpdate G β σ)

theorem glauberIsing_apply [Nonempty V] (β : ℝ) (σ : V → Bool) :
    glauberIsing G β σ = (uniformOfFintype V).bind (isingUpdate G β σ) := by
  rfl

/-! ### Reversibility and stationarity -/

private theorem isingUpdate_balance (β : ℝ) (w : V) (σ τ : V → Bool) :
    isingGibbs G β σ * isingUpdate G β σ w τ = isingGibbs G β τ * isingUpdate G β τ w σ := by
  by_cases hστ : Function.update σ w (τ w) = τ
  · have hτσ : Function.update τ w (σ w) = σ := by
      rw [← hστ, Function.update_idem, Function.update_eq_self]
    have hS : isingNeighborSum G σ w = isingNeighborSum G τ w :=
      isingNeighborSum_congr G fun _ hu => by
        rw [← hστ, Function.update_of_ne (G.ne_of_adj hu).symm]
    have hE : isingEnergy G τ - isingEnergy G σ =
        (spinSign (τ w) - spinSign (σ w)) * isingNeighborSum G σ w := by
      simpa only [hστ] using isingEnergy_update_sub G σ w (τ w)
    have hZ := (isingPartition_pos G β).le
    rw [isingGibbs_apply, isingGibbs_apply, isingUpdate_apply, isingUpdate_apply,
      ite_eq_left hστ, ite_eq_left hτσ, ← hS,
      one_add_spinSign_mul_tanh_div_two, one_add_spinSign_mul_tanh_div_two,
      ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ),
      ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ)]
    congr 1
    rw [div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add]
    congr 2
    linear_combination -β * hE
  · have hτσ : Function.update τ w (σ w) ≠ σ := fun h =>
      hστ (by rw [← h, Function.update_idem, Function.update_eq_self])
    simp [isingUpdate_apply, hστ, hτσ]

/-- **Reversibility** ([LevinPeres2017], Section 3.3.5, printed pp. 44–45 / PDF pp. 60–61):
Glauber dynamics for the Ising model is reversible with respect to `isingGibbs G β` for every
`β : ℝ`. -/
theorem isReversible_glauberIsing [Nonempty V] (β : ℝ) :
    (glauberIsing G β).IsReversible (isingGibbs G β) := by
  intro σ τ
  rw [glauberIsing_apply, glauberIsing_apply, PMF.bind_apply, PMF.bind_apply,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [mul_left_comm, isingUpdate_balance G β w σ τ, mul_left_comm]

/-- The Ising Gibbs distribution is stationary for Glauber dynamics. -/
theorem isStationary_glauberIsing [Nonempty V] (β : ℝ) :
    (glauberIsing G β).IsStationary (isingGibbs G β) :=
  (isReversible_glauberIsing G β).isStationary

/-! ### Path coupling and high-temperature mixing (Levin–Peres Theorem 15.1) -/

private theorem dist_isingSpinProb_eq_half_tanh_sub {β : ℝ} (hβ : 0 ≤ β)
    {σ τ : V → Bool} {v w : V} (hvne : σ v ≠ τ v) (hv : ∀ u, u ≠ v → σ u = τ u)
    (hvw : G.Adj v w) :
    dist (coin (isingSpinProb G β σ w)) (coin (isingSpinProb G β τ w)) =
      (Real.tanh (β * (∑ u ∈ (G.neighborFinset w).erase v, spinSign (σ u) + 1)) -
        Real.tanh (β * (∑ u ∈ (G.neighborFinset w).erase v, spinSign (σ u) - 1))) / 2 := by
  set S₀ := ∑ u ∈ (G.neighborFinset w).erase v, spinSign (σ u)
  have hmem : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).2 hvw.symm
  have hSσ : isingNeighborSum G σ w = S₀ + spinSign (σ v) := by
    rw [isingNeighborSum, ← Finset.add_sum_erase _ _ hmem, add_comm]
  have hSτ : isingNeighborSum G τ w = S₀ + spinSign (τ v) := by
    rw [isingNeighborSum, ← Finset.add_sum_erase _ _ hmem, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun u hu => by rw [hv u (Finset.ne_of_mem_erase hu)]
  rw [dist_bool, coin_apply_toReal, coin_apply_toReal]
  simp only [↓reduceIte, isingSpinProb, hSσ, hSτ]
  rw [show (1 + Real.tanh (β * (S₀ + spinSign (σ v)))) / 2 -
        (1 + Real.tanh (β * (S₀ + spinSign (τ v)))) / 2 =
        (Real.tanh (β * (S₀ + spinSign (σ v))) - Real.tanh (β * (S₀ + spinSign (τ v)))) / 2 by
      ring, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  congr 1
  have hnn := tanh_sub_tanh_nonneg hβ S₀
  cases hσv : σ v <;> cases hτv : τ v
  · exact absurd (hσv.trans hτv.symm) hvne
  · simp only [spinSign_false, spinSign_true]
    rw [show S₀ + -1 = S₀ - 1 by ring, abs_sub_comm, abs_of_nonneg hnn]
  · simp only [spinSign_true, spinSign_false]
    rw [show S₀ + -1 = S₀ - 1 by ring, abs_of_nonneg hnn]
  · exact absurd (hσv.trans hτv.symm) hvne

omit [DecidableEq V] in
private theorem sum_dist_isingSpinProb_le {β : ℝ} {σ τ : V → Bool}
    (hστ : hammingDist σ τ = 1) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ v, σ v ≠ τ v → (∀ u, u ≠ v → σ u = τ u) → ∀ w, G.Adj v w →
      dist (coin (isingSpinProb G β σ w)) (coin (isingSpinProb G β τ w)) ≤ c) :
    ∑ w : V, dist (coin (isingSpinProb G β σ w)) (coin (isingSpinProb G β τ w)) ≤
      G.maxDegree * c := by
  obtain ⟨v, hvne, hv⟩ := hammingDist_eq_one_iff.1 hστ
  calc ∑ w : V, dist (coin (isingSpinProb G β σ w)) (coin (isingSpinProb G β τ w))
      ≤ ∑ w : V, if G.Adj v w then c else 0 := Finset.sum_le_sum fun w _ => by
        split_ifs with hvw
        · exact hc v hvne hv w hvw
        · have hS := isingNeighborSum_congr G fun u hu => hv u fun h => hvw (h ▸ hu.symm)
          rw [show isingSpinProb G β σ w = isingSpinProb G β τ w from
            Subtype.ext (by simp [isingSpinProb, hS]), dist_self]
    _ = G.degree v * c := by
        rw [← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter, Finset.sum_const,
          SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    _ ≤ G.maxDegree * c := mul_le_mul_of_nonneg_right (mod_cast G.degree_le_maxDegree v) hc0

/-- **One-step contraction for Ising Glauber dynamics** ([LevinPeres2017], proof of Theorem
15.1(i), printed pp. 216–217 / PDF pp. 232–233): for `0 ≤ β`, two spin configurations at Hamming
distance one admit a coupling of one Glauber step under which the expected Hamming distance is at
most `1 - (1 - Δ tanh β) / n`. -/
theorem exists_coupling_glauberIsing [Nonempty V] {β : ℝ} (hβ : 0 ≤ β)
    {σ τ : V → Bool} (hστ : hammingDist σ τ = 1) :
    ∃ ω : PMF ((V → Bool) × (V → Bool)),
      ω.map Prod.fst = glauberIsing G β σ ∧ ω.map Prod.snd = glauberIsing G β τ ∧
      ∑ p, (ω p).toReal * (hammingDist p.1 p.2 : ℝ) ≤
        (1 - (1 - G.maxDegree * Real.tanh β) / Fintype.card V) * (hammingDist σ τ : ℝ) := by
  have h := exists_coupling_singleSiteUpdate Finset.univ_nonempty
    (fun w => coin (isingSpinProb G β σ w)) (fun w => coin (isingSpinProb G β τ w))
    hστ (by simp) (sum_dist_isingSpinProb_le G hστ (Cslib.ForMathlib.Real.tanh_nonneg_iff.2 hβ)
      fun v hvne hv w hvw => by
        rw [dist_isingSpinProb_eq_half_tanh_sub G hβ hvne hv hvw]
        linarith [tanh_sub_tanh_le_two_mul_tanh hβ
          (∑ u ∈ (G.neighborFinset w).erase v, spinSign (σ u))])
  rwa [Finset.card_univ] at h

/-- **Sharpened one-step contraction on even-degree graphs** ([LevinPeres2017], proof of Theorem
15.1(ii), printed p. 217 / PDF p. 233): if every vertex of `G` has even degree and `0 ≤ β`, then
one Glauber step contracts Hamming distance to at most `1 - (1 - (Δ / 2) tanh (2 β)) / n`. -/
theorem exists_coupling_glauberIsing_of_even_degree [Nonempty V]
    (heven : ∀ w, Even (G.degree w)) {β : ℝ} (hβ : 0 ≤ β) {σ τ : V → Bool}
    (hστ : hammingDist σ τ = 1) :
    ∃ ω : PMF ((V → Bool) × (V → Bool)),
      ω.map Prod.fst = glauberIsing G β σ ∧ ω.map Prod.snd = glauberIsing G β τ ∧
      ∑ p, (ω p).toReal * (hammingDist p.1 p.2 : ℝ) ≤
        (1 - (1 - (G.maxDegree : ℝ) / 2 * Real.tanh (2 * β)) / Fintype.card V) *
          (hammingDist σ τ : ℝ) := by
  have hB : ∑ w : V, dist (coin (isingSpinProb G β σ w)) (coin (isingSpinProb G β τ w)) ≤
      (G.maxDegree : ℝ) / 2 * Real.tanh (2 * β) := by
    refine (sum_dist_isingSpinProb_le G hστ (c := Real.tanh (2 * β) / 2)
      (div_nonneg (Cslib.ForMathlib.Real.tanh_nonneg_iff.2 (by linarith)) two_pos.le)
      fun v hvne hv w hvw => ?_).trans_eq (by ring)
    rw [dist_isingSpinProb_eq_half_tanh_sub G hβ hvne hv hvw]
    have hmem : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).2 hvw.symm
    have hpos : 0 < G.degree w :=
      G.card_neighborFinset_eq_degree w ▸ Finset.card_pos.2 ⟨v, hmem⟩
    obtain ⟨k, hk⟩ := heven w
    have hodd : Odd ((G.neighborFinset w).erase v).card := by
      rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree]
      exact ⟨k - 1, by omega⟩
    linarith [tanh_sub_tanh_le_tanh_two_mul hβ (one_le_abs_sum_spinSign_of_odd hodd σ)]
  have h := exists_coupling_singleSiteUpdate Finset.univ_nonempty
    (fun w => coin (isingSpinProb G β σ w)) (fun w => coin (isingSpinProb G β τ w))
    hστ (by simp) hB
  rwa [Finset.card_univ] at h

/-- **Path coupling distance bound for Ising Glauber dynamics** ([LevinPeres2017], Theorem
15.1(i), `(15.3)`, printed p. 216 / PDF p. 232; proof printed pp. 216-217 / PDF pp. 232-233): for
`0 ≤ β`, `d(t) ≤ (1 - (1 - Δ tanh β) / n) ^ t * n`. -/
theorem distToStationary_glauberIsing_le [Nonempty V] {β : ℝ} (hβ : 0 ≤ β)
    (t : ℕ) :
    (glauberIsing G β).distToStationary (isingGibbs G β) t ≤
      (1 - (1 - G.maxDegree * Real.tanh β) / Fintype.card V) ^ t * Fintype.card V :=
  (isStationary_glauberIsing G β).distToStationary_le_of_hammingCoupling
    ((sub_le_self _ (mul_nonneg (Nat.cast_nonneg _)
      (Cslib.ForMathlib.Real.tanh_nonneg_iff.2 hβ))).trans (mod_cast Fintype.card_pos))
    (fun _ _ hxy => exists_coupling_glauberIsing G hβ hxy) t

/-- **High-temperature rapid mixing of Ising Glauber dynamics** ([LevinPeres2017], Theorem
15.1(i), `(15.4)`, printed p. 216 / PDF p. 232; the relaxation-time bound `(15.2)` on printed
p. 215 / PDF p. 231 is not formalized here): for a finite graph with `n` vertices and maximum
degree `Δ`, if `0 ≤ β` and `Δ tanh β < 1`, then
`t_mix(ε) ≤ ⌈(1 / (1 - Δ tanh β)) n (log n - log ε)⌉`. -/
theorem mixingTime_glauberIsing_le [Nonempty V] {β : ℝ} (hβ : 0 ≤ β)
    (hΔ : (G.maxDegree : ℝ) * Real.tanh β < 1) {ε : ℝ} (hε : 0 < ε) :
    (glauberIsing G β).mixingTime (isingGibbs G β) ε ≤
      (⌈(1 / (1 - G.maxDegree * Real.tanh β)) * Fintype.card V *
        (Real.log (Fintype.card V) - Real.log ε)⌉₊ : ℕ) :=
  (isStationary_glauberIsing G β).mixingTime_le_of_hammingCoupling (sub_pos.2 hΔ)
    (fun _ _ hxy => exists_coupling_glauberIsing G hβ hxy) hε

/-- **Sharpened path coupling distance bound on even-degree graphs** ([LevinPeres2017], Theorem
15.1(ii), `(15.6)`, printed p. 216 / PDF p. 232): if every vertex has even degree and `0 ≤ β`,
then `d(t) ≤ (1 - (1 - (Δ / 2) tanh (2 β)) / n) ^ t * n`. -/
theorem distToStationary_glauberIsing_le_of_even_degree [Nonempty V]
    (heven : ∀ w, Even (G.degree w)) {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) :
    (glauberIsing G β).distToStationary (isingGibbs G β) t ≤
      (1 - (1 - (G.maxDegree : ℝ) / 2 * Real.tanh (2 * β)) / Fintype.card V) ^ t *
        Fintype.card V :=
  (isStationary_glauberIsing G β).distToStationary_le_of_hammingCoupling
    ((sub_le_self _ (mul_nonneg (div_nonneg (Nat.cast_nonneg _) two_pos.le)
      (Cslib.ForMathlib.Real.tanh_nonneg_iff.2 (by linarith)))).trans
      (mod_cast Fintype.card_pos))
    (fun _ _ hxy => exists_coupling_glauberIsing_of_even_degree G heven hβ hxy) t

/-- **Sharpened rapid mixing on even-degree graphs** ([LevinPeres2017], Theorem 15.1(ii),
`(15.7)`, printed p. 216 / PDF p. 232; the relaxation-time bound `(15.5)` is not formalized here):
if every vertex has even degree, `0 ≤ β`, and `(Δ / 2) tanh (2 β) < 1`, then
`t_mix(ε) ≤ ⌈(1 / (1 - (Δ / 2) tanh (2 β))) n (log n - log ε)⌉`. -/
theorem mixingTime_glauberIsing_le_of_even_degree [Nonempty V]
    (heven : ∀ w, Even (G.degree w)) {β : ℝ} (hβ : 0 ≤ β)
    (hΔ : (G.maxDegree : ℝ) / 2 * Real.tanh (2 * β) < 1) {ε : ℝ} (hε : 0 < ε) :
    (glauberIsing G β).mixingTime (isingGibbs G β) ε ≤
      (⌈(1 / (1 - (G.maxDegree : ℝ) / 2 * Real.tanh (2 * β))) * Fintype.card V *
        (Real.log (Fintype.card V) - Real.log ε)⌉₊ : ℕ) :=
  (isStationary_glauberIsing G β).mixingTime_le_of_hammingCoupling (sub_pos.2 hΔ)
    (fun _ _ hxy => exists_coupling_glauberIsing_of_even_degree G heven hβ hxy) hε

end Ising

/-! ### Concrete non-vacuity and interface witnesses (`K₂` and `K₃`) -/

-- On `K₂` (`completeGraph (Fin 2)`): aligned spins have alignment sum `1`, anti-aligned spins
-- have alignment sum `-1`, the evaluation interface (`isingGibbs_apply`, `isingGibbs_apply_toReal`,
-- `isingGibbs_pos`, `isingUpdate_apply`, `glauberIsing_apply`) evaluates directly at `β = 0`, and
-- Glauber dynamics is reversible for every `β : ℝ`.
private example (β : ℝ) :
    isingEnergy (SimpleGraph.completeGraph (Fin 2)) (fun _ => true) = 1 ∧
      isingEnergy (SimpleGraph.completeGraph (Fin 2)) (fun i => i == 0) = -1 ∧
      0 < isingGibbs (SimpleGraph.completeGraph (Fin 2)) β (fun _ => true) ∧
      isingGibbs (SimpleGraph.completeGraph (Fin 2)) 0 (fun _ => true) =
        ENNReal.ofReal (1 / 4) ∧
      (isingGibbs (SimpleGraph.completeGraph (Fin 2)) 0 (fun _ => true)).toReal = 1 / 4 ∧
      isingUpdate (SimpleGraph.completeGraph (Fin 2)) 0 (fun _ => true) 0 (fun _ => true) =
        ENNReal.ofReal (1 / 2) ∧
      glauberIsing (SimpleGraph.completeGraph (Fin 2)) β (fun _ => true) =
        (uniformOfFintype (Fin 2)).bind
          (isingUpdate (SimpleGraph.completeGraph (Fin 2)) β (fun _ => true)) ∧
      (glauberIsing (SimpleGraph.completeGraph (Fin 2)) β).IsReversible
        (isingGibbs (SimpleGraph.completeGraph (Fin 2)) β) := by
  have h0 : (SimpleGraph.completeGraph (Fin 2)).neighborFinset 0 = {1} := by decide
  have h1 : (SimpleGraph.completeGraph (Fin 2)).neighborFinset 1 = {0} := by decide
  refine ⟨?_, ?_, isingGibbs_pos _ β _, ?_, ?_, ?_, glauberIsing_apply _ β _,
    isReversible_glauberIsing _ β⟩
  · rw [isingEnergy, Fin.sum_univ_two, h0, h1, Finset.sum_singleton, Finset.sum_singleton]
    norm_num [spinSign]
  · rw [isingEnergy, Fin.sum_univ_two, h0, h1, Finset.sum_singleton, Finset.sum_singleton,
      show ((0 : Fin 2) == 0) = true by rfl, show ((1 : Fin 2) == 0) = false by rfl]
    norm_num [spinSign]
  · rw [isingGibbs_apply]
    simp
  · rw [isingGibbs_apply_toReal]
    simp
  · rw [isingUpdate_apply]
    simp [Real.tanh_zero]

-- On `K₂`, `Δ = 1`, so `mixingTime_glauberIsing_le` applies at every `β ≥ 0` (since `tanh β < 1`).
private example {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) :
    (glauberIsing (SimpleGraph.completeGraph (Fin 2)) β).mixingTime
        (isingGibbs (SimpleGraph.completeGraph (Fin 2)) β) ε ≤
      (⌈(1 / (1 - Real.tanh β)) * 2 * (Real.log 2 - Real.log ε)⌉₊ : ℕ) := by
  have hΔ : (SimpleGraph.completeGraph (Fin 2)).maxDegree = 1 := by decide
  have h := mixingTime_glauberIsing_le (SimpleGraph.completeGraph (Fin 2)) hβ
    (by rw [hΔ]; simpa using Real.tanh_lt_one β) hε
  simpa [hΔ] using h

-- On the 3-cycle `K₃ = completeGraph (Fin 3)`, every vertex has even degree `2` (`Δ = 2`).
-- At `β = 1 / 4`, the general bound (`mixingTime_glauberIsing_le`) applies; at `β = 1`,
-- `Δ * β = 2` exceeds `1`, yet the sharper even-degree bound
-- (`mixingTime_glauberIsing_le_of_even_degree`) still applies since `tanh 2 < 1`.
private example {ε : ℝ} (hε : 0 < ε) :
    (glauberIsing (SimpleGraph.completeGraph (Fin 3)) (1 / 4)).mixingTime
        (isingGibbs (SimpleGraph.completeGraph (Fin 3)) (1 / 4)) ε ≤
      (⌈(1 / (1 - 2 * Real.tanh (1 / 4))) * 3 * (Real.log 3 - Real.log ε)⌉₊ : ℕ) ∧
    (glauberIsing (SimpleGraph.completeGraph (Fin 3)) 1).mixingTime
        (isingGibbs (SimpleGraph.completeGraph (Fin 3)) 1) ε ≤
      (⌈(1 / (1 - Real.tanh 2)) * 3 * (Real.log 3 - Real.log ε)⌉₊ : ℕ) := by
  have hΔ : (SimpleGraph.completeGraph (Fin 3)).maxDegree = 2 := by decide
  have heven : ∀ w : Fin 3, Even ((SimpleGraph.completeGraph (Fin 3)).degree w) := by decide
  refine ⟨?_, ?_⟩
  · have ht : Real.tanh (1 / 4) ≤ 1 / 4 := Cslib.ForMathlib.Real.tanh_le_self (by norm_num)
    have h := mixingTime_glauberIsing_le (SimpleGraph.completeGraph (Fin 3)) (β := 1 / 4)
      (by norm_num) (by rw [hΔ]; norm_num; linarith) hε
    simpa [hΔ] using h
  · have h := mixingTime_glauberIsing_le_of_even_degree (SimpleGraph.completeGraph (Fin 3))
      heven (β := 1) (by norm_num)
      (by rw [hΔ]; norm_num; exact Real.tanh_lt_one 2) hε
    simpa [hΔ] using h

end Cslib.Probability.MarkovChain
