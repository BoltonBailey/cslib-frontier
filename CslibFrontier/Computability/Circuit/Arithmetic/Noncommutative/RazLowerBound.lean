/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.CirclePricing
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Gradient
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Determinant
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Cube
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.OfWirePrice
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional steps toward Raz's exponential non-commutative circuit lower bounds

This module builds conditional circuit lower-bound steps toward `#18364` (following Ran Raz,
*Exponential Lower Bounds for Non-Commutative Circuits* ([Raz2026NonCommutative], §§1 and
5.4–5.5, pp. 1–2 and 16–18)), parameterized by an explicit 2D Euclidean wire-pricing hypothesis
`IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)` (or a supplied
`SpectralSpace K (EuclideanSpace ℝ (Fin 2))`) standing for the 2D Euclidean Pricing Theorem of
[OpenAI2026EuclideanSpectrum, Theorem 1.1] tracked in `#8623`. It combines the circle-pricing
engine of `CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.CirclePricing` with the
unconditional multiplication-gate interval decomposition and permanent/determinant block
projections of
`CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.IntervalDecomposition`:

1. **Conditional steps toward Theorem 3 (`doubled`, cf. [Raz2026NonCommutative], §5.4,
   pp. 16–17)**:
   * From any `S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))` or
     `IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)` (via
     `SpectralSpace.nonempty_iff_isPrice`), every general non-commutative arithmetic circuit
     `c : Circuit (arithSignature K) n 1` computing `doubled K (Fin n) k` (`k ≥ 2`, `n ≥ 1`)
     satisfies `n ^ (k / 3) / k ^ (6 * π) ≤ c.program.cost ArithOp.mulCost`
     (`mulCost_lower_bound_doubled_of_spectralSpace`, `mulCost_lower_bound_doubled_of_isPrice`).
   * `rpow_div_seven_le_mulCost_doubled_of_isPrice`: uniformly over all fields `K` satisfying 2D
     Euclidean pricing, all `n ≥ 2`, and all `k ≥ 2600000`,
     `n ^ (2 * k / 7) ≤ c.program.cost ArithOp.mulCost`.
   * `exists_const_rpow_le_size_doubled_of_isPrice`: there exists a single universal constant
     `α > 0` (independent of `K`, `n`, `k`) such that whenever 2D Euclidean pricing holds over `K`,
     all `n ≥ 2` and `k ≥ 1` satisfy `n ^ (α * (2 * k)) ≤ c.size`.
2. **Conditional steps toward Theorem 4 (`noncommPermanent` and `cayleyDeterminant`, cf.
   [Raz2026NonCommutative], §5.5, pp. 17–18)**:
   * Over every field `K` (including `char K = 2`) satisfying 2D Euclidean pricing, every circuit
     computing `noncommPermanent K N` or `cayleyDeterminant K N` satisfies explicit closed-form
     bounds for all `N ≥ 4` (`size_lower_bound_noncommPermanent_of_isPrice`,
     `size_lower_bound_cayleyDeterminant_of_isPrice`), `2 ^ (N / 7) ≤ c.size` for all even and odd
     `N ≥ 6000000` (`two_rpow_div_seven_le_size_noncommPermanent_of_isPrice`,
     `two_rpow_div_seven_le_size_cayleyDeterminant_of_isPrice`), and a uniform all-`N` (`N ≥ 2`)
     exponential lower bound `2 ^ (α * N) ≤ c.size`
     (`exists_const_two_rpow_le_size_noncommPermanent_of_isPrice`,
     `exists_const_two_rpow_le_size_cayleyDeterminant_of_isPrice`).
3. **Unconditional free non-commutative ring reduction and conditional corollaries (cf.
   [Raz2026NonCommutative], Abstract and §1, pp. 1–2)**:
   * `exists_scalar_circuit_of_freeAlgebra_eval`: unconditionally over any `[CommSemiring K]` and
     `[Infinite Z]`, every circuit `c : Circuit (arithSignature (FreeAlgebra K Z)) n 1` computing
     `x ↦ FreeAlgebra.lift K x f` translates gate-for-gate via `Circuit.mapOp` into a
     scalar-constant circuit `c' : Circuit (arithSignature K) n 1` with
     `c'.noncommPolynomial 0 = f`, `c'.size = c.size`, and
     `c'.program.cost ArithOp.mulCost = c.program.cost ArithOp.mulCost`.
   * Conditional corollaries lift the `IsPrice`-conditional bounds to circuits over
     `FreeAlgebra K Z` (`exists_const_rpow_le_size_doubled_freeAlgebra_of_isPrice`,
     `exists_const_two_rpow_le_size_noncommPermanent_freeAlgebra_of_isPrice`,
     `exists_const_two_rpow_le_size_cayleyDeterminant_freeAlgebra_of_isPrice`).
4. **Original unconditional `TwoCases` dichotomy (`raz_lower_bounds_or_contractingCase`)**:
   * Combining `Separation.TwoCases.flatCase_or_contractingCase` ([AnthropicVPVNP2026]) with the
     conditional steps above yields an original unconditional dichotomy: there exists a single
     universal constant `α > 0` such that over every field `K`, either
     `Separation.TwoCases.ContractingCase K` holds, or all three exponential circuit-size lower
     bounds (`doubled`, `noncommPermanent`, `cayleyDeterminant`) hold over `K`.

## Scope and hypotheses

* **Unfinished pricing dependency (`#8623`, `#18364`):** Raz (§4, Theorem 1, p. 10) invokes the 2D
  Euclidean Pricing Theorem of [OpenAI2026EuclideanSpectrum, Theorem 1.1], asserting
  `IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)` over every field `K`.
  That theorem is not yet proved unconditionally in this library (tracked in `#8623`), so all
  `IsPrice`-dependent theorems here are conditional steps toward `#18364` rather than unconditional
  endpoints. Once `#8623` establishes `IsPrice K dist` (or `¬ ContractingCase K`) unconditionally,
  each `_of_isPrice` theorem specializes unconditionally with zero changes.
* **Arithmetic circuit convention (`arithSignature K`):** Circuits are over
  `Cslib.Circuits.arithSignature K`, where additions and multiplications have fan-in `2`, field
  constants are `0`-ary gates counted in `c.size`, and there are no free scalar-weighted edges (so
  `ArithOp.mulCost` charges scalar multiplications as well as variable multiplications).
  [Raz2026NonCommutative] states bounds for fan-in-2 arithmetic circuits with scalar-weighted edges
  (which embed into `arithSignature K` with at most a constant-factor blowup in gate count).

## Main results

* `Cslib.Circuits.Arithmetic.mulCost_lower_bound_doubled_of_spectralSpace`,
  `Cslib.Circuits.Arithmetic.mulCost_lower_bound_doubled_of_isPrice`,
  `Cslib.Circuits.Arithmetic.rpow_div_seven_le_mulCost_doubled_of_isPrice`,
  `Cslib.Circuits.Arithmetic.exists_const_rpow_le_size_doubled_of_isPrice`: conditional steps
  toward Theorem 3 (`doubled`).
* `Cslib.Circuits.Arithmetic.size_lower_bound_noncommPermanent_of_isPrice`,
  `Cslib.Circuits.Arithmetic.size_lower_bound_cayleyDeterminant_of_isPrice`,
  `Cslib.Circuits.Arithmetic.two_rpow_div_seven_le_size_noncommPermanent_of_isPrice`,
  `Cslib.Circuits.Arithmetic.two_rpow_div_seven_le_size_cayleyDeterminant_of_isPrice`,
  `Cslib.Circuits.Arithmetic.exists_const_two_rpow_le_size_noncommPermanent_of_isPrice`,
  `Cslib.Circuits.Arithmetic.exists_const_two_rpow_le_size_cayleyDeterminant_of_isPrice`:
  conditional steps toward Theorem 4 (`noncommPermanent` and `cayleyDeterminant`).
* `Cslib.Circuits.Arithmetic.exists_scalar_circuit_of_freeAlgebra_eval`: unconditional free-ring
  constant elimination.
* Conditional free non-commutative ring lower-bound steps:
  `Cslib.Circuits.Arithmetic.exists_const_rpow_le_size_doubled_freeAlgebra_of_isPrice`,
  `Cslib.Circuits.Arithmetic.exists_const_two_rpow_le_size_noncommPermanent_freeAlgebra_of_isPrice`,
  `Cslib.Circuits.Arithmetic.exists_const_two_rpow_le_size_cayleyDeterminant_freeAlgebra_of_isPrice`
  (conditional on 2D Euclidean pricing).
* `Cslib.Circuits.Arithmetic.raz_lower_bounds_or_contractingCase`: original unconditional
  `TwoCases` dichotomy.

## References

* [R. Raz, *Exponential Lower Bounds for Non-Commutative Circuits*][Raz2026NonCommutative],
  arXiv:2612.06725v2 (Dec 2026) / ECCC TR26-359, §§1 and 5.4–5.5, pp. 1–2 and 16–18.
* [Anthropic, *VP ≠ VNP over every field*][AnthropicVPVNP2026] (for
  `Separation.TwoCases.flatCase_or_contractingCase` used in `raz_lower_bounds_or_contractingCase`).
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset FreeAlgebra Cslib.PartyTensor

/-! ### Internal circuit-size and support helpers -/

section CircuitHelpers

private theorem cost_mulCost_le_size {K : Type*} {n m : ℕ} (c : Circuit (arithSignature K) n m) :
    c.program.cost ArithOp.mulCost ≤ c.size :=
  Nat.le_of_add_left_le (Program.cost_addCost_add_cost_mulCost_le c.program)

private theorem lift_monomial_eq_list_prod {K Z A : Type*} [CommSemiring K] [Semiring A]
    [Algebra K A] (φ : FreeAlgebra K Z →ₐ[K] A) (w : FreeMonoid Z) :
    φ (FreeMonoid.lift (ι K) w) = (w.toList.map fun z => φ (ι K z)).prod := by
  have h := congrArg (fun ψ : FreeMonoid Z →* A => ψ w)
    (FreeMonoid.hom_eq
      (f := φ.toMonoidHom.comp (FreeMonoid.lift (ι K)))
      (g := FreeMonoid.lift fun z => φ (ι K z)) fun z => by simp)
  simpa [FreeMonoid.lift_apply] using h

private theorem doubled_eq_sum {K : Type*} [CommSemiring K] {n k : ℕ} :
    doubled K (Fin n) k =
      ∑ u : Fin k → Fin n,
        FreeMonoid.lift (ι K) (FreeMonoid.ofFn u * FreeMonoid.ofFn u) := by
  refine ext_coeff fun w => ?_
  rw [map_sum]
  by_cases hlen : w.toList.length = k + k
  · obtain ⟨v, rfl⟩ := FreeMonoid.exists_ofFn_eq w hlen
    let a : Fin k → Fin n := fun i => v (Fin.castAdd k i)
    let b : Fin k → Fin n := fun i => v (Fin.natAdd k i)
    have hv : FreeMonoid.ofFn v = FreeMonoid.ofFn a * FreeMonoid.ofFn b := by
      rw [FreeMonoid.ofFn_mul_ofFn]
      exact congrArg FreeMonoid.ofFn (funext fun i => Fin.addCases
        (fun j => by simp [a]) (fun j => by rw [Fin.append_right]) i)
    rw [hv, coeff_doubled, sum_eq_single a]
    · rw [coeff_lift_ι]
      split_ifs with hab
      · simp [hab]
      · exact (Finsupp.single_eq_of_ne' fun h => hab (FreeMonoid.ofFn_mul_ofFn_injective h).2).symm
    · exact fun u _ hua => by
        rw [coeff_lift_ι]
        exact Finsupp.single_eq_of_ne' fun h => hua (FreeMonoid.ofFn_mul_ofFn_injective h).1
    · simp
  · rw [(isHomogeneous_doubled (K := K) (X := Fin n) (m := k)).coeff_eq_zero hlen]
    exact (sum_eq_zero fun u _ =>
      (isHomogeneous_lift_ι (R := K) (FreeMonoid.ofFn u * FreeMonoid.ofFn u)).coeff_eq_zero
        (by simpa [FreeMonoid.toList_mul] using hlen)).symm

private theorem le_size_add_one_of_doubled {K : Type*} [CommSemiring K] [Nontrivial K]
    {n k : ℕ} (hk : 1 ≤ k) (c : Circuit (arithSignature K) n 1)
    (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) :
    n ≤ 1 + c.size := by
  classical
  let target : (Fin n → K) → Fin 1 → K := fun x _ => FreeAlgebra.lift K x (doubled K (Fin n) k)
  have hcomp : c.Computes (arithInterpretation K) target := fun x => funext fun o => by
    dsimp only [target]
    rw [Subsingleton.elim o 0, ← hc, c.lift_noncommPolynomial x 0]
    rfl
  have hess : ∀ i ∈ (univ : Finset (Fin n)), EssentialAt target i := fun i _ => by
    refine ⟨0, Pi.single i 1, fun j hji => by simp [Pi.single_eq_of_ne hji], fun heq => ?_⟩
    have hval := congrFun heq 0
    dsimp only [target] at hval
    rw [doubled_eq_sum, map_sum, map_sum] at hval
    have h0 : ∑ u : Fin k → Fin n,
        FreeAlgebra.lift K (0 : Fin n → K)
          (FreeMonoid.lift (ι K) (FreeMonoid.ofFn u * FreeMonoid.ofFn u)) = 0 :=
      sum_eq_zero fun u _ => by
        rw [lift_monomial_eq_list_prod]
        refine List.prod_eq_zero (List.mem_map.mpr ⟨u ⟨0, hk⟩, ?_, by simp⟩)
        simp [FreeMonoid.ofFn]
    have h1 : ∑ u : Fin k → Fin n,
        FreeAlgebra.lift K (Pi.single i (1 : K))
          (FreeMonoid.lift (ι K) (FreeMonoid.ofFn u * FreeMonoid.ofFn u)) = 1 := by
      rw [sum_eq_single (fun _ : Fin k => i)]
      · rw [lift_monomial_eq_list_prod]
        refine List.prod_eq_one fun a ha => ?_
        rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
        have hji : j = i := (by simpa [FreeMonoid.ofFn] using hj : ¬k = 0 ∧ j = i).2
        simp [hji]
      · intro u _ hne
        obtain ⟨r, hr⟩ : ∃ r : Fin k, u r ≠ i := by
          by_contra h
          push Not at h
          exact hne (funext h)
        rw [lift_monomial_eq_list_prod]
        refine List.prod_eq_zero (List.mem_map.mpr ⟨u r, ?_, by simp [Pi.single_eq_of_ne hr]⟩)
        simp [FreeMonoid.ofFn]
      · simp
    rw [h0, h1] at hval
    exact zero_ne_one hval
  simpa using c.essential_le_size hcomp hess c.fanInAtMost_two_arith

private theorem ofFn_const_two_mul {X : Type*} {k : ℕ} (a : X) :
    FreeMonoid.ofFn (fun _ : Fin (2 * k) => a) =
      FreeMonoid.ofFn (fun _ : Fin k => a) * FreeMonoid.ofFn (fun _ : Fin k => a) := by
  simp only [FreeMonoid.ofFn, ← FreeMonoid.ofList_append]
  congr 1
  refine List.ext_getElem (by simp; omega) fun t ht _ => ?_
  simp only [List.length_ofFn] at ht
  by_cases htk : t < k
  · rw [List.getElem_ofFn, List.getElem_append_left (by simp [htk]), List.getElem_ofFn]
  · rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega), List.getElem_ofFn]

private theorem two_le_size_of_two_distinct_coeffs {K : Type} [CommSemiring K]
    {q d : ℕ} (hd : 2 ≤ d) (c : Circuit (arithSignature K) q 1)
    {w₁ w₂ : Fin d → Fin q} (hne : w₁ ≠ w₂)
    (h₁ : coeff (FreeMonoid.ofFn w₁) (c.noncommPolynomial 0) ≠ 0)
    (h₂ : coeff (FreeMonoid.ofFn w₂) (c.noncommPolynomial 0) ≠ 0) :
    2 ≤ c.size := by
  have hmul : 1 ≤ c.program.cost ArithOp.mulCost :=
    one_le_cost_mulCost_of_coeff_ne_zero hd c h₁
  have h1 : 1 ≤ c.size := hmul.trans (cost_mulCost_le_size c)
  by_contra hlt
  have hsz : c.size = 1 := by omega
  rcases c with ⟨prog, outs⟩
  dsimp only at hsz hmul h₁ h₂
  subst hsz
  rcases prog with _ | ⟨p, ⟨op, wires⟩⟩
  cases p
  have hop : op = .mul := by
    cases op with
    | mul => rfl
    | add | const _ => simp [Program.cost_gate, ArithOp.mulCost] at hmul
  subst hop
  cases ho : outs 0 with
  | input i =>
    have hpoly : ({ program := Program.empty.gate ⟨.mul, wires⟩, outputs := outs } :
        Circuit (arithSignature K) q 1).noncommPolynomial 0 = ι K i := by
      simp [Circuit.noncommPolynomial_eq_eval, Circuit.eval, ho]
    rw [hpoly, coeff_ι] at h₁
    exact h₁ (Finsupp.single_eq_of_ne' fun heq => by
      have := congrArg (fun z => z.toList.length) heq
      simp at this
      omega)
  | gate g =>
    cases hw0 : wires 0 with
    | gate j => exact Fin.elim0 j
    | input a =>
      cases hw1 : wires 1 with
      | gate j => exact Fin.elim0 j
      | input b =>
        have hpoly : ({ program := Program.empty.gate ⟨.mul, wires⟩, outputs := outs } :
            Circuit (arithSignature K) q 1).noncommPolynomial 0 =
            FreeMonoid.lift (ι K) (FreeMonoid.of a * FreeMonoid.of b) := by
          rw [Circuit.noncommPolynomial_eq_eval, Circuit.eval, Function.comp_apply]
          dsimp only
          rw [ho, Subsingleton.elim g (Fin.last 0)]
          change (Program.empty.gate ⟨ArithOp.mul, wires⟩).eval
            (arithInterpretationWith K (algebraMap K _)) (ι K) (Fin.last 0) = _
          rw [Program.eval_gate_last]
          simp [Line.eval, hw0, hw1]
        rw [hpoly, coeff_lift_ι] at h₁ h₂
        have heq₁ : FreeMonoid.of a * FreeMonoid.of b = FreeMonoid.ofFn w₁ :=
          by_contra fun h => h₁ (Finsupp.single_eq_of_ne' h)
        have heq₂ : FreeMonoid.of a * FreeMonoid.of b = FreeMonoid.ofFn w₂ :=
          by_contra fun h => h₂ (Finsupp.single_eq_of_ne' h)
        exact hne (FreeMonoid.ofFn_inj.mp (heq₁.symm.trans heq₂))

private theorem two_le_size_of_doubled {K : Type} [CommSemiring K] [Nontrivial K]
    {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (c : Circuit (arithSignature K) n 1)
    (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) : 2 ≤ c.size := by
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨1, by omega⟩
  refine two_le_size_of_two_distinct_coeffs (d := 2 * k) (by omega) c
    (w₁ := fun _ => a₀) (w₂ := fun _ => a₁) ?_ ?_ ?_
  · intro heq
    have := congrArg Fin.val (congrFun heq ⟨0, by omega⟩)
    dsimp [a₀, a₁] at this
    omega
  · rw [hc, ofFn_const_two_mul, coeff_doubled, ite_eq_left rfl]; exact one_ne_zero
  · rw [hc, ofFn_const_two_mul, coeff_doubled, ite_eq_left rfl]; exact one_ne_zero

private theorem permWord_one_ne_swap {N : ℕ} (hN : 2 ≤ N) :
    permWord (1 : Equiv.Perm (Fin N)) ≠ permWord (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  intro h
  have h1 := permWord_injective h
  have := congrArg Fin.val (Equiv.congr_fun h1 ⟨0, by omega⟩)
  simp at this

private theorem two_le_size_of_noncommPermanent {K : Type} [CommRing K] [Nontrivial K]
    {N : ℕ} (hN : 2 ≤ N) (c : Circuit (arithSignature K) (N * N) 1)
    (hc : c.noncommPolynomial 0 = noncommPermanent K N) : 2 ≤ c.size :=
  two_le_size_of_two_distinct_coeffs hN c (permWord_one_ne_swap hN)
    (by rw [hc, coeff_noncommPermanent_permWord]; exact one_ne_zero)
    (by rw [hc, coeff_noncommPermanent_permWord]; exact one_ne_zero)

private theorem two_le_size_of_cayleyDeterminant {K : Type} [CommRing K] [Nontrivial K]
    {N : ℕ} (hN : 2 ≤ N) (c : Circuit (arithSignature K) (N * N) 1)
    (hc : c.noncommPolynomial 0 = cayleyDeterminant K N) : 2 ≤ c.size :=
  two_le_size_of_two_distinct_coeffs hN c (permWord_one_ne_swap hN)
    (by rw [hc, coeff_cayleyDeterminant_permWord]; simp)
    (by
      rw [hc, coeff_cayleyDeterminant_permWord]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap (⟨0, by omega⟩ : Fin N)
        ⟨1, by omega⟩)) with h | h <;> simp [h])

end CircuitHelpers

/-! ### Conditional steps toward Raz Theorem 3 (`doubled`) -/

section DoubledLowerBounds

/-- Conditional step toward `#18364` (pending 2D Euclidean pricing in `#8623`; cf.
[Raz2026NonCommutative], §5.4, pp. 16–17): from any
`S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))`, for every `k ≥ 2`, `n ≥ 1`, and circuit
`c : Circuit (arithSignature K) n 1` computing `doubled K (Fin n) k`,
`n ^ (k / 3) / k ^ (6 * π) ≤ c.program.cost ArithOp.mulCost`. -/
theorem mulCost_lower_bound_doubled_of_spectralSpace {K : Type} [Field K]
    (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (c : Circuit (arithSignature K) n 1) (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) :
    (n : ℝ) ^ ((k : ℝ) / 3) / (k : ℝ) ^ (6 * Real.pi) ≤
      (c.program.cost ArithOp.mulCost : ℝ) := by
  obtain ⟨T, hcard, hcov, hrank⟩ := exists_interval_decomposition_of_circuit (d := 2 * k)
    (by omega) c
  rw [hc] at hcov
  exact rank_lower_bound_of_balancedCover S hn T hcard hcov hrank hk

/-- Conditional step toward `#18364` (pending 2D Euclidean pricing in `#8623`; cf.
[Raz2026NonCommutative], §5.4, pp. 16–17): assuming
`IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)`, every circuit
`c : Circuit (arithSignature K) n 1` computing `doubled K (Fin n) k` (`k ≥ 2`, `n ≥ 1`) satisfies
`n ^ (k / 3) / k ^ (6 * π) ≤ c.program.cost ArithOp.mulCost`. -/
theorem mulCost_lower_bound_doubled_of_isPrice {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (c : Circuit (arithSignature K) n 1)
    (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) :
    (n : ℝ) ^ ((k : ℝ) / 3) / (k : ℝ) ^ (6 * Real.pi) ≤
      (c.program.cost ArithOp.mulCost : ℝ) := by
  obtain ⟨S⟩ := (SpectralSpace.nonempty_iff_isPrice (K := K)
    (X := EuclideanSpace ℝ (Fin 2))).mpr hP
  exact mulCost_lower_bound_doubled_of_spectralSpace S hn hk c hc

private theorem size_lower_bound_doubled_of_isPrice {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (c : Circuit (arithSignature K) n 1)
    (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) :
    (n : ℝ) ^ ((k : ℝ) / 3) / (k : ℝ) ^ (6 * Real.pi) ≤ (c.size : ℝ) :=
  (mulCost_lower_bound_doubled_of_isPrice hP hn hk c hc).trans
    (by exact_mod_cast cost_mulCost_le_size c)

private theorem poly_le_rpow_of_large {k : ℕ} {c : ℝ} (hk : 2600000 ≤ k)
    (hlin : 38 * √(k : ℝ) ≤ (k : ℝ) / 42 - c) :
    Real.exp c * (k : ℝ) ^ (6 * Real.pi) ≤ (2 : ℝ) ^ ((k : ℝ) / 21) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlogk : Real.log (k : ℝ) ≤ 2 * √(k : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk0)
    rw [Real.log_sqrt hk0.le] at h1
    linarith
  have hlogk0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hpi : 6 * Real.pi ≤ 19 := by linarith [Real.pi_lt_d2]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hprod : 6 * Real.pi * Real.log (k : ℝ) ≤ 38 * √(k : ℝ) := by nlinarith
  have hexp_le : c + 6 * Real.pi * Real.log (k : ℝ) ≤ ((k : ℝ) / 21) * Real.log 2 := by
    have hk_div : (k : ℝ) / 42 ≤ ((k : ℝ) / 21) * Real.log 2 := by nlinarith
    linarith
  calc Real.exp c * (k : ℝ) ^ (6 * Real.pi)
      = Real.exp c * Real.exp (Real.log (k : ℝ) * (6 * Real.pi)) := by
          rw [Real.rpow_def_of_pos hk0]
    _ = Real.exp (c + 6 * Real.pi * Real.log (k : ℝ)) := by
          rw [← Real.exp_add, mul_comm (Real.log (k : ℝ))]
    _ ≤ Real.exp (((k : ℝ) / 21) * Real.log 2) := Real.exp_le_exp.mpr hexp_le
    _ = (2 : ℝ) ^ ((k : ℝ) / 21) := by
          rw [Real.rpow_def_of_pos two_pos, mul_comm]

private theorem rpow_div_seven_le_ratio {n k : ℕ} (hn : 2 ≤ n) (hk : 2600000 ≤ k) :
    (n : ℝ) ^ ((2 * k : ℝ) / 7) ≤ (n : ℝ) ^ ((k : ℝ) / 3) / (k : ℝ) ^ (6 * Real.pi) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsqrt : (1596 : ℝ) ≤ √(k : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hk0.le]
    have : (2547216 : ℕ) ≤ k := by omega
    cast_linarith
  have hlin : 38 * √(k : ℝ) ≤ (k : ℝ) / 42 - 0 := by
    have hsq : √(k : ℝ) * √(k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk0.le
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  have hpoly : (k : ℝ) ^ (6 * Real.pi) ≤ (2 : ℝ) ^ ((k : ℝ) / 21) := by
    simpa only [Real.exp_zero, one_mul] using poly_le_rpow_of_large hk hlin
  have h2n : (2 : ℝ) ^ ((k : ℝ) / 21) ≤ (n : ℝ) ^ ((k : ℝ) / 21) :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by positivity)
  have hden : (0 : ℝ) < (k : ℝ) ^ (6 * Real.pi) := by positivity
  rw [le_div_iff₀ hden]
  calc (n : ℝ) ^ ((2 * k : ℝ) / 7) * (k : ℝ) ^ (6 * Real.pi)
      ≤ (n : ℝ) ^ ((2 * k : ℝ) / 7) * (n : ℝ) ^ ((k : ℝ) / 21) :=
        mul_le_mul_of_nonneg_left (hpoly.trans h2n) (by positivity)
    _ = (n : ℝ) ^ ((2 * k : ℝ) / 7 + (k : ℝ) / 21) := (Real.rpow_add hn0 _ _).symm
    _ = (n : ℝ) ^ ((k : ℝ) / 3) := by congr 1; ring

/-- Conditional step toward `#18364` (pending 2D Euclidean pricing in `#8623`; cf.
[Raz2026NonCommutative], §5.4, p. 17): assuming 2D Euclidean pricing over `K`, uniformly over all
`n ≥ 2` and `k ≥ 2600000`, every circuit computing `doubled K (Fin n) k` (degree `d = 2k`)
satisfies `n ^ (2k / 7) ≤ c.program.cost ArithOp.mulCost`. -/
theorem rpow_div_seven_le_mulCost_doubled_of_isPrice {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {n k : ℕ} (hn : 2 ≤ n) (hk : 2600000 ≤ k) (c : Circuit (arithSignature K) n 1)
    (hc : c.noncommPolynomial 0 = doubled K (Fin n) k) :
    (n : ℝ) ^ ((2 * k : ℝ) / 7) ≤ (c.program.cost ArithOp.mulCost : ℝ) :=
  (rpow_div_seven_le_ratio hn hk).trans
    (mulCost_lower_bound_doubled_of_isPrice hP (by omega) (by omega) c hc)

/-- Conditional step toward `#18364` (pending 2D Euclidean pricing in `#8623`; cf.
[Raz2026NonCommutative], Theorem 3, §5.4, pp. 16–17): there exists a single universal constant
`α > 0` (independent of the field `K`, number of variables `n ≥ 2`, and half-degree `k ≥ 1`) such
that whenever 2D Euclidean distance is a wire price over `K`, every non-commutative arithmetic
circuit computing `doubled K (Fin n) k` (degree `d = 2k`) has size at least `n ^ (α * (2 * k))`. -/
theorem exists_const_rpow_le_size_doubled_of_isPrice :
    ∃ α : ℝ, 0 < α ∧
      ∀ {K : Type} [Field K],
        IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) →
        ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k →
          ∀ c : Circuit (arithSignature K) n 1,
            c.noncommPolynomial 0 = doubled K (Fin n) k →
            (n : ℝ) ^ (α * (2 * k : ℝ)) ≤ (c.size : ℝ) := by
  refine ⟨1 / 10400000, by norm_num, fun {K} _ hP {n k} hn hk c hc => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  by_cases hbig : 2600000 ≤ k
  · have hexp : (1 / 10400000 : ℝ) * (2 * k : ℝ) ≤ (2 * k : ℝ) / 7 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact ((Real.rpow_le_rpow_of_exponent_le hn1 hexp).trans
      (rpow_div_seven_le_mulCost_doubled_of_isPrice hP hn hbig c hc)).trans
      (by exact_mod_cast cost_mulCost_le_size c)
  · have h2 : 2 ≤ c.size := two_le_size_of_doubled hn hk c hc
    have hn_le : n ≤ 1 + c.size := le_size_add_one_of_doubled hk c hc
    have hn_sq : (n : ℝ) ≤ (c.size : ℝ) ^ 2 := by
      have : n ≤ c.size ^ 2 := by
        rw [sq]
        nlinarith
      exact_mod_cast this
    have hsqrt : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (c.size : ℝ) := by
      have hpos : (0 : ℝ) ≤ (c.size : ℝ) := Nat.cast_nonneg _
      have := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast (c.size : ℝ) 2, ← Real.rpow_mul hpos,
        show (2 : ℕ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at this
    have hklt : (k : ℝ) ≤ 2600000 := by exact_mod_cast (by omega : k ≤ 2600000)
    have hexp : (1 / 10400000 : ℝ) * (2 * k : ℝ) ≤ (1 : ℝ) / 2 := by linarith
    exact (Real.rpow_le_rpow_of_exponent_le hn1 hexp).trans hsqrt

end DoubledLowerBounds

/-! ### Conditional steps toward Raz Theorem 4 (`noncommPermanent` and `cayleyDeterminant`) -/

section PermDetLowerBounds

private theorem perm_det_threshold_ratio {N s : ℕ} (hN : 6000000 ≤ N)
    (hbound : (2 : ℝ) ^ (((N / 2 : ℕ) : ℝ) / 3) /
        ((N / 2 : ℕ) : ℝ) ^ (6 * Real.pi) ≤ (s : ℝ) + 5) :
    (2 : ℝ) ^ ((N : ℝ) / 7) ≤ (s : ℝ) := by
  set m : ℕ := N / 2
  have hm_big : 3000000 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsqrt : (1732 : ℝ) ≤ √(m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hm0.le]
    have : (2999824 : ℕ) ≤ m := by omega
    cast_linarith
  have hlin : 38 * √(m : ℝ) ≤ (m : ℝ) / 42 - Real.log 4 := by
    have hsq : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm0.le
    have hlog4 : Real.log 4 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hpoly : 4 * (m : ℝ) ^ (6 * Real.pi) ≤ (2 : ℝ) ^ ((m : ℝ) / 21) := by
    have h := poly_le_rpow_of_large (k := m) (by omega) hlin
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h
  have hN_le : (N : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    have : N ≤ 2 * m + 1 := by omega
    cast_linarith
  have hexp_le : (N : ℝ) / 7 + 1 ≤ (2 * m : ℝ) / 7 + 2 := by linarith
  have hstep : (2 : ℝ) ^ ((N : ℝ) / 7 + 1) ≤ (s : ℝ) + 5 := by
    have hden : (0 : ℝ) < (m : ℝ) ^ (6 * Real.pi) := by positivity
    refine le_trans ?_ hbound
    rw [le_div_iff₀ hden]
    calc (2 : ℝ) ^ ((N : ℝ) / 7 + 1) * (m : ℝ) ^ (6 * Real.pi)
        ≤ (2 : ℝ) ^ ((2 * m : ℝ) / 7 + 2) * (m : ℝ) ^ (6 * Real.pi) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) hden.le
      _ = (2 : ℝ) ^ ((2 * m : ℝ) / 7) * (4 * (m : ℝ) ^ (6 * Real.pi)) := by
          rw [Real.rpow_add two_pos, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
          ring
      _ ≤ (2 : ℝ) ^ ((2 * m : ℝ) / 7) * (2 : ℝ) ^ ((m : ℝ) / 21) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = (2 : ℝ) ^ ((2 * m : ℝ) / 7 + (m : ℝ) / 21) := (Real.rpow_add two_pos _ _).symm
      _ = (2 : ℝ) ^ ((m : ℝ) / 3) := by congr 1; ring
  have h2pow : (2 : ℝ) ^ ((N : ℝ) / 7 + 1) = 2 * (2 : ℝ) ^ ((N : ℝ) / 7) := by
    rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]
  have h5 : (5 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) / 7) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) / 7 := by
      have : (21 : ℕ) ≤ N := by omega
      cast_linarith
    calc (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((N : ℝ) / 7) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
  linarith

/-- Conditional step toward `#18364` (pending 2D Euclidean pricing in `#8623`; cf.
[Raz2026NonCommutative], §5.5, pp. 17–18): assuming 2D Euclidean pricing over `K`, for every
`N ≥ 4` and circuit computing `noncommPermanent K N`,
`2 ^ ((N / 2) / 3) / (N / 2) ^ (6 * π) ≤ c.size + 2`. -/
theorem size_lower_bound_noncommPermanent_of_isPrice {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {N : ℕ} (hN : 4 ≤ N) (c : Circuit (arithSignature K) (N * N) 1)
    (hc : c.noncommPolynomial 0 = noncommPermanent K N) :
    (2 : ℝ) ^ (((N / 2 : ℕ) : ℝ) / 3) / ((N / 2 : ℕ) : ℝ) ^ (6 * Real.pi) ≤
      (c.size : ℝ) + 2 := by
  obtain ⟨c', hc', hsz⟩ := exists_doubled_circuit_of_noncommPermanent (m := N / 2) (by omega) c hc
  have h := size_lower_bound_doubled_of_isPrice hP (by decide : 0 < 2) (by omega : 2 ≤ N / 2) c' hc'
  simpa [hsz] using h

/-- Conditional step toward `#18364` (pending 2D Euclidean pricing in `#8623`; cf.
[Raz2026NonCommutative], §5.5, pp. 17–18): assuming 2D Euclidean pricing over `K` (including
`char K = 2`), for every `N ≥ 4` and circuit computing `cayleyDeterminant K N`,
`2 ^ ((N / 2) / 3) / (N / 2) ^ (6 * π) ≤ c.size + 5`. -/
theorem size_lower_bound_cayleyDeterminant_of_isPrice {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {N : ℕ} (hN : 4 ≤ N) (c : Circuit (arithSignature K) (N * N) 1)
    (hc : c.noncommPolynomial 0 = cayleyDeterminant K N) :
    (2 : ℝ) ^ (((N / 2 : ℕ) : ℝ) / 3) / ((N / 2 : ℕ) : ℝ) ^ (6 * Real.pi) ≤
      (c.size : ℝ) + 5 := by
  obtain ⟨c', hc', hsz⟩ := exists_doubled_circuit_of_cayleyDeterminant (m := N / 2) (by omega) c hc
  have h := size_lower_bound_doubled_of_isPrice hP (by decide : 0 < 2) (by omega : 2 ≤ N / 2) c' hc'
  simpa [hsz] using h

/-- Conditional step toward `#18364` (pending 2D Euclidean pricing in `#8623`; cf.
[Raz2026NonCommutative], §5.5, pp. 17–18): assuming 2D Euclidean pricing over `K`, every circuit
computing `noncommPermanent K N` for even or odd `N ≥ 6000000` satisfies
`2 ^ (N / 7) ≤ c.size`. -/
theorem two_rpow_div_seven_le_size_noncommPermanent_of_isPrice {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {N : ℕ} (hN : 6000000 ≤ N) (c : Circuit (arithSignature K) (N * N) 1)
    (hc : c.noncommPolynomial 0 = noncommPermanent K N) :
    (2 : ℝ) ^ ((N : ℝ) / 7) ≤ (c.size : ℝ) :=
  perm_det_threshold_ratio hN
    ((size_lower_bound_noncommPermanent_of_isPrice hP (by omega) c hc).trans (by linarith))

/-- Conditional step toward `#18364` (pending 2D Euclidean pricing in `#8623`; cf.
[Raz2026NonCommutative], §5.5, pp. 17–18): assuming 2D Euclidean pricing over `K` (including
`char K = 2`), every circuit computing `cayleyDeterminant K N` for even or odd `N ≥ 6000000`
satisfies `2 ^ (N / 7) ≤ c.size`. -/
theorem two_rpow_div_seven_le_size_cayleyDeterminant_of_isPrice {K : Type} [Field K]
    (hP : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ))
    {N : ℕ} (hN : 6000000 ≤ N) (c : Circuit (arithSignature K) (N * N) 1)
    (hc : c.noncommPolynomial 0 = cayleyDeterminant K N) :
    (2 : ℝ) ^ ((N : ℝ) / 7) ≤ (c.size : ℝ) :=
  perm_det_threshold_ratio hN (size_lower_bound_cayleyDeterminant_of_isPrice hP (by omega) c hc)

private theorem two_rpow_const_of_two_le_and_threshold {N s : ℕ} (h2 : 2 ≤ s)
    (hbig : 6000000 ≤ N → (2 : ℝ) ^ ((N : ℝ) / 7) ≤ (s : ℝ)) :
    (2 : ℝ) ^ ((1 / 6000000 : ℝ) * (N : ℝ)) ≤ (s : ℝ) := by
  by_cases hN : 6000000 ≤ N
  · have hexp : (1 / 6000000 : ℝ) * (N : ℝ) ≤ (N : ℝ) / 7 := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans (hbig hN)
  · have hNle : (N : ℝ) ≤ 6000000 := by exact_mod_cast (by omega : N ≤ 6000000)
    have hexp : (1 / 6000000 : ℝ) * (N : ℝ) ≤ 1 := by linarith
    calc (2 : ℝ) ^ ((1 / 6000000 : ℝ) * (N : ℝ))
        ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 2 := Real.rpow_one 2
      _ ≤ (s : ℝ) := by exact_mod_cast h2

/-- Conditional step toward `#18364` (pending 2D Euclidean pricing in `#8623`; cf.
[Raz2026NonCommutative], Theorem 4, §5.5, pp. 17–18): there exists a universal constant `α > 0`
(independent of `K` and `N ≥ 2`) such that whenever 2D Euclidean distance is a wire price over `K`,
every circuit computing `noncommPermanent K N` has size at least `2 ^ (α * N)`. -/
theorem exists_const_two_rpow_le_size_noncommPermanent_of_isPrice :
    ∃ α : ℝ, 0 < α ∧
      ∀ {K : Type} [Field K],
        IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) →
        ∀ {N : ℕ}, 2 ≤ N →
          ∀ c : Circuit (arithSignature K) (N * N) 1,
            c.noncommPolynomial 0 = noncommPermanent K N →
            (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ) :=
  ⟨1 / 6000000, by norm_num, fun {K} _ hP {N} hN c hc =>
    two_rpow_const_of_two_le_and_threshold (two_le_size_of_noncommPermanent hN c hc) fun hbig =>
      two_rpow_div_seven_le_size_noncommPermanent_of_isPrice hP hbig c hc⟩

/-- Conditional step toward `#18364` (pending 2D Euclidean pricing in `#8623`; cf.
[Raz2026NonCommutative], Theorem 4, §5.5, pp. 17–18): there exists a universal constant `α > 0`
(independent of `K` and `N ≥ 2`, valid over every field including `char K = 2`) such that whenever
2D Euclidean distance is a wire price over `K`, every circuit computing `cayleyDeterminant K N` has
size at least `2 ^ (α * N)`. -/
theorem exists_const_two_rpow_le_size_cayleyDeterminant_of_isPrice :
    ∃ α : ℝ, 0 < α ∧
      ∀ {K : Type} [Field K],
        IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) →
        ∀ {N : ℕ}, 2 ≤ N →
          ∀ c : Circuit (arithSignature K) (N * N) 1,
            c.noncommPolynomial 0 = cayleyDeterminant K N →
            (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ) :=
  ⟨1 / 6000000, by norm_num, fun {K} _ hP {N} hN c hc =>
    two_rpow_const_of_two_le_and_threshold (two_le_size_of_cayleyDeterminant hN c hc) fun hbig =>
      two_rpow_div_seven_le_size_cayleyDeterminant_of_isPrice hP hbig c hc⟩

end PermDetLowerBounds

/-! ### Free non-commutative ring reduction and conditional lower-bound steps -/

section FreeRingLowerBounds

private theorem map_const_of_letters_zero {K Z A : Type*} [CommSemiring K] [Semiring A]
    [Algebra K A] (φ : FreeAlgebra K Z →ₐ[K] A) (r : FreeAlgebra K Z)
    (hzero : ∀ w ∈ ((basisFreeMonoid K Z).repr r).support, ∀ z ∈ w.toList, φ (ι K z) = 0) :
    φ r = algebraMap K A (coeff 1 r) := by
  classical
  have hrepr := (basisFreeMonoid K Z).linearCombination_repr r
  conv_lhs => rw [← hrepr]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
    sum_eq_single (1 : FreeMonoid Z)]
  · rw [basisFreeMonoid_apply, map_smul, show FreeMonoid.lift (ι K) (1 : FreeMonoid Z) = 1 from
      map_one _, show φ 1 = 1 from map_one φ, Algebra.algebraMap_eq_smul_one, coeff_def]
    rfl
  · intro w hw hne
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil w.toList
      fun h => hne (by rw [← FreeMonoid.ofList_toList w, h]; rfl)
    rw [basisFreeMonoid_apply, map_smul, lift_monomial_eq_list_prod,
      List.prod_eq_zero (List.mem_map.mpr ⟨z, hz, hzero w hw z hz⟩), smul_zero]
  · intro h1
    rw [Finsupp.notMem_support_iff.mp h1, zero_smul, map_zero]

/-- Unconditional free non-commutative ring reduction (step toward `#18364`; cf.
[Raz2026NonCommutative], Abstract and §1, pp. 1–2): over any commutative semiring `K` and any
infinite alphabet `Z`, any arithmetic circuit
`c : Circuit (arithSignature (FreeAlgebra K Z)) n 1` (allowing arbitrary non-commutative ring
constants from `FreeAlgebra K Z`) computing the function `x ↦ FreeAlgebra.lift K x f` in
`FreeAlgebra K Z` translates gate-for-gate via `Circuit.mapOp` into a scalar-constant circuit
`c' : Circuit (arithSignature K) n 1` with the exact same size and multiplication count such that
`c'.noncommPolynomial 0 = f`. -/
theorem exists_scalar_circuit_of_freeAlgebra_eval {K Z : Type*} [CommSemiring K] [Infinite Z]
    {n : ℕ} {f : FreeAlgebra K (Fin n)}
    (c : Circuit (arithSignature (FreeAlgebra K Z)) n 1)
    (hc : ∀ x : Fin n → FreeAlgebra K Z,
      c.eval (arithInterpretation (FreeAlgebra K Z)) x 0 = FreeAlgebra.lift K x f) :
    ∃ c' : Circuit (arithSignature K) n 1,
      c'.noncommPolynomial 0 = f ∧
      c'.size = c.size ∧
      c'.program.cost ArithOp.mulCost = c.program.cost ArithOp.mulCost := by
  classical
  let used : Finset Z := univ.biUnion fun k : Fin c.size =>
    match (c.program.lines k).op with
    | .const r => ((basisFreeMonoid K Z).repr r).support.biUnion fun w => w.toList.toFinset
    | _ => ∅
  have : Infinite {z : Z // z ∉ used} :=
    Set.infinite_coe_iff.mpr (Set.Finite.infinite_compl used.finite_toSet)
  let emb := Infinite.natEmbedding {z : Z // z ∉ used}
  let u : Fin n → Z := fun j => (emb j.val).val
  have hu_inj : Function.Injective u := fun _ _ heq => Fin.ext (emb.injective (Subtype.ext heq))
  let φ : FreeAlgebra K Z →ₐ[K] FreeAlgebra K (Fin n) :=
    FreeAlgebra.lift K (Function.extend u (ι K) 0)
  have hφ_u (j : Fin n) : φ (ι K (u j)) = ι K j := by rw [lift_ι_apply, hu_inj.extend_apply]
  let φOp : (arithSignature (FreeAlgebra K Z)).Hom (arithSignature K) :=
    ⟨fun | .add => .add | .mul => .mul | .const r => .const (coeff 1 r),
      fun op => by cases op <;> rfl⟩
  let J : Interpretation (arithSignature (FreeAlgebra K Z)) (FreeAlgebra K (Fin n)) :=
    arithInterpretationWith (FreeAlgebra K Z) fun r =>
      algebraMap K (FreeAlgebra K (Fin n)) (coeff 1 r)
  have : φOp.Preserves J (arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin n)))) :=
    ⟨fun op x => by cases op <;> rfl⟩
  have hrel :
      φ (c.eval (arithInterpretation (FreeAlgebra K Z)) (fun j => ι K (u j)) 0) =
        c.eval J (ι K) 0 := by
    refine c.program.trace_rel (fun a b => φ a = b) hφ_u (fun k a b hab => ?_) (c.outputs 0)
    generalize hop : (c.program.lines k).op = op at a b hab ⊢
    cases op with
    | add => simp [arithInterpretation, J, hab 0, hab 1]
    | mul => simp [arithInterpretation, J, hab 0, hab 1]
    | const r =>
      simp only [arithInterpretation, arithInterpretationWith_const, id_eq, J]
      refine map_const_of_letters_zero φ r fun w hw z hz => ?_
      have hmem : z ∈ used := mem_biUnion.mpr ⟨k, mem_univ k, by
        rw [hop]; exact mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hz⟩⟩
      rw [lift_ι_apply, Function.extend_apply' _ _ _ fun ⟨j, hj⟩ =>
        (emb j.val).property (by change u j ∈ used; rwa [hj])]
      rfl
  refine ⟨c.mapOp φOp, ?_, Circuit.size_mapOp c, ?_⟩
  · rw [Circuit.noncommPolynomial_eq_eval, Circuit.eval_mapOp (I := J) c (ι K), ← hrel,
      hc (fun j => ι K (u j))]
    have hcomp : φ.comp (FreeAlgebra.lift K fun j : Fin n => ι K (u j)) = AlgHom.id K _ :=
      FreeAlgebra.hom_ext (funext fun j => by simp [hφ_u])
    exact congrArg (fun ψ : FreeAlgebra K (Fin n) →ₐ[K] FreeAlgebra K (Fin n) => ψ f) hcomp
  · exact (c.program.cost_mapOp (φ := φOp) ArithOp.mulCost).trans
      (congrArg c.program.cost (funext fun op => by cases op <;> rfl))

/-- Conditional step toward `#18364` (pending 2D Euclidean pricing in `#8623`; cf.
[Raz2026NonCommutative], Abstract, §1, and Theorem 3, pp. 1–2 and 16–17): over any free
non-commutative ring `R = FreeAlgebra K Z` (`Infinite Z`) whose base field `K` satisfies 2D
Euclidean pricing, every circuit computing `x ↦ FreeAlgebra.lift K x (doubled K (Fin n) k)`
(`n ≥ 2`, `k ≥ 1`) has size at least `n ^ (α * (2 * k))`. -/
theorem exists_const_rpow_le_size_doubled_freeAlgebra_of_isPrice :
    ∃ α : ℝ, 0 < α ∧
      ∀ {K Z : Type} [Field K] [Infinite Z],
        IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) →
        ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k →
          ∀ c : Circuit (arithSignature (FreeAlgebra K Z)) n 1,
            (∀ x : Fin n → FreeAlgebra K Z,
              c.eval (arithInterpretation (FreeAlgebra K Z)) x 0 =
                FreeAlgebra.lift K x (doubled K (Fin n) k)) →
            (n : ℝ) ^ (α * (2 * k : ℝ)) ≤ (c.size : ℝ) := by
  obtain ⟨α, hα, hbound⟩ := exists_const_rpow_le_size_doubled_of_isPrice
  refine ⟨α, hα, fun {K Z} _ _ hP {n k} hn hk c hc => ?_⟩
  obtain ⟨c', hc', hsz, -⟩ := exists_scalar_circuit_of_freeAlgebra_eval c hc
  rw [← hsz]
  exact hbound hP hn hk c' hc'

/-- Conditional step toward `#18364` (pending 2D Euclidean pricing in `#8623`; cf.
[Raz2026NonCommutative], Abstract, §1, and Theorem 4, pp. 1–2 and 17–18): over any free
non-commutative ring `R = FreeAlgebra K Z` (`Infinite Z`) whose base field `K` satisfies 2D
Euclidean pricing, every circuit computing `noncommPermanent K N` (`N ≥ 2`) has size at least
`2 ^ (α * N)`. -/
theorem exists_const_two_rpow_le_size_noncommPermanent_freeAlgebra_of_isPrice :
    ∃ α : ℝ, 0 < α ∧
      ∀ {K Z : Type} [Field K] [Infinite Z],
        IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) →
        ∀ {N : ℕ}, 2 ≤ N →
          ∀ c : Circuit (arithSignature (FreeAlgebra K Z)) (N * N) 1,
            (∀ x : Fin (N * N) → FreeAlgebra K Z,
              c.eval (arithInterpretation (FreeAlgebra K Z)) x 0 =
                FreeAlgebra.lift K x (noncommPermanent K N)) →
            (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ) := by
  obtain ⟨α, hα, hbound⟩ := exists_const_two_rpow_le_size_noncommPermanent_of_isPrice
  refine ⟨α, hα, fun {K Z} _ _ hP {N} hN c hc => ?_⟩
  obtain ⟨c', hc', hsz, -⟩ := exists_scalar_circuit_of_freeAlgebra_eval c hc
  rw [← hsz]
  exact hbound hP hN c' hc'

/-- Conditional step toward `#18364` (pending 2D Euclidean pricing in `#8623`; cf.
[Raz2026NonCommutative], Abstract, §1, and Theorem 4, pp. 1–2 and 17–18): over any free
non-commutative ring `R = FreeAlgebra K Z` (`Infinite Z`) whose base field `K` (including
`char K = 2`) satisfies 2D Euclidean pricing, every circuit computing `cayleyDeterminant K N`
(`N ≥ 2`) has size at least `2 ^ (α * N)`. -/
theorem exists_const_two_rpow_le_size_cayleyDeterminant_freeAlgebra_of_isPrice :
    ∃ α : ℝ, 0 < α ∧
      ∀ {K Z : Type} [Field K] [Infinite Z],
        IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) →
        ∀ {N : ℕ}, 2 ≤ N →
          ∀ c : Circuit (arithSignature (FreeAlgebra K Z)) (N * N) 1,
            (∀ x : Fin (N * N) → FreeAlgebra K Z,
              c.eval (arithInterpretation (FreeAlgebra K Z)) x 0 =
                FreeAlgebra.lift K x (cayleyDeterminant K N)) →
            (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ) := by
  obtain ⟨α, hα, hbound⟩ := exists_const_two_rpow_le_size_cayleyDeterminant_of_isPrice
  refine ⟨α, hα, fun {K Z} _ _ hP {N} hN c hc => ?_⟩
  obtain ⟨c', hc', hsz, -⟩ := exists_scalar_circuit_of_freeAlgebra_eval c hc
  rw [← hsz]
  exact hbound hP hN c' hc'

end FreeRingLowerBounds

/-! ### Unconditional `TwoCases` dichotomy (original synthesis) -/

section TwoCasesBridge

private theorem isPrice_euclideanTwo_of_flatCase {K : Type} [Field K]
    (hK : Separation.TwoCases.FlatCase K) :
    IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :=
  isPrice_of_finset fun A => hK 2 A Subtype.val

/-- Original unconditional dichotomy combining `Separation.TwoCases.flatCase_or_contractingCase`
([AnthropicVPVNP2026]) with the conditional steps toward `#18364`: there exists a single universal
constant `α > 0` such that for every field `K`, either `Separation.TwoCases.ContractingCase K`
holds, or all three exponential circuit-size lower bounds (`doubled`, `noncommPermanent`,
`cayleyDeterminant`) hold for scalar-constant arithmetic circuits over `K`. Via
`exists_scalar_circuit_of_freeAlgebra_eval`, the right disjunct yields the same bounds for circuits
over `FreeAlgebra K Z` with `[Infinite Z]`. -/
theorem raz_lower_bounds_or_contractingCase :
    ∃ α : ℝ, 0 < α ∧
      ∀ (K : Type) [Field K],
        Separation.TwoCases.ContractingCase K ∨
          ((∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k → ∀ c : Circuit (arithSignature K) n 1,
              c.noncommPolynomial 0 = doubled K (Fin n) k →
              (n : ℝ) ^ (α * (2 * k : ℝ)) ≤ (c.size : ℝ)) ∧
           (∀ {N : ℕ}, 2 ≤ N → ∀ c : Circuit (arithSignature K) (N * N) 1,
              c.noncommPolynomial 0 = noncommPermanent K N →
              (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ)) ∧
           (∀ {N : ℕ}, 2 ≤ N → ∀ c : Circuit (arithSignature K) (N * N) 1,
              c.noncommPolynomial 0 = cayleyDeterminant K N →
              (2 : ℝ) ^ (α * (N : ℝ)) ≤ (c.size : ℝ))) := by
  obtain ⟨α₁, hα₁, hd⟩ := exists_const_rpow_le_size_doubled_of_isPrice
  obtain ⟨α₂, hα₂, hp⟩ := exists_const_two_rpow_le_size_noncommPermanent_of_isPrice
  obtain ⟨α₃, hα₃, hdet⟩ := exists_const_two_rpow_le_size_cayleyDeterminant_of_isPrice
  refine ⟨min α₁ (min α₂ α₃), lt_min hα₁ (lt_min hα₂ hα₃), fun K _ => ?_⟩
  rcases Separation.TwoCases.flatCase_or_contractingCase K with hFlat | hContract
  · right
    have hP := isPrice_euclideanTwo_of_flatCase hFlat
    refine ⟨fun {n k} hn hk c hc => ?_, fun {N} hN c hc => ?_, fun {N} hN c hc => ?_⟩
    · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))).trans (hd hP hn hk c hc)
    · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
          (by positivity))).trans (hp hP hN c hc)
    · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
          (by positivity))).trans (hdet hP hN c hc)
  · exact Or.inl hContract

end TwoCasesBridge

/-! ### Inline concrete boundary and non-vacuity witnesses -/

section BoundaryWitnesses

/-- Concrete `n = 2, k = 1` boundary witness: a `3`-gate circuit computes `doubled ℚ (Fin 2) 1`
with `mulCost = 2`, witnessing non-vacuity of `le_size_add_one_of_doubled` and
`two_le_size_of_doubled`. -/
example :
    ∃ c : Circuit (arithSignature ℚ) 2 1,
      c.noncommPolynomial 0 = doubled ℚ (Fin 2) 1 ∧
      c.size = 3 ∧
      c.program.cost ArithOp.mulCost = 2 ∧
      2 ≤ 1 + c.size ∧
      2 ≤ c.size := by
  let p0 : Program (arithSignature ℚ) 2 1 := Program.empty.gate ⟨.mul, ![.input 0, .input 0]⟩
  let p1 : Program (arithSignature ℚ) 2 2 := p0.gate ⟨.mul, ![.input 1, .input 1]⟩
  let p2 : Program (arithSignature ℚ) 2 3 := p1.gate ⟨.add, ![.gate 0, .gate 1]⟩
  let c : Circuit (arithSignature ℚ) 2 1 := ⟨p2, fun _ => .gate 2⟩
  have hpoly : c.noncommPolynomial 0 = doubled ℚ (Fin 2) 1 := by
    rw [Circuit.noncommPolynomial_eq_eval, doubled_eq_sum]
    have huniv : (univ : Finset (Fin 1 → Fin 2)) = {fun _ => 0, fun _ => 1} := by decide
    rw [huniv, sum_pair (by decide)]
    change p2.eval (arithInterpretationWith ℚ (algebraMap ℚ (FreeAlgebra ℚ (Fin 2))))
      (ι ℚ) (Fin.last 2) = _
    rw [show p2 = p1.gate ⟨ArithOp.add, ![.gate 0, .gate 1]⟩ from rfl, Program.eval_gate_last]
    simp only [Line.eval, arithInterpretationWith_add, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Wire.elim_gate, FreeMonoid.ofFn, List.ofFn_succ, List.ofFn_zero,
      FreeMonoid.ofList_cons, FreeMonoid.ofList_nil, mul_one, map_mul, FreeMonoid.lift_eval_of]
    have h0 : p1.eval (arithInterpretationWith ℚ (algebraMap ℚ (FreeAlgebra ℚ (Fin 2))))
        (ι ℚ) (Fin.castSucc (Fin.last 0)) = ι ℚ 0 * ι ℚ 0 := by
      rw [show p1 = p0.gate ⟨ArithOp.mul, ![.input 1, .input 1]⟩ from rfl,
        Program.eval_gate_castSucc,
        show p0 = Program.empty.gate ⟨ArithOp.mul, ![.input 0, .input 0]⟩ from rfl,
        Program.eval_gate_last]
      simp [Line.eval]
    have h1 : p1.eval (arithInterpretationWith ℚ (algebraMap ℚ (FreeAlgebra ℚ (Fin 2))))
        (ι ℚ) (Fin.last 1) = ι ℚ 1 * ι ℚ 1 := by
      rw [show p1 = p0.gate ⟨ArithOp.mul, ![.input 1, .input 1]⟩ from rfl, Program.eval_gate_last]
      simp [Line.eval]
    exact congrArg₂ (· + ·) h0 h1
  exact ⟨c, hpoly, rfl, rfl, le_size_add_one_of_doubled (by decide) c hpoly,
    two_le_size_of_doubled (by decide) (by decide) c hpoly⟩

/-- Concrete non-vacuity witness for `exists_scalar_circuit_of_freeAlgebra_eval`: a `5`-gate
circuit with non-scalar constants `±(z₀ z₁)` in `FreeAlgebra ℚ ℕ` translates to a `5`-gate scalar
circuit with `1` multiplication computing `ι ℚ 0 * ι ℚ 1`. -/
example :
    ∃ c' : Circuit (arithSignature ℚ) 2 1,
      c'.noncommPolynomial 0 = ι ℚ 0 * ι ℚ 1 ∧
      c'.size = 5 ∧
      c'.program.cost ArithOp.mulCost = 1 := by
  let r : FreeAlgebra ℚ ℕ := ι ℚ 0 * ι ℚ 1
  let p0 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 1 :=
    Program.empty.gate ⟨.const r, Fin.elim0⟩
  let p1 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 2 := p0.gate ⟨.const (-r), Fin.elim0⟩
  let p2 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 3 := p1.gate ⟨.add, ![.gate 0, .gate 1]⟩
  let p3 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 4 := p2.gate ⟨.mul, ![.input 0, .input 1]⟩
  let p4 : Program (arithSignature (FreeAlgebra ℚ ℕ)) 2 5 := p3.gate ⟨.add, ![.gate 2, .gate 3]⟩
  let c : Circuit (arithSignature (FreeAlgebra ℚ ℕ)) 2 1 := ⟨p4, fun _ => .gate 4⟩
  have heval : ∀ x : Fin 2 → FreeAlgebra ℚ ℕ,
      c.eval (arithInterpretation (FreeAlgebra ℚ ℕ)) x 0 =
        FreeAlgebra.lift ℚ x (ι ℚ 0 * ι ℚ 1) := by
    intro x
    let I := arithInterpretation (FreeAlgebra ℚ ℕ)
    have hp0 : p0.eval I x (Fin.last 0) = r := by
      rw [show p0 = Program.empty.gate ⟨ArithOp.const r, Fin.elim0⟩ from rfl,
        Program.eval_gate_last]
      simp [Line.eval, I, arithInterpretation]
    have hp1 : p1.eval I x (Fin.castSucc (Fin.last 0)) = r ∧ p1.eval I x (Fin.last 1) = -r := by
      refine ⟨?_, ?_⟩
      · rw [show p1 = p0.gate ⟨ArithOp.const (-r), Fin.elim0⟩ from rfl,
          Program.eval_gate_castSucc, hp0]
      · rw [show p1 = p0.gate ⟨ArithOp.const (-r), Fin.elim0⟩ from rfl, Program.eval_gate_last]
        simp [Line.eval, I, arithInterpretation]
    have hp2 : p2.eval I x (Fin.last 2) = 0 := by
      rw [show p2 = p1.gate ⟨ArithOp.add, ![.gate 0, .gate 1]⟩ from rfl, Program.eval_gate_last]
      change p1.eval I x (Fin.castSucc (Fin.last 0)) + p1.eval I x (Fin.last 1) = 0
      rw [hp1.1, hp1.2, add_neg_cancel]
    have hp3 : p3.eval I x (Fin.castSucc (Fin.last 2)) = 0 ∧
        p3.eval I x (Fin.last 3) = x 0 * x 1 := by
      refine ⟨?_, ?_⟩
      · rw [show p3 = p2.gate ⟨ArithOp.mul, ![.input 0, .input 1]⟩ from rfl,
          Program.eval_gate_castSucc, hp2]
      · rw [show p3 = p2.gate ⟨ArithOp.mul, ![.input 0, .input 1]⟩ from rfl, Program.eval_gate_last]
        simp [Line.eval, I, arithInterpretation]
    rw [map_mul, lift_ι_apply, lift_ι_apply]
    change p4.eval I x (Fin.last 4) = x 0 * x 1
    rw [show p4 = p3.gate ⟨ArithOp.add, ![.gate 2, .gate 3]⟩ from rfl, Program.eval_gate_last]
    change p3.eval I x (Fin.castSucc (Fin.last 2)) + p3.eval I x (Fin.last 3) = x 0 * x 1
    rw [hp3.1, hp3.2, zero_add]
  obtain ⟨c', hc', hsz, hmul⟩ := exists_scalar_circuit_of_freeAlgebra_eval c heval
  exact ⟨c', hc', hsz, by simpa [c, p4, p3, p2, p1, p0, ArithOp.mulCost] using hmul⟩

end BoundaryWitnesses

end Cslib.Circuits.Arithmetic
