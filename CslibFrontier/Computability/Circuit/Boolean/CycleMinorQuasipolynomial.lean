/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.AllFields
public import CslibFrontier.Computability.Circuit.Boolean.CycleMinorMeasures
import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Circuit.Arithmetic.Homogenization

/-!
# A quasi-polynomial lower bound for the cycle-and-minor function

This module proves an unconditional quasi-polynomial lower bound for syntactically multilinear
arithmetic circuits computing the multilinear representative of the cycle-and-minor function
`Cslib.Circuits.cycleMinorFn`, and for the d-Ds and read-once parity branching programs computing
it. It combines two results:

* the cycle branch of `Cslib.Circuits.CycleMinorMeasures`: such a circuit with `s` gates gives a
  circuit with at most `s + 1` gates whose homogeneous component of degree `d` is the Hamiltonian
  cycle polynomial `HC_d` (`Cslib.Circuits.hcComponentSize_le_of_syntacticallyMultilinear`);
* the lower bound of *VP ≠ VNP over every field* [AnthropicVPVNP2026], Theorem M.3
  (`Cslib.Circuits.Arithmetic.size_gt_of_charP`): over every field, circuits computing `HC_m` have
  more than `m ^ ((log₂ m) ^ (1/3) / 1600²)` nodes for all large `m`.

Homogenization (`Cslib.Circuits.Arithmetic.ComputedWithin.homogeneousComponent`) turns a circuit
whose component of degree `d` is `HC_d` into one computing `HC_d` with `O(d²)` overhead, so the
component size of `HC_d` exceeds `d ^ ((log₂ d) ^ (1/3) / 1600²) / O(d²)`
(`Cslib.Circuits.rpow_logb_lt_of_hcComponentSize_le`).

The combination is original. In terms of the number `N = d² + d + 1` of inputs, these circuits have
size `exp(Ω((log N) ^ (4/3)))`. This is far from the `2 ^ (N ^ δ)` bounds of the manuscript of
#8623 [Anonymous, Theorem 1][Anonymous2026MultilinearCircuits], which are not formalized here; in
characteristic two that manuscript also shows `δ ≤ 1/2`.

## Main results

* `Cslib.Circuits.computedWithin_hc_of_hcComponentSize_le`: from the component size of `HC_d` to
  a circuit computing `HC_d`.
* `Cslib.Circuits.rpow_logb_lt_of_hcComponentSize_le`: the lower bound on the component size.
* `Cslib.Circuits.rpow_logb_lt_size_of_syntacticallyMultilinear`: syntactically multilinear
  circuits, over every field.
* `Cslib.Circuits.Circuit.IsDeterministicDecomposable.rpow_logb_lt_size`: d-Ds.
* `Cslib.BranchingPrograms.NBP.rpow_logb_lt_wireCount`: read-once parity branching programs.

## References

* [Anthropic, *VP ≠ VNP over every field*][AnthropicVPVNP2026], Theorem M.3
* [Anonymous, *An Exponential Lower Bound for Syntactically Multilinear Circuits*,
  Theorem 1][Anonymous2026MultilinearCircuits]
-/

public section

namespace Cslib.Circuits

open MvPolynomial CycleMinor

universe u

/-- A circuit with at most `s` gates whose component of degree `d` is `HC_d` gives a circuit
computing `HC_d` within `1 + 3 (d + 1)² (d² + s)` nodes. -/
theorem computedWithin_hc_of_hcComponentSize_le {K : Type*} [CommRing K] {d s : ℕ}
    (h : hcComponentSize K d ≤ s) :
    Arithmetic.ComputedWithin ((Arithmetic.hcFamily K).poly d)
      (1 + 3 * (d + 1) ^ 2 * (d * d + s)) := by
  obtain ⟨c, hcs, hc⟩ := hcComponentSize_le_iff.mp h
  have hw : Arithmetic.ComputedWithin (c.polynomial 0) (d * d + c.size) :=
    ⟨d * d, id, c, le_rfl, rename_id_apply _⟩
  have := hw.homogeneousComponent d
  rw [show homogeneousComponent d (c.polynomial 0) = (Arithmetic.hcFamily K).poly d from hc]
    at this
  exact this.mono (by gcongr)

/-- **A quasi-polynomial lower bound on the component size of `HC_d`.** For every characteristic `p`
there is `d₀` such that over every field of characteristic `p`, for `d ≥ d₀`, a circuit with at most
`s` gates whose homogeneous component of degree `d` is the Hamiltonian cycle polynomial has
`d ^ ((log₂ d) ^ (1/3) / 1600²) < 1 + 3 (d + 1)² (d² + s)`. -/
theorem rpow_logb_lt_of_hcComponentSize_le (p : ℕ) (hp : p = 0 ∨ p.Prime) :
    ∃ d₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ d ≥ d₀, ∀ s : ℕ,
      hcComponentSize F d ≤ s →
        (d : ℝ) ^ (Real.logb 2 d ^ (1 / 3 : ℝ) / 1600 ^ 2) <
          ((1 + 3 * (d + 1) ^ 2 * (d * d + s) : ℕ) : ℝ) := by
  obtain ⟨m₀, h⟩ := Arithmetic.size_gt_of_charP.{u} p hp
  exact ⟨m₀, fun F _ _ d hd s hs => (h F d hd _).1 (computedWithin_hc_of_hcComponentSize_le hs)⟩

/-- **A quasi-polynomial lower bound for syntactically multilinear circuits computing the
cycle-and-minor function.**
For every characteristic `p` there is `d₀` such that over every field of characteristic `p`, for
`d ≥ d₀`, a syntactically multilinear circuit with `s` gates computing the multilinear
representative of the cycle-and-minor function has
`d ^ ((log₂ d) ^ (1/3) / 1600²) < 1 + 3 (d + 1)² (d² + s + 1)`. -/
theorem rpow_logb_lt_size_of_syntacticallyMultilinear (p : ℕ) (hp : p = 0 ∨ p.Prime) :
    ∃ d₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ d ≥ d₀,
      ∀ A : Circuit (arithSignature F) (CycleMinor.inputs d) 1, A.IsSyntacticallyMultilinear →
        A.ComputesMultilinear (cycleMinorFn d) →
          (d : ℝ) ^ (Real.logb 2 d ^ (1 / 3 : ℝ) / 1600 ^ 2) <
            ((1 + 3 * (d + 1) ^ 2 * (d * d + (A.size + 1)) : ℕ) : ℝ) := by
  obtain ⟨d₀, h⟩ := rpow_logb_lt_of_hcComponentSize_le.{u} p hp
  exact ⟨d₀, fun F _ _ d hd A hA hf =>
    h F d hd _ (hcComponentSize_le_of_syntacticallyMultilinear A hA hf)⟩

/-- **A quasi-polynomial lower bound for d-Ds computing the cycle-and-minor function.** There is
`d₀` such that for `d ≥ d₀`, a d-D with `s` gates computing the cycle-and-minor function has
`d ^ ((log₂ d) ^ (1/3) / 1600²) < 1 + 3 (d + 1)² (d² + 4 s + 1)`. -/
theorem Circuit.IsDeterministicDecomposable.rpow_logb_lt_size :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ c : Circuit Boolean.signature (CycleMinor.inputs d) 1,
      c.IsDeterministicDecomposable →
        c.Computes Boolean.interpretation (single (cycleMinorFn d)) →
          (d : ℝ) ^ (Real.logb 2 d ^ (1 / 3 : ℝ) / 1600 ^ 2) <
            ((1 + 3 * (d + 1) ^ 2 * (d * d + (4 * c.size + 1)) : ℕ) : ℝ) := by
  obtain ⟨d₀, h⟩ := rpow_logb_lt_of_hcComponentSize_le.{0} 2 (Or.inr Nat.prime_two)
  exact ⟨d₀, fun d hd c hc hf => h (ZMod 2) d hd _ (hc.hcComponentSize_le (K := ZMod 2) hf)⟩

end Cslib.Circuits

namespace Cslib.BranchingPrograms.NBP

open Cslib.Circuits Cslib.Circuits.CycleMinor

/-- **A quasi-polynomial lower bound for read-once parity programs computing the cycle-and-minor
function.** There is
`d₀` such that for `d ≥ d₀`, a syntactic read-once parity branching program with `w` wires
computing the cycle-and-minor function has
`d ^ ((log₂ d) ^ (1/3) / 1600²) < 1 + 3 (d + 1)² (d² + 2 + 5 w + 1)`. -/
theorem rpow_logb_lt_wireCount :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {n : ℕ} (P : NBP (Fin (CycleMinor.inputs d)) Bool n), P.IsReadOnce →
      (∀ z, P.AcceptsParity z ↔ cycleMinorFn d z = true) →
        (d : ℝ) ^ (Real.logb 2 d ^ (1 / 3 : ℝ) / 1600 ^ 2) <
          ((1 + 3 * (d + 1) ^ 2 * (d * d + (2 + 5 * P.wireCount + 1)) : ℕ) : ℝ) := by
  obtain ⟨d₀, h⟩ := rpow_logb_lt_of_hcComponentSize_le.{0} 2 (Or.inr Nat.prime_two)
  exact ⟨d₀, fun d hd n P hP hf => h (ZMod 2) d hd _ (hcComponentSize_le (K := ZMod 2) hP hf)⟩

end Cslib.BranchingPrograms.NBP
