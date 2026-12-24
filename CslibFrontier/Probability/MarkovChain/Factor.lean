/-
Copyright (c) 2026 Vincent Liew, Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Ilakkuvaselvi Manoharan
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.Spectral
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.SumRing

/-!
# Factors of Markov chains

A map of state spaces exhibits a chain as a factor when pushing each step forward along the map
gives the corresponding step of the factor chain. The same map relates the lazy chains and their
powers, sends stationary laws to stationary laws, and preserves weighted transition sums when the
weight on the original states is pulled back along the map.

For the finite-state partition formulation and the Markov property of the projected process, see
[Kemeny and Snell, §6.3][KemenySnell1976]. The factor criterion here uses discrete state types
with PMF transitions.

## Main definitions

* `Cslib.Probability.MarkovChain.Factor`: a map relating the one-step kernels of two chains.

## Main results

* `Cslib.Probability.MarkovChain.Factor.existsUnique_iff_map_eq_on_fibers`: a surjective
  state map admits a unique factor chain exactly when its projected transition laws agree on fibers.
* `Cslib.Probability.MarkovChain.Factor.bind_map_eq`: a factor map intertwines distributions.
* `Cslib.Probability.MarkovChain.Factor.lazy` and `Cslib.Probability.MarkovChain.Factor.pow`:
  the same map relates lazy chains and powers.
* `Cslib.Probability.MarkovChain.Factor.isStationary`: stationary laws push forward.
* `Cslib.Probability.MarkovChain.Factor.sum_energy`: weighted transition sums agree.
-/

public section

namespace Cslib.Probability.MarkovChain

/-- `Kv` is the factor of `K` along `f`: its step from `f x` is the image of the step of `K` from
`x`. -/
@[expose] def Factor {α β : Type*} (K : MarkovChain α) (Kv : MarkovChain β) (f : α → β) : Prop :=
  ∀ x, Kv (f x) = (K x).map f

namespace Factor

variable {α β : Type*} {K : MarkovChain α} {Kv : MarkovChain β} {f : α → β}

/-- The projection of an evolved distribution is the evolution of the projected distribution. -/
theorem bind_map_eq (h : Factor K Kv f) (μ : PMF α) :
    (μ.map f).bind Kv = (μ.bind K).map f := by
  rw [PMF.bind_map, PMF.map_bind]
  exact congrArg (fun rows : α → PMF β => μ.bind rows) (funext h)

/-- A surjective state map admits a unique factor chain exactly when the projected transition
law is constant on every fiber of the map. -/
theorem existsUnique_iff_map_eq_on_fibers (K : MarkovChain α) (f : α → β)
    (hf : Function.Surjective f) :
    (∃! L : MarkovChain β, Factor K L f) ↔
      ∀ ⦃x z : α⦄, f x = f z → (K x).map f = (K z).map f := by
  constructor
  · rintro ⟨L, hL, _⟩ x z hxz
    rw [← hL x, ← hL z, hxz]
  · intro h
    obtain ⟨s, hs⟩ := hf.hasRightInverse
    let L : MarkovChain β := ⟨fun y => (K (s y)).map f⟩
    have hL : Factor K L f := fun x => h (hs (f x))
    refine ⟨L, hL, fun L' hL' => MarkovChain.ext ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact (hL' x).trans (hL x).symm

/-- A factor map also intertwines the lazy chains. -/
theorem lazy (h : Factor K Kv f) : Factor K.lazy Kv.lazy f := fun x => by
  ext w
  rw [MarkovChain.lazy_apply_eq, h x, ← PMF.pure_map, PMF.map_apply, PMF.map_apply,
    PMF.map_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  congr 1
  funext a
  rw [MarkovChain.lazy_apply_eq]
  split_ifs <;> simp

/-- A factor map also intertwines the powers of the chains. -/
theorem pow (h : Factor K Kv f) : ∀ j : ℕ, Factor (K ^ j) (Kv ^ j) f
  | 0 => fun x => by simp [PMF.pure_map]
  | j + 1 => fun x => by
    rw [pow_succ_apply', pow_succ_apply', h x]
    exact (pow h j).bind_map_eq (K x)

/-- The image of a stationary law is stationary for the factor chain. -/
theorem isStationary (h : Factor K Kv f) {μ : PMF α} (hK : K.IsStationary μ) :
    Kv.IsStationary (μ.map f) :=
  (h.bind_map_eq μ).trans (congrArg (PMF.map f) hK)

/-- A weighted transition sum for the factor chain equals the original chain's sum with the
weight pulled back along the factor map. -/
theorem sum_energy [Fintype α] [Fintype β] (h : Factor K Kv f) (μ : PMF α)
    (F : β → β → ℝ) :
    ∑ v, ∑ w, ((μ.map f) v).toReal * (Kv v w).toReal * F v w =
      ∑ x, ∑ y, (μ x).toReal * (K x y).toReal * F (f x) (f y) := by
  have e1 : ∑ v, ∑ w, ((μ.map f) v).toReal * (Kv v w).toReal * F v w =
      ∑ v, ((μ.map f) v).toReal * ∑ w, (Kv v w).toReal * F v w := by sum_ring
  rw [e1, Cslib.Probability.PMF.sum_map_mul μ f fun v => ∑ w, (Kv v w).toReal * F v w]
  sum_ring [show ∀ a, Kv.step (f a) = (K a).map f from h, Cslib.Probability.PMF.sum_map_mul]

end Factor

end Cslib.Probability.MarkovChain
