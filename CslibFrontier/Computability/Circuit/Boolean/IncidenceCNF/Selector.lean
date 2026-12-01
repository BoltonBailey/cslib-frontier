/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Spin

/-!
# The exact selector

Let `L` be an integer linear form in the marks of a set `A` of vertices, with values in
`[-R, R]`. Join `2 R + 1` *selector* vertices to `A`, selector `j` with weight `ρ ^ a` to a vertex
of coefficient `a`, marked weight `γ` and unmarked weight `-γ ρ ^ (j - R)`. Summing over the marks
of selector `j` gives `γ (ρ ^ L - ρ ^ (j - R))`, which vanishes exactly when `L = j - R` if the
powers of `ρ` are distinct. Making the selector for a value `k` inert (weights `0` and `1`), the
product over the selectors is a nonzero constant when `L = k` and zero otherwise
(`Cslib.Circuits.IncidenceCNF.prod_selector`). This is Lemma 7 of the manuscript of #8623
[Anonymous, Lemma 7][Anonymous2026MonotoneCNF]. Selectors for several forms share the vertices of
`A`.

## Main definitions

* `Cslib.Circuits.IncidenceCNF.selectorIn`, `Cslib.Circuits.IncidenceCNF.selectorOut`: the weights
  of the selectors of one form.

## Main results

* `Cslib.Circuits.IncidenceCNF.prod_offTarget_eq_zero`,
  `Cslib.Circuits.IncidenceCNF.prod_offTarget_ne_zero`: products of selector factors over the values
  other than the target, shared with the Vandermonde selectors.
* `Cslib.Circuits.IncidenceCNF.prod_selector`: the product over the selectors of one form.
* `Cslib.Circuits.IncidenceCNF.spinSum_smul`: rescaling the weights of each vertex.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Lemma 7][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open Finset

/-- **Rescaling the weights of each vertex** rescales a spin sum by the product of the factors. -/
theorem spinSum_smul {V S ι : Type*} [Fintype V] [DecidableEq V] [CommRing S] [Fintype ι]
    (s α β : V → S) (e : ι → Edge V) (w : ι → S) :
    spinSum (fun v => s v * α v) (fun v => s v * β v) e w = (∏ v, s v) * spinSum α β e w := by
  rw [spinSum, spinSum, mul_sum]
  refine Fintype.sum_congr _ _ fun x => ?_
  rw [← mul_assoc, ← prod_mul_distrib]
  congr 2
  funext v
  split_ifs <;> rfl

variable {K : Type*} [Field K]

/-! ### Selectors off the target -/

/-- **A selector at the value.** A product of selector factors `γ (b - a_i)` over the values `a_i`
of the selectors other than the target vanishes when some `a_i` is the value `b`. -/
theorem prod_offTarget_eq_zero {ι : Type*} (s : Finset ι) (γ b : K) (a : ι → K) {j : ι}
    (hj : j ∈ s) (h : a j = b) : ∏ i ∈ s, (-γ * a i + γ * b) = 0 :=
  prod_eq_zero hj (by rw [h]; ring)

/-- **No selector at the target.** A product of selector factors `γ (b - a_i)` is nonzero when
`γ ≠ 0` and no `a_i` is `b`. -/
theorem prod_offTarget_ne_zero {ι : Type*} (s : Finset ι) {γ b : K} (a : ι → K) (hγ : γ ≠ 0)
    (h : ∀ i ∈ s, a i ≠ b) : ∏ i ∈ s, (-γ * a i + γ * b) ≠ 0 :=
  prod_ne_zero_iff.mpr fun i hi => by
    rw [show -γ * a i + γ * b = γ * (b - a i) by ring]
    exact mul_ne_zero hγ (sub_ne_zero.mpr (h i hi).symm)

/-! ### Selectors for a bounded form -/

/-- The marked weight of the selector for the value `j - R` of a form with target `k`: `γ`, or `0`
for the inert selector `j - R = k`. -/
@[expose] def selectorIn (R : ℕ) (k : ℤ) (γ : K) (j : Fin (2 * R + 1)) : K :=
  if (j : ℤ) - R = k then 0 else γ

/-- The unmarked weight of the selector for the value `j - R` of a form with target `k`:
`-γ ρ ^ (j - R)`, or `1` for the inert selector. -/
@[expose] noncomputable def selectorOut (R : ℕ) (k : ℤ) (γ ρ : K) (j : Fin (2 * R + 1)) : K :=
  if (j : ℤ) - R = k then 1 else -γ * ρ ^ ((j : ℤ) - R)

/-- The constant of the selectors of a form with target `k`. -/
@[expose] noncomputable def selectorConst (R : ℕ) (k : ℤ) (γ ρ : K) : K :=
  ∏ j : Fin (2 * R + 1), (selectorOut R k γ ρ j + selectorIn R k γ j * ρ ^ k)

/-- The inert selector contributes `1`: the product over the selectors is the product over the
values other than the target. -/
private theorem prod_selector_eq_offTarget (R : ℕ) (k L : ℤ) (γ ρ : K) :
    ∏ j : Fin (2 * R + 1), (selectorOut R k γ ρ j + selectorIn R k γ j * ρ ^ L) =
      ∏ j ∈ univ.filter (fun j : Fin (2 * R + 1) => (j : ℤ) - R ≠ k),
        (-γ * ρ ^ ((j : ℤ) - R) + γ * ρ ^ L) := by
  rw [prod_filter]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : (j : ℤ) - R = k <;> simp [selectorOut, selectorIn, h]

/-- **The exact selector.** If the value `L` lies in `[-R, R]`, then the product over the
selectors is `selectorConst` when `L = k` and zero otherwise. -/
theorem prod_selector (R : ℕ) {k L : ℤ} (γ ρ : K) (hL : |L| ≤ R) :
    ∏ j : Fin (2 * R + 1), (selectorOut R k γ ρ j + selectorIn R k γ j * ρ ^ L) =
      if L = k then selectorConst R k γ ρ else 0 := by
  split_ifs with h
  · rw [h, selectorConst]
  · have hj : (L + R).toNat < 2 * R + 1 := by
      rw [abs_le] at hL; omega
    have hval : ((⟨(L + R).toNat, hj⟩ : Fin (2 * R + 1)) : ℤ) - R = L := by
      rw [abs_le] at hL; simp only; omega
    rw [prod_selector_eq_offTarget]
    exact prod_offTarget_eq_zero _ γ _ (fun j : Fin (2 * R + 1) => ρ ^ ((j : ℤ) - R))
      (mem_filter.2 ⟨mem_univ _, by rw [hval]; exact h⟩) (by simp only [hval])

/-- The constant of the selectors is nonzero when `γ ≠ 0`, the powers `ρ ^ i`, `-R ≤ i ≤ R`, are
distinct and the target lies in `[-R, R]`. -/
theorem selectorConst_ne_zero (R : ℕ) {k : ℤ} {γ ρ : K} (hγ : γ ≠ 0)
    (hpow : ∀ i j : ℤ, |i| ≤ R → |j| ≤ R → ρ ^ i = ρ ^ j → i = j) (hk : |k| ≤ R) :
    selectorConst R k γ ρ ≠ 0 := by
  rw [selectorConst, prod_selector_eq_offTarget]
  refine prod_offTarget_ne_zero _ (fun j : Fin (2 * R + 1) => ρ ^ ((j : ℤ) - R)) hγ
    fun j hj hpj => (mem_filter.1 hj).2 (hpow _ _ ?_ hk hpj)
  have := j.isLt; rw [abs_le]; omega

end Cslib.Circuits.IncidenceCNF
