/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Masking.Components

/-!
# Domain-oriented masked multipliers under glitches and register transitions

A masked hardware gadget computes on shares with fresh randomness `ω`, uniform on a finite set `Ω`
and drawn afresh for every trace. Its leakage is modelled by *components*: each glitch-extended
combinational cone, together with the registers it feeds, leaks an arbitrary function of the values
it depends on (its *view*). Register transitions `h (old, new)` and glitches between two consecutive
evaluations are covered by letting the secret be the **pair of consecutive inputs** and every
component see its views in both evaluations (`viewLaw`). If every view is a fixed function of a
secret-dependent permutation of the randomness, every component's marginal law is independent of
the secret (`Cslib.Probability.viewLaw_marginal`), and the Gaussian bound of
`Privacy/DifferentialPrivacy/Masking/Components` applies: `N` traces are
`(N c + log (1 / δ), δ)`-pairwise close, `c = componentCost n A σsq` of second order in the
components' signal-to-noise ratios (`Cslib.Probability.pairwiseClose_pi_gaussianMixture_gadget`).

**DOM multipliers** (Gross, Mangard and Korak [GrossMangardKorak2016]), as used in masked AES
S-boxes over `GF(2⁴)` and `GF(2²)`, here over any finite ring (both functional correctness and
component-level equidistribution hold over any ring):
* **DOM-independent** (`domIndepView`): mutually independent fresh shares `(x₀, x - x₀)`,
  `(y₀, y - y₀)`, cross products reshared with opposite signs `+ z` and `- z` so the output shares
  sum to `x y` over any ring (`Cslib.Probability.domIndepView₁_correct`); four components (the two
  domains with their inner products and stored reshared cross terms, and the two cross-domain
  cones). Each view is a permutation of `(x₀, y₀, z)`
  (`Cslib.Probability.domIndepView_equidistributed`).
* **DOM-dependent**, the optimized version with blinding (`domDepView`, `domDepViewLaw`): `y`
  blinded by `z₀`, and the correction terms `x₀ z₀ + z₁` and `x₁ z₀ - z₁` reshared with opposite
  signs so the output shares sum to `x y` over any ring (`Cslib.Probability.domDepView₁_correct`);
  six components (two blinding cones, two correction cones, two calculation cones). Given any
  secret-indexed input-sharing family whose domain-0 marginal `(x₀, y₀)` and domain-1 marginal
  `(x - x₀, y - y₀)` are each independent of the secret, paired with independent uniform internal
  masks `(z₀, z₁)`, every component's view has a secret-independent marginal
  (`Cslib.Probability.domDepView_equidistributed`, `Cslib.Probability.domDepViewLaw_marginal`).
  This covers both mutually independent sharings and **same-domain-aligned** dependent sharings such
  as `y₀ = x₀` or `yᵢ = L xᵢ` for an additive map `L`; cross-domain dependent sharings (such as
  `y₀ = x - x₀` for `y = x`) violate domain-0 marginal independence because calculation cone 4
  observes `(x₀, y₀)` jointly without an intervening register.
The headlines are `Cslib.Probability.pairwiseClose_pi_gaussianMixture_domIndep` and
`Cslib.Probability.pairwiseClose_pi_gaussianMixture_domDep`; with the previous input fixed and its
masks fresh, the current inputs are pairwise close with the same cost
(`Cslib.Probability.pairwiseClose_pi_gaussianMixture_domIndep_prev`).

**Scope.** For DOM-independent, the input sharings are mutually independent and uniform (the
multiplier stand-alone). For DOM-dependent, the input sharings may be dependent across the two
multiplicands provided each share domain `(x₀, y₀)` and `(x₁, y₁)` separately has a
secret-independent law (same-domain alignment), while the multiplier's own masks `(z₀, z₁)` are
fresh and uniform. In an S-box where randomness is partly reused across S-box instances or multiple
stages are composed, that composition is a separate step. Functional correctness over any ring is
proved in `Cslib.Probability.domIndepView₁_correct` and `Cslib.Probability.domDepView₁_correct`.
The statements and proofs are ours. Inline `private example`s at the end check the views over
`GF(2)` (including same-domain dependent `y₀ = x₀` and cross-domain leakage `y₀ = x - x₀`) and over
`ZMod 3` (including ring-general correctness and the failure of `+ z` / `+ z₁` in characteristic
`≠ 2`), and instantiate the pairwise-close bounds.

## Main definitions

* `Cslib.Probability.viewLaw`: the law of a gadget's component views.
* `Cslib.Probability.domIndepView`, `Cslib.Probability.domDepView`: the multipliers' views.
* `Cslib.Probability.domDepViewLaw`, `Cslib.Probability.domDepMarginal`: the DOM-dependent view law
  and component marginals for secret-indexed input-sharing families.

## Main results

* `Cslib.Probability.viewLaw_marginal`: equidistributed views have secret-independent marginals.
* `Cslib.Probability.pairwiseClose_pi_gaussianMixture_gadget`: the gadget bound.
* `Cslib.Probability.domIndepView₁_correct`, `Cslib.Probability.domDepView₁_correct`: functional
  correctness of both multipliers over any ring.
* `Cslib.Probability.domIndepView_equidistributed`, `Cslib.Probability.domDepView_equidistributed`,
  `Cslib.Probability.domDepViewLaw_marginal`.
* `Cslib.Probability.pairwiseClose_pi_gaussianMixture_domIndep`,
  `Cslib.Probability.pairwiseClose_pi_gaussianMixture_domIndep_prev`,
  `Cslib.Probability.pairwiseClose_pi_gaussianMixture_domDep`.

## References

* [H. Gross, S. Mangard, T. Korak, *Domain-Oriented Masking: Compact Masked Hardware
  Implementations with Arbitrary Protection Order*][GrossMangardKorak2016]
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

/-! ### Gadgets: views of components as functions of the secret and the randomness -/

section Views

variable {S Ω U : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace U]
  [MeasurableSingletonClass U] {m : ℕ}

/-- **The law of the component views of a gadget.** The randomness `ω` is uniform on the finite
set `Ω`, and under secret `s` component `i` sees the view `V s ω i`. -/
@[expose] noncomputable def viewLaw (V : S → Ω → Fin m → U) (s : S) : Measure (Fin m → U) :=
  ∑ ω, (Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.dirac (V s ω)

instance (V : S → Ω → Fin m → U) (s : S) : IsProbabilityMeasure (viewLaw V s) := by
  constructor
  simp only [viewLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

omit [Nonempty Ω] [MeasurableSpace U] [MeasurableSingletonClass U] in
/-- The `π`-average of a function is its average over the randomness through `g`. -/
private theorem sum_marginal_mul [Fintype U] [DecidableEq U] (g : Ω → U) (f : U → ℝ) :
    ∑ u, ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, if g ω = u then 1 else 0) * f u =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f (g ω) := by
  simp only [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]
  simp

omit [Nonempty Ω] in
/-- Averages over the view law are averages over the randomness. -/
theorem sum_measureReal_viewLaw_mul [Fintype U] (V : S → Ω → Fin m → U)
    (s : S) (h : (Fin m → U) → ℝ) :
    ∑ x, (viewLaw V s).real {x} * h x = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, h (V s ω) := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [viewLaw]
  convert sum_marginal_mul (V s) h using 3 with x
  simp only [measureReal_def, viewLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    mul_sum]
  rw [ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hx : V s ω = x <;>
    simp [Measure.dirac_apply' _ (measurableSet_singleton x), hx]

omit [Nonempty Ω] in
/-- **Equidistributed views give secret-independent marginals.** If the view of component `i`
under secret `s` is a fixed function `g` of a re-parametrization of the randomness, then the
marginal of that component under `s` is the law of `g ω`. -/
theorem viewLaw_marginal [Fintype U] [DecidableEq U] {V : S → Ω → Fin m → U} {s : S} {i : Fin m}
    {g : Ω → U} (hV : ∃ e : Ω ≃ Ω, ∀ ω, V s ω i = g (e ω)) (h : U → ℝ) :
    ∑ x, (viewLaw V s).real {x} * h (x i) =
      ∑ u, ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, if g ω = u then 1 else 0) * h u := by
  obtain ⟨e, he⟩ := hV
  rw [sum_measureReal_viewLaw_mul V s fun x => h (x i), sum_marginal_mul]
  simp only [he, e.sum_comp fun ω => h (g ω)]

/-- **Masked gadgets with equidistributed views are pairwise close (Rényi order 2).** A gadget
with `n + 1` leakage components draws its randomness uniformly on `Ω` afresh for every trace;
under secret `s` component `i` sees `V s ω i`, and every view is a fixed function `g i` of a
re-parametrization of the randomness (so its law does not depend on the secret). If in trace `j`
of `N` every sample is `∑ i, ℓ j i (V s ω i) k` plus Gaussian noise of variance `v ≥ σsq > 0`,
independent across samples and traces, and every leakage vector of component `i` at a view
`g i ω₀` it can take is within `A i` of its average over the randomness, the records are pairwise
close with the second-order cost of `pairwiseClose_pi_gaussianMixture_components`. Leakage at
views that never occur is unconstrained. -/
theorem pairwiseClose_pi_gaussianMixture_gadget [Fintype U] {n : ℕ}
    {V : S → Ω → Fin (n + 1) → U} {g : Fin (n + 1) → Ω → U}
    (hV : ∀ s i, ∃ e : Ω ≃ Ω, ∀ ω, V s ω i = g i (e ω)) {N d : ℕ}
    {ℓ : Fin N → Fin (n + 1) → U → Fin d → ℝ} {A : Fin (n + 1) → ℝ} {σsq : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hA : ∀ j i ω₀, ∑ k, (ℓ j i (g i ω₀) k - (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, ℓ j i (g i ω) k) ^ 2 ≤
      A i ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose
      (fun s => Measure.pi fun j => gaussianMixture (viewLaw V s) (fun x => ∑ i, ℓ j i (x i)) v)
      (N * componentCost n A σsq + Real.log (1 / δ)) (ENNReal.ofReal δ) := by
  classical
  set ℓ' : Fin N → Fin (n + 1) → U → Fin d → ℝ := fun j i u =>
    if u ∈ Set.range (g i) then ℓ j i u
    else fun k => (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, ℓ j i (g i ω) k
  have hmix (s : S) (j : Fin N) :
      gaussianMixture (viewLaw V s) (fun x => ∑ i, ℓ j i (x i)) v =
        gaussianMixture (viewLaw V s) (fun x => ∑ i, ℓ' j i (x i)) v := by
    rw [gaussianMixture_eq_sum, gaussianMixture_eq_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : viewLaw V s {x} = 0
    · simp [hx]
    obtain ⟨ω, rfl⟩ : ∃ ω, V s ω = x := by
      by_contra! h
      exact hx <| by simp [viewLaw, Measure.dirac_apply' _ (measurableSet_singleton x), h]
    have hr (i : Fin (n + 1)) : V s ω i ∈ Set.range (g i) :=
      (hV s i).elim fun e he => ⟨e ω, (he ω).symm⟩
    simp only [ℓ', hr, ite_true]
  simp only [hmix]
  exact pairwiseClose_pi_gaussianMixture_components (U := fun _ => U) (viewLaw V)
    (fun i u => (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, if g i ω = u then 1 else 0)
    (fun s i h => viewLaw_marginal (hV s i) h) hσ hv
    (fun j i u => by
      simp only [sum_marginal_mul (g i) fun u' => ℓ' j i u' _, ℓ', Set.mem_range_self, ite_true]
      split_ifs with hu
      · obtain ⟨ω₀, rfl⟩ := hu
        exact hA j i ω₀
      · simpa using sq_nonneg (A i)) hδ

end Views

/-! ### The DOM-independent multiplier -/

section DomIndep

variable {F : Type*} [Ring F]

/-- **The views of a DOM-independent multiplier in one evaluation.** The secret is `(x, y)`, the
randomness `(x₀, y₀, z)`: the shares are `(x₀, x - x₀)` and `(y₀, y - y₀)`, and `z` reshares the
cross-domain products with opposite signs (`+ z` in domain 0 and `- z` in domain 1) so the output
shares sum to `x y` over any ring (`domIndepView₁_correct`). The four leakage components
(glitch-extended cones and the registers they feed, with their transitions) see:
* domain 0: `(x₀, y₀, x₀ (y - y₀) + z)` — the inner product `x₀ y₀` is a function of the first two,
  and the stored cross term `x₀ y₁ + z` is the domain-0 output register;
* domain 1: `(x₁, y₁, x₁ y₀ - z)`;
* the cross-domain cone of `x₀ y₁ + z`: `(x₀, y₁, z)`; that of `x₁ y₀ - z`: `(x₁, y₀, z)`. -/
@[expose] def domIndepView₁ (s : F × F) : F × F × F → Fin 4 → F × F × F
  | (x₀, y₀, z) =>
    ![(x₀, y₀, x₀ * (s.2 - y₀) + z), (s.1 - x₀, s.2 - y₀, (s.1 - x₀) * y₀ - z),
      (x₀, s.2 - y₀, z), (s.1 - x₀, y₀, z)]

/-- **Functional correctness of the DOM-independent multiplier over any ring.** Summing the
domain-0 output share `a₀ * b₀ + r₀` (`x₀ y₀ + (x₀ y₁ + z)`) and the domain-1 output share
`a₁ * b₁ + r₁` (`x₁ y₁ + (x₁ y₀ - z)`) reconstructs `s.1 * s.2`. -/
theorem domIndepView₁_correct (s : F × F) (ω : F × F × F) :
    let (a₀, b₀, r₀) := domIndepView₁ s ω 0
    let (a₁, b₁, r₁) := domIndepView₁ s ω 1
    (a₀ * b₀ + r₀) + (a₁ * b₁ + r₁) = s.1 * s.2 := by
  rcases ω with ⟨x₀, y₀, z⟩
  change (x₀ * y₀ + (x₀ * (s.2 - y₀) + z)) +
    ((s.1 - x₀) * (s.2 - y₀) + ((s.1 - x₀) * y₀ - z)) = s.1 * s.2
  have h0 : x₀ * y₀ + x₀ * (s.2 - y₀) = x₀ * s.2 := by rw [← mul_add, add_sub_cancel]
  have h1 : (s.1 - x₀) * (s.2 - y₀) + (s.1 - x₀) * y₀ = (s.1 - x₀) * s.2 := by
    rw [← mul_add, sub_add_cancel]
  calc (x₀ * y₀ + (x₀ * (s.2 - y₀) + z)) +
          ((s.1 - x₀) * (s.2 - y₀) + ((s.1 - x₀) * y₀ - z))
      = (x₀ * y₀ + x₀ * (s.2 - y₀)) + ((s.1 - x₀) * (s.2 - y₀) + (s.1 - x₀) * y₀) := by abel
    _ = x₀ * s.2 + (s.1 - x₀) * s.2 := by rw [h0, h1]
    _ = s.1 * s.2 := by rw [← add_mul, add_sub_cancel]

/-- **Two consecutive evaluations.** The secret is the pair of consecutive inputs and every
component sees its views in both evaluations, which covers the transition `h (old, new)` of every
register and every glitch of a cone between the two evaluations' inputs. -/
@[expose] def domIndepView (s : Fin 2 → F × F) (ω : Fin 2 → F × F × F) :
    Fin 4 → Fin 2 → F × F × F :=
  fun i e => domIndepView₁ (s e) (ω e) i

/-- The inverses of the views of one evaluation. -/
private def domIndepInv₁ (s : F × F) : Fin 4 → F × F × F → F × F × F :=
  ![fun p => (p.1, p.2.1, p.2.2 - p.1 * (s.2 - p.2.1)),
    fun p => (s.1 - p.1, s.2 - p.2.1, p.1 * (s.2 - p.2.1) - p.2.2),
    fun p => (p.1, s.2 - p.2.1, p.2.2),
    fun p => (s.1 - p.1, p.2.1, p.2.2)]

/-- **Component-level first-order security of the DOM-independent multiplier.** Over any ring,
under glitches and register transitions across two evaluations, every component's view is a
permutation of the randomness, whatever the pair of secrets. -/
theorem domIndepView_equidistributed (s : Fin 2 → F × F) (i : Fin 4) :
    ∃ e : (Fin 2 → F × F × F) ≃ (Fin 2 → F × F × F), ∀ ω, domIndepView s ω i = e ω :=
  ⟨Equiv.piCongrRight fun e => ⟨fun ω => domIndepView₁ (s e) ω i, domIndepInv₁ (s e) i,
    fun ⟨_, _, _⟩ => by fin_cases i <;> simp [domIndepView₁, domIndepInv₁],
    fun ⟨_, _, _⟩ => by fin_cases i <;> simp [domIndepView₁, domIndepInv₁]⟩, fun _ => rfl⟩

end DomIndep

/-! ### The DOM-dependent multiplier -/

section DomDep

variable {F : Type*} [Ring F]

/-- **The views of a DOM-dependent multiplier in one evaluation** (the optimized version with
blinding). The secret is `(x, y)`, the randomness `(x₀, y₀, z₀, z₁)`: the shares are `(x₀, x₁)`,
`(y₀, y₁)`, `y` is blinded by `z₀` and the correction terms `x₀ z₀ + z₁` and `x₁ z₀ - z₁` are
reshared with opposite signs so the output shares sum to `x y` over any ring
(`domDepView₁_correct`). The six leakage components (cones with the registers they feed, unused
coordinates `0`) see:
* the blinding cones `(y₀, z₀)` and `(y₁, z₀)`;
* the correction cones `(x₀, z₀, z₁)` and `(x₁, z₀, z₁)`;
* the two calculation cones, each combining its domain's shares with the other domain's blinded
  register and its own reshared correction: `(x₀, y₀, y₁ + z₀, x₀ z₀ + z₁)` and
  `(x₁, y₁, y₀ + z₀, x₁ z₀ - z₁)`.
Because cones 4 and 5 expose `(x₀, y₀)` and `(x₁, y₁)` jointly, dependent input sharings must be
**same-domain-aligned** (each domain's pair `(x₀, y₀)` and `(x₁, y₁)` separately secret-independent,
such as `y₀ = x₀` or `yᵢ = L xᵢ`). -/
@[expose] def domDepView₁ (s : F × F) : F × F × F × F → Fin 6 → F × F × F × F
  | (x₀, y₀, z₀, z₁) =>
    ![(y₀, z₀, 0, 0), (s.2 - y₀, z₀, 0, 0), (x₀, z₀, z₁, 0), (s.1 - x₀, z₀, z₁, 0),
      (x₀, y₀, s.2 - y₀ + z₀, x₀ * z₀ + z₁),
      (s.1 - x₀, s.2 - y₀, y₀ + z₀, (s.1 - x₀) * z₀ - z₁)]

/-- **Functional correctness of the DOM-dependent multiplier over any ring.** Summing the
domain-0 output share `a₀ * (b₀ + c₀) - d₀` and the domain-1 output share `a₁ * (b₁ + c₁) - d₁`
reconstructs `s.1 * s.2`. -/
theorem domDepView₁_correct (s : F × F) (ω : F × F × F × F) :
    let (a₀, b₀, c₀, d₀) := domDepView₁ s ω 4
    let (a₁, b₁, c₁, d₁) := domDepView₁ s ω 5
    (a₀ * (b₀ + c₀) - d₀) + (a₁ * (b₁ + c₁) - d₁) = s.1 * s.2 := by
  rcases ω with ⟨x₀, y₀, z₀, z₁⟩
  change (x₀ * (y₀ + (s.2 - y₀ + z₀)) - (x₀ * z₀ + z₁)) +
    ((s.1 - x₀) * (s.2 - y₀ + (y₀ + z₀)) - ((s.1 - x₀) * z₀ - z₁)) = s.1 * s.2
  have h0 : x₀ * (y₀ + (s.2 - y₀ + z₀)) = x₀ * s.2 + x₀ * z₀ := by
    rw [← add_assoc, add_sub_cancel, mul_add]
  have h1 : (s.1 - x₀) * (s.2 - y₀ + (y₀ + z₀)) = (s.1 - x₀) * s.2 + (s.1 - x₀) * z₀ := by
    rw [← add_assoc, sub_add_cancel, mul_add]
  calc (x₀ * (y₀ + (s.2 - y₀ + z₀)) - (x₀ * z₀ + z₁)) +
          ((s.1 - x₀) * (s.2 - y₀ + (y₀ + z₀)) - ((s.1 - x₀) * z₀ - z₁))
      = (x₀ * s.2 + x₀ * z₀ - (x₀ * z₀ + z₁)) +
          ((s.1 - x₀) * s.2 + (s.1 - x₀) * z₀ - ((s.1 - x₀) * z₀ - z₁)) := by rw [h0, h1]
    _ = x₀ * s.2 + (s.1 - x₀) * s.2 := by abel
    _ = s.1 * s.2 := by rw [← add_mul, add_sub_cancel]

/-- Two consecutive evaluations, as for `domIndepView`. -/
@[expose] def domDepView (s : Fin 2 → F × F) (ω : Fin 2 → F × F × F × F) :
    Fin 6 → Fin 2 → F × F × F × F :=
  fun i e => domDepView₁ (s e) (ω e) i

/-- The secret-independent shape of each view. -/
@[expose] def domDepShape : Fin 6 → F × F × F × F → F × F × F × F :=
  ![fun | (_, y₀, z₀, _) => (y₀, z₀, 0, 0), fun | (_, y₀, z₀, _) => (y₀, z₀, 0, 0),
    fun | (x₀, _, z₀, z₁) => (x₀, z₀, z₁, 0), fun | (x₀, _, z₀, z₁) => (x₀, z₀, z₁, 0), id, id]

/-- For fixed secret `s` and domain-0 input shares `xy = (x₀, y₀)`, the internal-mask bijection
`(z₀, z₁) ↦ w` expressing component `i` of `domDepView₁` through `domDepShape`. -/
private def domDepMaskEquiv₁ (s xy : F × F) : Fin 6 → (F × F) ≃ (F × F)
  | 0 => Equiv.refl _
  | 1 => Equiv.refl _
  | 2 => Equiv.refl _
  | 3 => Equiv.refl _
  | 4 => ⟨fun z => (s.2 - xy.2 + z.1, xy.1 * z.1 + z.2),
      fun w => (w.1 - (s.2 - xy.2), w.2 - xy.1 * (w.1 - (s.2 - xy.2))),
      fun ⟨_, _⟩ => by simp, fun ⟨_, _⟩ => by simp⟩
  | 5 => ⟨fun z => (xy.2 + z.1, (s.1 - xy.1) * z.1 - z.2),
      fun w => (w.1 - xy.2, (s.1 - xy.1) * (w.1 - xy.2) - w.2),
      fun ⟨_, _⟩ => by simp, fun ⟨_, _⟩ => by simp⟩

/-- Factoring `domDepView₁` into the active domain's share pair and the mask bijection
`domDepMaskEquiv₁`. -/
private theorem domDepView₁_eq_domDepShape (s xy z : F × F) (i : Fin 6) :
    domDepView₁ s (xy.1, xy.2, z.1, z.2) i =
      let xy' := if i.val % 2 = 0 then xy else (s.1 - xy.1, s.2 - xy.2)
      let w := domDepMaskEquiv₁ s xy i z
      domDepShape i (xy'.1, xy'.2, w.1, w.2) := by
  fin_cases i <;> rfl

/-- **Component-level first-order security of the DOM-dependent multiplier for aligned input
sharings.** Over any ring, under glitches and register transitions across two evaluations, suppose
for a fixed component `i` the active domain's input shares—domain-0 shares `share r` (`(x₀, y₀)`)
when `i.val % 2 = 0`, or domain-1 shares `(x - x₀, y - y₀)` when `i.val % 2 ≠ 0`—are a permutation
of a secret-independent shape `g` (covering both mutually independent sharings and
same-domain-aligned dependent sharings such as `y₀ = x₀` or `yᵢ = L xᵢ`). Paired with independent
internal masks `(z₀, z₁)`, component `i`'s view is a fixed shape of a permutation of
`(r, z₀, z₁)`. -/
theorem domDepView_equidistributed {Ω₀ : Type*} (s : Fin 2 → F × F)
    (share g : Ω₀ → Fin 2 → F × F) (i : Fin 6)
    (h : ∃ e : Ω₀ ≃ Ω₀, ∀ r,
      (if i.val % 2 = 0 then share r
        else fun k => ((s k).1 - (share r k).1, (s k).2 - (share r k).2)) = g (e r)) :
    ∃ e : (Ω₀ × (Fin 2 → F × F)) ≃ (Ω₀ × (Fin 2 → F × F)), ∀ ω,
      domDepView s (fun k => ((share ω.1 k).1, (share ω.1 k).2, (ω.2 k).1, (ω.2 k).2)) i =
        (fun ω' k => domDepShape i
          ((g ω'.1 k).1, (g ω'.1 k).2, (ω'.2 k).1, (ω'.2 k).2)) (e ω) := by
  obtain ⟨eIn, heIn⟩ := h
  let φ (r : Ω₀) : (Fin 2 → F × F) ≃ (Fin 2 → F × F) :=
    Equiv.piCongrRight fun k => domDepMaskEquiv₁ (s k) (share r k) i
  refine ⟨⟨fun p => (eIn p.1, φ p.1 p.2),
    fun q => (eIn.symm q.1, (φ (eIn.symm q.1)).symm q.2),
    fun ⟨_, _⟩ => by simp, fun ⟨_, _⟩ => by simp⟩, fun ⟨r, z⟩ => funext fun k => ?_⟩
  rw [domDepView, domDepView₁_eq_domDepShape]
  have h' : (if i.val % 2 = 0 then share r k
      else ((s k).1 - (share r k).1, (s k).2 - (share r k).2)) = g (eIn r) k := by
    simpa only [apply_ite (fun f : Fin 2 → F × F => f k)] using congrFun (heIn r) k
  rw [h']
  rfl

end DomDep

/-! ### Gaussian traces of the multipliers -/

section Traces

variable {F : Type*} [Ring F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
  {N d : ℕ} {σsq : ℝ} {v : ℝ≥0} {δ : ℝ}

/-- **DOM-independent multiplier traces are pairwise close.** A trace records two consecutive
evaluations of a DOM-independent multiplier over the finite ring `F` with fresh uniform randomness;
the secret is the pair of consecutive inputs. Every sample is the sum of arbitrary leakage functions
`ℓ j i` of the four components' views (glitch-extended cones and register transitions across the
two evaluations) plus Gaussian noise of variance `v ≥ σsq > 0`. If every leakage vector of
component `i` is within `A i` of its average over the randomness, the records of all pairs of
inputs are `(N c + log (1 / δ), δ)`-pairwise close with the second-order cost
`c = componentCost 3 A σsq`. -/
theorem pairwiseClose_pi_gaussianMixture_domIndep
    {ℓ : Fin N → Fin 4 → (Fin 2 → F × F × F) → Fin d → ℝ} {A : Fin 4 → ℝ} (hσ : 0 < σsq)
    (hv : σsq ≤ v)
    (hA : ∀ j i u, ∑ k, (ℓ j i u k - (Fintype.card (Fin 2 → F × F × F) : ℝ)⁻¹ *
      ∑ ω, ℓ j i ω k) ^ 2 ≤ A i ^ 2) (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s : Fin 2 → F × F => Measure.pi fun j =>
        gaussianMixture (viewLaw domIndepView s) (fun x => ∑ i, ℓ j i (x i)) v)
      (N * componentCost 3 A σsq + Real.log (1 / δ)) (ENNReal.ofReal δ) :=
  pairwiseClose_pi_gaussianMixture_gadget (n := 3) (V := domIndepView) (g := fun _ => id)
    (fun s i => domIndepView_equidistributed s i) hσ hv hA hδ

/-- **The previous evaluation as fresh-masked context.** With the previous input `p` fixed (any
value, its masks fresh), the records of the current inputs are pairwise close with the same cost:
the restriction of `pairwiseClose_pi_gaussianMixture_domIndep` to pairs `(p, x)`. -/
theorem pairwiseClose_pi_gaussianMixture_domIndep_prev
    {ℓ : Fin N → Fin 4 → (Fin 2 → F × F × F) → Fin d → ℝ} {A : Fin 4 → ℝ} (hσ : 0 < σsq)
    (hv : σsq ≤ v)
    (hA : ∀ j i u, ∑ k, (ℓ j i u k - (Fintype.card (Fin 2 → F × F × F) : ℝ)⁻¹ *
      ∑ ω, ℓ j i ω k) ^ 2 ≤ A i ^ 2) (hδ : 0 < δ) (p : F × F) :
    Cslib.Privacy.PairwiseClose (fun x : F × F => Measure.pi fun j =>
        gaussianMixture (viewLaw domIndepView ![p, x]) (fun x => ∑ i, ℓ j i (x i)) v)
      (N * componentCost 3 A σsq + Real.log (1 / δ)) (ENNReal.ofReal δ) :=
  fun x x' B hB => pairwiseClose_pi_gaussianMixture_domIndep hσ hv hA hδ ![p, x] ![p, x'] B hB

/-- **The view law of a DOM-dependent multiplier with secret-indexed input sharings.** Under
secret `s`, the unshared inputs across two consecutive evaluations are `input s`, the domain-0
input shares `(x₀, y₀)` are drawn from `μ_in s`, and the multiplier's internal blinding and
resharing masks `(z₀, z₁)` are drawn independently and uniformly on `Fin 2 → F × F`. -/
@[expose] noncomputable def domDepViewLaw {S : Type*}
    (input : S → Fin 2 → F × F) (μ_in : S → Measure (Fin 2 → F × F)) (s : S) :
    Measure (Fin 6 → Fin 2 → F × F × F × F) :=
  ∑ z : Fin 2 → F × F,
    (Fintype.card (Fin 2 → F × F) : ℝ≥0∞)⁻¹ •
      (μ_in s).map fun xy =>
        domDepView (input s) fun e => ((xy e).1, (xy e).2, (z e).1, (z e).2)

instance {S : Type*} (input : S → Fin 2 → F × F) (μ_in : S → Measure (Fin 2 → F × F)) (s : S)
    [IsProbabilityMeasure (μ_in s)] : IsProbabilityMeasure (domDepViewLaw input μ_in s) := by
  constructor
  simp only [domDepViewLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ,
    measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- **Component marginal of a DOM-dependent multiplier** induced by active-domain input-share
weights `π` (domain-0 shares `(x₀, y₀)` when `i.val % 2 = 0`, domain-1 shares `(x - x₀, y - y₀)`
when `i.val % 2 ≠ 0`), paired with independent uniform internal masks `(z₀, z₁)`. -/
@[expose] noncomputable def domDepMarginal (π : (Fin 2 → F × F) → ℝ) (i : Fin 6)
    (u : Fin 2 → F × F × F × F) : ℝ :=
  open Classical in
  ∑ xy : Fin 2 → F × F, π xy *
    ((Fintype.card (Fin 2 → F × F) : ℝ)⁻¹ *
      ∑ z : Fin 2 → F × F,
        if (fun e => domDepShape i ((xy e).1, (xy e).2, (z e).1, (z e).2)) = u then 1 else 0)

/-- **Component marginals of the DOM-dependent multiplier.** For a secret `s`, component `i`, and
arbitrary input-share measure `μ_in s`, if the active domain's real singleton weights match `π`
(domain-0 shares `(x₀, y₀)` when `i.val % 2 = 0`, or domain-1 shares `(x - x₀, y - y₀)` when
`i.val % 2 ≠ 0`), then the sum of real singleton weights
`∑ x, (domDepViewLaw input μ_in s).real {x} * h (x i)` equals `∑ u, domDepMarginal π i u * h u`.
Because `Measure.real` sends `⊤` to `0`, any infinite singleton atoms of `μ_in s` contribute `0` on
both sides; whenever `μ_in s` is finite (in particular, for probability measures as in
`pairwiseClose_pi_gaussianMixture_domDep`), this sum agrees with the ordinary pushed-forward
component marginal. -/
theorem domDepViewLaw_marginal {S : Type*} (input : S → Fin 2 → F × F)
    (μ_in : S → Measure (Fin 2 → F × F)) (s : S) {π : (Fin 2 → F × F) → ℝ} (i : Fin 6)
    (hπ : ∀ h : (Fin 2 → F × F) → ℝ,
      ∑ xy, (μ_in s).real {xy} *
        h (if i.val % 2 = 0 then xy
          else fun e => ((input s e).1 - (xy e).1, (input s e).2 - (xy e).2)) =
      ∑ xy, π xy * h xy)
    (h : (Fin 2 → F × F × F × F) → ℝ) :
    ∑ x, (domDepViewLaw input μ_in s).real {x} * h (x i) =
      ∑ u, domDepMarginal π i u * h u := by
  classical
  let V (p : (Fin 2 → F × F) × (Fin 2 → F × F)) : Fin 6 → Fin 2 → F × F × F × F :=
    domDepView (input s) fun e => ((p.1 e).1, (p.1 e).2, (p.2 e).1, (p.2 e).2)
  let inv (x : Fin 6 → Fin 2 → F × F × F × F) : (Fin 2 → F × F) × (Fin 2 → F × F) :=
    (fun e => ((x 2 e).1, (x 0 e).1), fun e => ((x 0 e).2.1, (x 2 e).2.2.1))
  let dom1 (xy : Fin 2 → F × F) := fun e => ((input s e).1 - (xy e).1, (input s e).2 - (xy e).2)
  let shape (xy z : Fin 2 → F × F) : Fin 2 → F × F × F × F :=
    fun e => domDepShape i ((xy e).1, (xy e).2, (z e).1, (z e).2)
  let H (xy : Fin 2 → F × F) : ℝ := (Fintype.card (Fin 2 → F × F) : ℝ)⁻¹ * ∑ w, h (shape xy w)
  have hinv : ∀ p, inv (V p) = p := fun ⟨_, _⟩ => rfl
  have hreal (x : Fin 6 → Fin 2 → F × F × F × F) : (domDepViewLaw input μ_in s).real {x} =
      if V (inv x) = x then (Fintype.card (Fin 2 → F × F) : ℝ)⁻¹ * (μ_in s).real {(inv x).1}
      else 0 := by
    have hpre (z : Fin 2 → F × F) : (fun xy : Fin 2 → F × F =>
        domDepView (input s) fun e => ((xy e).1, (xy e).2, (z e).1, (z e).2)) ⁻¹' {x} =
          if z = (inv x).2 ∧ V (inv x) = x then {(inv x).1} else ∅ := by
      ext xy
      split_ifs with hxz
      · exact ⟨fun (hEq : V (xy, z) = x) => congrArg (fun y => (inv y).1) hEq,
          fun (hEq : xy = (inv x).1) =>
            (congrArg V (Prod.ext (x := (xy, z)) hEq hxz.1)).trans hxz.2⟩
      · exact ⟨fun (hEq : V (xy, z) = x) =>
          hxz ⟨congrArg (fun y => (inv y).2) hEq, (congrArg (V ∘ inv) hEq).symm.trans hEq⟩,
          False.elim⟩
    simp only [measureReal_def, domDepViewLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _), hpre,
      apply_ite (μ_in s), measure_empty, mul_ite, mul_zero, ite_and, sum_ite_eq', mem_univ,
      ↓reduceIte]
    split_ifs <;> simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_zero]
  have hinner (xy : Fin 2 → F × F) :
      ∑ z, h (V (xy, z) i) = ∑ w, h (shape (if i.val % 2 = 0 then xy else dom1 xy) w) := by
    let φ := Equiv.piCongrRight fun e => domDepMaskEquiv₁ (input s e) (xy e) i
    refine (sum_congr rfl fun z _ => congrArg h <| funext fun e => ?_).trans
      (φ.sum_comp fun w => h (shape (if i.val % 2 = 0 then xy else dom1 xy) w))
    dsimp only [V]
    rw [domDepView, domDepView₁_eq_domDepShape]
    split_ifs <;> rfl
  rw [← sum_subset (subset_univ (univ.image V)) fun x _ hx => by
    have hne : V (inv x) ≠ x := fun hEq => hx (mem_image.mpr ⟨inv x, mem_univ _, hEq⟩)
    simp only [hreal, hne, ↓reduceIte, zero_mul]]
  rw [sum_image fun _ _ _ _ hEq => Function.LeftInverse.injective hinv hEq, Fintype.sum_prod_type]
  trans ∑ xy, (μ_in s).real {xy} * H (if i.val % 2 = 0 then xy else dom1 xy)
  · refine sum_congr rfl fun xy _ => ?_
    simp only [hreal, hinv, ↓reduceIte, mul_assoc, ← mul_sum, hinner, H]
    rw [mul_left_comm]
  · rw [hπ H]
    simp only [domDepMarginal, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun xy _ => ?_
    rw [sum_congr rfl fun u _ => mul_assoc _ _ _, ← mul_sum, sum_marginal_mul (shape xy) h]

/-- **DOM-dependent multiplier traces are pairwise close for aligned input sharings.** A trace
records two consecutive evaluations of the optimized DOM-dependent multiplier over the finite
ring `F`, where under secret `s` the unshared inputs are `input s`, the domain-0 input shares
`(x₀, y₀)` are drawn from `μ_in s`, and the internal blinding and resharing masks `(z₀, z₁)` are
drawn independently and uniformly. Whenever the domain-0 share marginal `(x₀, y₀)` (`π₀`) and
domain-1 share marginal `(x - x₀, y - y₀)` (`π₁`) are each independent of `s`—covering both
mutually independent sharings and same-domain-aligned dependent sharings such as `y₀ = x₀` or
`yᵢ = L xᵢ`—and every leakage vector of component `i` at a view `u` with positive marginal weight
is within `A i` of its `domDepMarginal (if i.val % 2 = 0 then π₀ else π₁) i`-mean, `N` traces
with Gaussian noise of variance `v ≥ σsq > 0` are `(N c + log (1 / δ), δ)`-pairwise close with
`c = componentCost 5 A σsq`. Leakage at views with zero marginal weight is unconstrained. -/
theorem pairwiseClose_pi_gaussianMixture_domDep {S : Type*}
    (input : S → Fin 2 → F × F) (μ_in : S → Measure (Fin 2 → F × F))
    [∀ s, IsProbabilityMeasure (μ_in s)] {π₀ π₁ : (Fin 2 → F × F) → ℝ}
    (h₀ : ∀ s (h : (Fin 2 → F × F) → ℝ), ∑ xy, (μ_in s).real {xy} * h xy = ∑ xy, π₀ xy * h xy)
    (h₁ : ∀ s (h : (Fin 2 → F × F) → ℝ),
      ∑ xy, (μ_in s).real {xy} *
        h (fun e => ((input s e).1 - (xy e).1, (input s e).2 - (xy e).2)) =
      ∑ xy, π₁ xy * h xy)
    {ℓ : Fin N → Fin 6 → (Fin 2 → F × F × F × F) → Fin d → ℝ} {A : Fin 6 → ℝ}
    (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hA : ∀ j i u, domDepMarginal (if i.val % 2 = 0 then π₀ else π₁) i u ≠ 0 →
      ∑ k, (ℓ j i u k -
        ∑ u', domDepMarginal (if i.val % 2 = 0 then π₀ else π₁) i u' * ℓ j i u' k) ^ 2 ≤
      A i ^ 2)
    (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s => Measure.pi fun j =>
        gaussianMixture (domDepViewLaw input μ_in s) (fun x => ∑ i, ℓ j i (x i)) v)
      (N * componentCost 5 A σsq + Real.log (1 / δ)) (ENNReal.ofReal δ) := by
  classical
  let π (i : Fin 6) := domDepMarginal (if i.val % 2 = 0 then π₀ else π₁) i
  have hmarg (s : S) (i : Fin 6) (h : (Fin 2 → F × F × F × F) → ℝ) :
      ∑ x, (domDepViewLaw input μ_in s).real {x} * h (x i) = ∑ u, π i u * h u :=
    domDepViewLaw_marginal input μ_in s i (fun f => by
      split_ifs
      · exact h₀ s f
      · exact h₁ s f) h
  let ℓ' : Fin N → Fin 6 → (Fin 2 → F × F × F × F) → Fin d → ℝ := fun j i u =>
    if π i u ≠ 0 then ℓ j i u else fun k => ∑ u', π i u' * ℓ j i u' k
  have hmix (s : S) (j : Fin N) :
      gaussianMixture (domDepViewLaw input μ_in s) (fun x => ∑ i, ℓ j i (x i)) v =
        gaussianMixture (domDepViewLaw input μ_in s) (fun x => ∑ i, ℓ' j i (x i)) v := by
    rw [gaussianMixture_eq_sum, gaussianMixture_eq_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : domDepViewLaw input μ_in s {x} = 0
    · simp [hx]
    have hpos (i : Fin 6) : π i (x i) ≠ 0 := by
      have hm := hmarg s i (fun u => if u = x i then 1 else 0)
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at hm
      have hgt : 0 < (domDepViewLaw input μ_in s).real {x} :=
        ENNReal.toReal_pos hx (measure_ne_top _ _)
      have hle : (domDepViewLaw input μ_in s).real {x} ≤
          ∑ y, if y i = x i then (domDepViewLaw input μ_in s).real {y} else 0 := by
        simpa using single_le_sum
          (f := fun y => if y i = x i then (domDepViewLaw input μ_in s).real {y} else 0)
          (fun y _ => by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]) (mem_univ x)
      linarith
    simp only [ℓ', hpos, ne_eq, not_false_eq_true, ↓reduceIte]
  simp only [hmix]
  have : ∀ s, IsProbabilityMeasure (domDepViewLaw input μ_in s) := fun _ => inferInstance
  exact pairwiseClose_pi_gaussianMixture_components (U := fun _ => Fin 2 → F × F × F × F)
    (domDepViewLaw input μ_in) π hmarg hσ hv
    (fun j i u => by
      have hmean (k : Fin d) : ∑ u', π i u' * ℓ' j i u' k = ∑ u', π i u' * ℓ j i u' k :=
        sum_congr rfl fun u' _ => by
          dsimp only [ℓ']
          split_ifs with hu'
          · rfl
          · rw [not_ne_iff.mp hu', zero_mul, zero_mul]
      simp_rw [hmean]
      dsimp only [ℓ']
      split_ifs with hu
      · exact hA j i u hu
      · simpa using sq_nonneg (A i)) hδ

end Traces

/-! ### Witnesses: kernel checks over `GF(2)` and `ZMod 3`, and bounded-leakage instances -/

/-- Kernel check: over `GF(2) = ZMod 2` every DOM-independent view of one evaluation is a
bijection of the randomness. -/
private example :
    ∀ (s : ZMod 2 × ZMod 2) (i : Fin 4), Function.Bijective fun ω => domIndepView₁ s ω i := by
  decide +kernel

/-- Kernel check: over `GF(2)` every DOM-dependent view of one evaluation takes each value as
often as its secret-independent shape does under mutually independent input sharings. -/
private example :
    ∀ (s : ZMod 2 × ZMod 2) (i : Fin 6) (u : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2),
      (univ.filter fun ω => domDepView₁ s ω i = u).card =
        (univ.filter fun ω => domDepShape i ω = u).card := by
  decide +kernel

/-- Positive `GF(2)` witness for same-domain dependent sharing `y₀ = x₀` with `s = (x, x)`: every
component of `domDepView₁` takes each value as often as the secret-independent same-domain shape
does, independently of `x`. -/
private example :
    ∀ (x : ZMod 2) (i : Fin 6) (u : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2),
      (univ.filter fun ω : ZMod 2 × ZMod 2 × ZMod 2 =>
          domDepView₁ (x, x) (ω.1, ω.1, ω.2.1, ω.2.2) i = u).card =
        (univ.filter fun ω : ZMod 2 × ZMod 2 × ZMod 2 =>
          domDepShape i (ω.1, ω.1, ω.2.1, ω.2.2) = u).card := by
  decide +kernel

/-- Negative `GF(2)` witness for cross-domain dependent sharing `y₀ = x - x₀` with `s = (x, x)`:
calculation cone 4 exposes `(x₀, x - x₀)` jointly, so the single-component leakage `u.1 + u.2.1`
recovers `x` with probability `1` (giving disjoint distributions for `x = 0` vs `x = 1`). -/
private example :
    (∀ (x x₀ z₀ z₁ : ZMod 2),
        let v := domDepView₁ (x, x) (x₀, x - x₀, z₀, z₁) 4
        v.1 + v.2.1 = x) ∧
      (univ.filter fun ω : ZMod 2 × ZMod 2 × ZMod 2 =>
          let v := domDepView₁ (0, 0) (ω.1, 0 - ω.1, ω.2.1, ω.2.2) 4
          v.1 + v.2.1 = 1).card = 0 ∧
      (univ.filter fun ω : ZMod 2 × ZMod 2 × ZMod 2 =>
          let v := domDepView₁ (1, 1) (ω.1, 1 - ω.1, ω.2.1, ω.2.2) 4
          v.1 + v.2.1 = 1).card = 8 := by
  decide +kernel

/-- Positive `ZMod 3` witness: outside characteristic `2`, both `domIndepView₁` and `domDepView₁`
reconstruct `s.1 * s.2` for all inputs and randomness, `domIndepView₁` is bijective in every
component, and `domDepView₁` with same-domain sharing `y₀ = x₀` matches its secret-independent
shape counts in every component. -/
private example :
    (∀ (s : ZMod 3 × ZMod 3) (ω : ZMod 3 × ZMod 3 × ZMod 3),
        let (a₀, b₀, r₀) := domIndepView₁ s ω 0
        let (a₁, b₁, r₁) := domIndepView₁ s ω 1
        (a₀ * b₀ + r₀) + (a₁ * b₁ + r₁) = s.1 * s.2) ∧
      (∀ (s : ZMod 3 × ZMod 3) (ω : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3),
        let (a₀, b₀, c₀, d₀) := domDepView₁ s ω 4
        let (a₁, b₁, c₁, d₁) := domDepView₁ s ω 5
        (a₀ * (b₀ + c₀) - d₀) + (a₁ * (b₁ + c₁) - d₁) = s.1 * s.2) ∧
      (∀ (s : ZMod 3 × ZMod 3) (i : Fin 4),
        Function.Bijective fun ω => domIndepView₁ s ω i) ∧
      (∀ (x : ZMod 3) (i : Fin 6) (u : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3),
        (univ.filter fun ω : ZMod 3 × ZMod 3 × ZMod 3 =>
            domDepView₁ (x, x) (ω.1, ω.1, ω.2.1, ω.2.2) i = u).card =
          (univ.filter fun ω : ZMod 3 × ZMod 3 × ZMod 3 =>
            domDepShape i (ω.1, ω.1, ω.2.1, ω.2.2) = u).card) := by
  decide +kernel

/-- Negative `ZMod 3` witness: using `+ z` instead of `- z` in domain 1 of DOM-independent (and
`+ z₁` instead of `- z₁` in cone 5 of DOM-dependent) fails reconstruction at `s = (0, 0)`,
`x₀ = y₀ = 0`, `z = 1` (resp. `z₀ = 0, z₁ = 1`). -/
private example :
    let s : ZMod 3 × ZMod 3 := (0, 0)
    let x₀ : ZMod 3 := 0
    let y₀ : ZMod 3 := 0
    let z : ZMod 3 := 1
    let z₀ : ZMod 3 := 0
    let z₁ : ZMod 3 := 1
    (x₀ * y₀ + (x₀ * (s.2 - y₀) + z)) + ((s.1 - x₀) * (s.2 - y₀) + ((s.1 - x₀) * y₀ + z)) ≠
        s.1 * s.2 ∧
      (x₀ * (y₀ + (s.2 - y₀ + z₀)) - (x₀ * z₀ + z₁)) +
        ((s.1 - x₀) * (s.2 - y₀ + (y₀ + z₀)) - ((s.1 - x₀) * z₀ + z₁)) ≠ s.1 * s.2 := by
  decide +kernel

/-- **A DOM-independent multiplier leaking `[0, 1]`-valued functions of its views** is pairwise
close with the cost of `A = 1` for every component: the hypotheses of
`pairwiseClose_pi_gaussianMixture_domIndep` are satisfiable. -/
private example {F : Type*} [Ring F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] {N : ℕ} {ℓ : Fin N → Fin 4 → (Fin 2 → F × F × F) → ℝ}
    (hℓ : ∀ j i u, 0 ≤ ℓ j i u ∧ ℓ j i u ≤ 1) {v : ℝ≥0} (hv : (1 : ℝ) ≤ v) {δ : ℝ}
    (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s : Fin 2 → F × F => Measure.pi fun j =>
        gaussianMixture (viewLaw domIndepView s) (fun x => ∑ i, (fun _ : Fin 1 => ℓ j i (x i))) v)
      (N * componentCost 3 (fun _ => 1) 1 + Real.log (1 / δ)) (ENNReal.ofReal δ) :=
  pairwiseClose_pi_gaussianMixture_domIndep (ℓ := fun j i u _ => ℓ j i u) one_pos hv
    (fun j i u => by
      have h0 : 0 ≤ (Fintype.card (Fin 2 → F × F × F) : ℝ)⁻¹ * ∑ ω, ℓ j i ω :=
        mul_nonneg (by positivity) (sum_nonneg fun ω _ => (hℓ j i ω).1)
      have h1 : (Fintype.card (Fin 2 → F × F × F) : ℝ)⁻¹ * ∑ ω, ℓ j i ω ≤ 1 :=
        (inv_mul_le_iff₀ (by positivity)).2 <|
          (sum_le_sum fun ω _ => (hℓ j i ω).2).trans_eq (by simp)
      simp only [Fin.sum_univ_one]
      nlinarith [hℓ j i u]) hδ

/-- **A DOM-dependent multiplier with same-domain additive input sharing `yᵢ = L xᵢ`** (covering
squaring `y₀ = x₀` when `L = AddMonoidHom.id F`) leaking `[0, 1]`-valued functions of its views is
pairwise close with `A = 1`: the aligned-input hypotheses of
`pairwiseClose_pi_gaussianMixture_domDep` are satisfiable for genuinely dependent sharings. -/
private example {F : Type*} [Ring F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (L : F →+ F) {N : ℕ}
    {ℓ : Fin N → Fin 6 → (Fin 2 → F × F × F × F) → ℝ}
    (hℓ : ∀ j i u, 0 ≤ ℓ j i u ∧ ℓ j i u ≤ 1) {v : ℝ≥0} (hv : (1 : ℝ) ≤ v) {δ : ℝ}
    (hδ : 0 < δ) :
    let μ_in : (Fin 2 → F) → Measure (Fin 2 → F × F) := fun _ =>
      ∑ r : Fin 2 → F, (Fintype.card (Fin 2 → F) : ℝ≥0∞)⁻¹ •
        Measure.dirac (fun e => (r e, L (r e)))
    Cslib.Privacy.PairwiseClose (fun x : Fin 2 → F => Measure.pi fun j =>
        gaussianMixture (domDepViewLaw (fun x e => (x e, L (x e))) μ_in x)
          (fun w => ∑ i, (fun _ : Fin 1 => ℓ j i (w i))) v)
      (N * componentCost 5 (fun _ => 1) 1 + Real.log (1 / δ)) (ENNReal.ofReal δ) := by
  intro μ_in
  classical
  let π_in : (Fin 2 → F × F) → ℝ := fun xy =>
    (Fintype.card (Fin 2 → F) : ℝ)⁻¹ *
      ∑ r : Fin 2 → F, if (fun e => (r e, L (r e))) = xy then 1 else 0
  have : IsProbabilityMeasure (μ_in 0) := by
    constructor
    simp only [μ_in, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  have hreal (x : Fin 2 → F) (xy : Fin 2 → F × F) : (μ_in x).real {xy} = π_in xy := by
    simp only [measureReal_def, μ_in, π_in, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, mul_sum]
    rw [ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : (fun e => (r e, L (r e))) = xy <;>
      simp [Measure.dirac_apply' _ (measurableSet_singleton xy), hr]
  have h₀ (x : Fin 2 → F) (h : (Fin 2 → F × F) → ℝ) :
      ∑ xy, (μ_in x).real {xy} * h xy = ∑ xy, π_in xy * h xy :=
    sum_congr rfl fun xy _ => by rw [hreal x]
  have h₁ (x : Fin 2 → F) (h : (Fin 2 → F × F) → ℝ) :
      ∑ xy, (μ_in x).real {xy} * h (fun e => (x e - (xy e).1, L (x e) - (xy e).2)) =
        ∑ xy, π_in xy * h xy := by
    simp_rw [hreal x, π_in]
    rw [sum_marginal_mul (fun (r : Fin 2 → F) e => (r e, L (r e)))
          (fun xy => h fun e => (x e - (xy e).1, L (x e) - (xy e).2)),
      sum_marginal_mul (fun (r : Fin 2 → F) e => (r e, L (r e))) h]
    let eSub : (Fin 2 → F) ≃ (Fin 2 → F) := Equiv.piCongrRight fun k => Equiv.subLeft (x k)
    rw [← eSub.sum_comp]
    refine congrArg _ (sum_congr rfl fun r _ => congrArg h <| funext fun k => ?_)
    simp [eSub, map_sub]
  refine pairwiseClose_pi_gaussianMixture_domDep (fun (x : Fin 2 → F) e => (x e, L (x e)))
    μ_in h₀ h₁ (ℓ := fun j i u _ => ℓ j i u) (A := fun _ => 1) one_pos hv
    (fun j i u _ => ?_) hδ
  simp only [ite_self]
  have hπ0 (u' : Fin 2 → F × F × F × F) : 0 ≤ domDepMarginal π_in i u' := by
    unfold domDepMarginal
    refine sum_nonneg fun xy _ => mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (sum_nonneg fun z _ => by split_ifs <;> norm_num))
  have hπ1 : ∑ u', domDepMarginal π_in i u' = 1 := by
    have hm := domDepViewLaw_marginal (fun x e => (x e, L (x e))) μ_in 0 i
      (fun f => by
        split_ifs
        · exact h₀ 0 f
        · exact h₁ 0 f) fun _ => 1
    simp only [mul_one] at hm
    rw [← hm, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have h0 : 0 ≤ ∑ u', domDepMarginal π_in i u' * ℓ j i u' :=
    sum_nonneg fun u' _ => mul_nonneg (hπ0 u') (hℓ j i u').1
  have h1 : ∑ u', domDepMarginal π_in i u' * ℓ j i u' ≤ 1 :=
    (sum_le_sum fun u' _ => mul_le_of_le_one_right (hπ0 u') (hℓ j i u').2).trans_eq hπ1
  simp only [Fin.sum_univ_one]
  nlinarith [hℓ j i u]

end Cslib.Probability
