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
S-boxes over `GF(2⁴)` and `GF(2²)`, here over any finite ring (the equidistribution holds over any
ring):
* **DOM-independent** (`domIndepView`): shares `(x₀, x - x₀)`, `(y₀, y - y₀)`, cross products
  reshared by `z`; four components (the two domains with their inner products and stored reshared
  cross terms, and the two cross-domain cones). Each view is a permutation of `(x₀, y₀, z)`
  (`Cslib.Probability.domIndepView_equidistributed`).
* **DOM-dependent**, the optimized version with blinding (`domDepView`): `y` blinded by `z₀`, the
  correction terms `xᵢ z₀` reshared by `z₁`; six components (two blinding cones, two correction
  cones, two calculation cones). Each view is a fixed shape of a permutation of `(x₀, y₀, z₀, z₁)`
  (`Cslib.Probability.domDepView_equidistributed`).
The headlines are `Cslib.Probability.pairwiseClose_pi_gaussianMixture_domIndep` and
`Cslib.Probability.pairwiseClose_pi_gaussianMixture_domDep`; with the previous input fixed and its
masks fresh, the current inputs are pairwise close with the same cost
(`Cslib.Probability.pairwiseClose_pi_gaussianMixture_domIndep_prev`).

**Scope.** The input sharings are fresh and uniform (the multiplier stand-alone). In the S-box the
inputs come from earlier stages and the randomness is partly reused across S-box instances; that
composition is a separate step. The functional correctness of the gadgets (the output shares sum to
`x y` in characteristic `2`) is not restated here. The statements and proofs are ours. Inline
`private example`s at the end check the views over `GF(2)` in the kernel and instantiate the
DOM-independent bound for leakage with values in `[0, 1]`.

## Main definitions

* `Cslib.Probability.viewLaw`: the law of a gadget's component views.
* `Cslib.Probability.domIndepView`, `Cslib.Probability.domDepView`: the multipliers' views.

## Main results

* `Cslib.Probability.viewLaw_marginal`: equidistributed views have secret-independent marginals.
* `Cslib.Probability.pairwiseClose_pi_gaussianMixture_gadget`: the gadget bound.
* `Cslib.Probability.domIndepView_equidistributed`, `Cslib.Probability.domDepView_equidistributed`.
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

/-- Averages over the view law are averages over the randomness. -/
theorem sum_measureReal_viewLaw_mul [Fintype U] (V : S → Ω → Fin m → U)
    (s : S) (h : (Fin m → U) → ℝ) :
    ∑ x, (viewLaw V s).real {x} * h x = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, h (V s ω) := by
  classical
  have hreal (x : Fin m → U) : (viewLaw V s).real {x} =
      ∑ ω, (Fintype.card Ω : ℝ)⁻¹ * if V s ω = x then 1 else 0 := by
    rw [measureReal_def, viewLaw, FunLike.coe_sum, Finset.sum_apply,
      ENNReal.toReal_sum fun ω _ => by
        rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)]
    refine sum_congr rfl fun ω _ => ?_
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, Measure.dirac_apply' _
      (measurableSet_singleton x)]
    by_cases hx : V s ω = x <;> simp [hx, Set.indicator]
  simp only [hreal, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun ω _ => by simp

omit [Nonempty Ω] [MeasurableSpace U] [MeasurableSingletonClass U] in
/-- The `π`-average of a function is its average over the randomness through `g`. -/
private theorem sum_marginal_mul [Fintype U] [DecidableEq U] (g : Ω → U) (f : U → ℝ) :
    ∑ u, ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, if g ω = u then 1 else 0) * f u =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f (g ω) := by
  simp only [sum_mul, mul_assoc, ite_mul, one_mul, zero_mul, ← mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun ω _ => by simp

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

omit [Nonempty Ω] in
/-- A point of positive mass under the view law is a view. -/
private theorem exists_eq_of_viewLaw_ne_zero {V : S → Ω → Fin m → U} {s : S} {x : Fin m → U}
    (hx : viewLaw V s {x} ≠ 0) : ∃ ω, V s ω = x := by
  by_contra! h
  refine hx ?_
  simp only [viewLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine sum_eq_zero fun ω _ => ?_
  rw [Measure.dirac_apply' _ (measurableSet_singleton x),
    Set.indicator_of_notMem (fun hω => h ω (Set.mem_singleton_iff.mp hω)), mul_zero]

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
  -- the leakage with unreachable views sent to the average
  set ℓ' : Fin N → Fin (n + 1) → U → Fin d → ℝ := fun j i u =>
    if u ∈ Set.range (g i) then ℓ j i u
    else fun k => (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, ℓ j i (g i ω) k
  have hmix (s : S) (j : Fin N) :
      gaussianMixture (viewLaw V s) (fun x => ∑ i, ℓ j i (x i)) v =
        gaussianMixture (viewLaw V s) (fun x => ∑ i, ℓ' j i (x i)) v := by
    rw [gaussianMixture_eq_sum, gaussianMixture_eq_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : viewLaw V s {x} = 0
    · rw [hx, zero_smul, zero_smul]
    obtain ⟨ω, rfl⟩ := exists_eq_of_viewLaw_ne_zero hx
    have hr (i : Fin (n + 1)) : V s ω i ∈ Set.range (g i) := by
      obtain ⟨e, he⟩ := hV s i
      exact ⟨e ω, (he ω).symm⟩
    simp only [ℓ', hr, ite_true]
  have hA' (j : Fin N) (i : Fin (n + 1)) (u : U) :
      ∑ k, (ℓ' j i u k - (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, ℓ' j i (g i ω) k) ^ 2 ≤ A i ^ 2 := by
    have hg (ω : Ω) : ℓ' j i (g i ω) = ℓ j i (g i ω) := by
      simp only [ℓ', Set.mem_range_self, ite_true]
    simp only [hg]
    by_cases hu : u ∈ Set.range (g i)
    · obtain ⟨ω₀, rfl⟩ := hu
      rw [hg]
      exact hA j i ω₀
    · simp only [ℓ', hu, ite_false, sub_self]
      simpa using sq_nonneg (A i)
  simp only [hmix]
  exact pairwiseClose_pi_gaussianMixture_components (U := fun _ => U) (viewLaw V)
      (fun i u => (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, if g i ω = u then 1 else 0)
      (fun s i h => viewLaw_marginal (hV s i) h) hσ hv
      (fun j i u => by
        simpa only [sum_marginal_mul (g i) fun u' => ℓ' j i u' _] using hA' j i u) hδ

end Views

/-! ### The DOM-independent multiplier -/

section DomIndep

variable {F : Type*} [Ring F]

/-- **The views of a DOM-independent multiplier in one evaluation.** The secret is `(x, y)`, the
randomness `(x₀, y₀, z)`: the shares are `(x₀, x - x₀)` and `(y₀, y - y₀)`, and `z` reshares the
cross-domain products. The four leakage components (glitch-extended cones and the registers they
feed, with their transitions) see:
* domain 0: `(x₀, y₀, x₀ (y - y₀) + z)` — the inner product `x₀ y₀` is a function of the first two,
  and the stored cross term `x₀ y₁ + z` is the domain-0 output register;
* domain 1: `(x₁, y₁, x₁ y₀ + z)`;
* the cross-domain cone of `x₀ y₁ + z`: `(x₀, y₁, z)`; that of `x₁ y₀ + z`: `(x₁, y₀, z)`. -/
@[expose] def domIndepView₁ (s : F × F) : F × F × F → Fin 4 → F × F × F
  | (x₀, y₀, z) =>
    ![(x₀, y₀, x₀ * (s.2 - y₀) + z), (s.1 - x₀, s.2 - y₀, (s.1 - x₀) * y₀ + z),
      (x₀, s.2 - y₀, z), (s.1 - x₀, y₀, z)]

/-- **Two consecutive evaluations.** The secret is the pair of consecutive inputs and every
component sees its views in both evaluations, which covers the transition `h (old, new)` of every
register and every glitch of a cone between the two evaluations' inputs. -/
@[expose] def domIndepView (s : Fin 2 → F × F) (ω : Fin 2 → F × F × F) :
    Fin 4 → Fin 2 → F × F × F :=
  fun i e => domIndepView₁ (s e) (ω e) i

/-- The inverses of the views of one evaluation. -/
private def domIndepInv₁ (s : F × F) : Fin 4 → F × F × F → F × F × F :=
  ![fun p => (p.1, p.2.1, p.2.2 - p.1 * (s.2 - p.2.1)),
    fun p => (s.1 - p.1, s.2 - p.2.1, p.2.2 - p.1 * (s.2 - p.2.1)),
    fun p => (p.1, s.2 - p.2.1, p.2.2),
    fun p => (s.1 - p.1, p.2.1, p.2.2)]

private theorem domIndepInv₁_view (s : F × F) (i : Fin 4) (ω : F × F × F) :
    domIndepInv₁ s i (domIndepView₁ s ω i) = ω := by
  obtain ⟨a, b, z⟩ := ω
  fin_cases i <;> simp [domIndepView₁, domIndepInv₁]

private theorem domIndepView_inv₁ (s : F × F) (i : Fin 4) (p : F × F × F) :
    domIndepView₁ s (domIndepInv₁ s i p) i = p := by
  obtain ⟨a, b, z⟩ := p
  fin_cases i <;> simp [domIndepView₁, domIndepInv₁]

/-- **Component-level first-order security of the DOM-independent multiplier.** Over any ring,
under glitches and register transitions across two evaluations, every component's view is a
permutation of the randomness, whatever the pair of secrets. -/
theorem domIndepView_equidistributed (s : Fin 2 → F × F) (i : Fin 4) :
    ∃ e : (Fin 2 → F × F × F) ≃ (Fin 2 → F × F × F), ∀ ω, domIndepView s ω i = e ω :=
  ⟨Equiv.piCongrRight fun e => ⟨fun ω => domIndepView₁ (s e) ω i, domIndepInv₁ (s e) i,
    domIndepInv₁_view (s e) i, domIndepView_inv₁ (s e) i⟩, fun _ => rfl⟩

end DomIndep

/-! ### The DOM-dependent multiplier -/

section DomDep

variable {F : Type*} [Ring F]

/-- **The views of a DOM-dependent multiplier in one evaluation** (the optimized version with
blinding). The secret is `(x, y)`, the randomness `(x₀, y₀, z₀, z₁)`: the shares are `(x₀, x₁)`,
`(y₀, y₁)`, `y` is blinded by `z₀` and the correction terms `xᵢ z₀` are reshared by `z₁`. The six
leakage components (cones with the registers they feed, unused coordinates `0`) see:
* the blinding cones `(y₀, z₀)` and `(y₁, z₀)`;
* the correction cones `(x₀, z₀, z₁)` and `(x₁, z₀, z₁)`;
* the two calculation cones, each combining its domain's shares with the other domain's blinded
  register and its own reshared correction: `(x₀, y₀, y₁ + z₀, x₀ z₀ + z₁)` and
  `(x₁, y₁, y₀ + z₀, x₁ z₀ + z₁)`. -/
@[expose] def domDepView₁ (s : F × F) : F × F × F × F → Fin 6 → F × F × F × F
  | (x₀, y₀, z₀, z₁) =>
    ![(y₀, z₀, 0, 0), (s.2 - y₀, z₀, 0, 0), (x₀, z₀, z₁, 0), (s.1 - x₀, z₀, z₁, 0),
      (x₀, y₀, s.2 - y₀ + z₀, x₀ * z₀ + z₁),
      (s.1 - x₀, s.2 - y₀, y₀ + z₀, (s.1 - x₀) * z₀ + z₁)]

/-- Two consecutive evaluations, as for `domIndepView`. -/
@[expose] def domDepView (s : Fin 2 → F × F) (ω : Fin 2 → F × F × F × F) :
    Fin 6 → Fin 2 → F × F × F × F :=
  fun i e => domDepView₁ (s e) (ω e) i

/-- The secret-independent shape of each view. -/
@[expose] def domDepShape : Fin 6 → F × F × F × F → F × F × F × F :=
  ![fun | (_, y₀, z₀, _) => (y₀, z₀, 0, 0), fun | (_, y₀, z₀, _) => (y₀, z₀, 0, 0),
    fun | (x₀, _, z₀, z₁) => (x₀, z₀, z₁, 0), fun | (x₀, _, z₀, z₁) => (x₀, z₀, z₁, 0), id, id]

/-- The secret-dependent re-parametrization of the randomness behind each view. -/
private def domDepRe (s : F × F) : Fin 6 → F × F × F × F → F × F × F × F :=
  ![id, fun p => (p.1, s.2 - p.2.1, p.2.2), id, fun p => (s.1 - p.1, p.2),
    fun p => (p.1, p.2.1, s.2 - p.2.1 + p.2.2.1, p.1 * p.2.2.1 + p.2.2.2),
    fun p => (s.1 - p.1, s.2 - p.2.1, p.2.1 + p.2.2.1, (s.1 - p.1) * p.2.2.1 + p.2.2.2)]

/-- Inverses of the re-parametrizations. -/
private def domDepReInv (s : F × F) : Fin 6 → F × F × F × F → F × F × F × F :=
  ![id, fun p => (p.1, s.2 - p.2.1, p.2.2), id, fun p => (s.1 - p.1, p.2),
    fun p => (p.1, p.2.1, p.2.2.1 - (s.2 - p.2.1), p.2.2.2 - p.1 * (p.2.2.1 - (s.2 - p.2.1))),
    fun p => (s.1 - p.1, s.2 - p.2.1, p.2.2.1 - (s.2 - p.2.1),
      p.2.2.2 - p.1 * (p.2.2.1 - (s.2 - p.2.1)))]

private theorem domDepView₁_eq (s : F × F) (ω : F × F × F × F) (i : Fin 6) :
    domDepView₁ s ω i = domDepShape i (domDepRe s i ω) := by
  obtain ⟨a, b, c, d⟩ := ω
  fin_cases i <;> rfl

private theorem domDepReInv_re (s : F × F) (i : Fin 6) (ω : F × F × F × F) :
    domDepReInv s i (domDepRe s i ω) = ω := by
  obtain ⟨a, b, c, d⟩ := ω
  fin_cases i <;> simp [domDepRe, domDepReInv]

private theorem domDepRe_reInv (s : F × F) (i : Fin 6) (p : F × F × F × F) :
    domDepRe s i (domDepReInv s i p) = p := by
  obtain ⟨a, b, c, d⟩ := p
  fin_cases i <;> simp [domDepRe, domDepReInv]

/-- **Component-level first-order security of the DOM-dependent multiplier.** Over any ring, under
glitches and register transitions across two evaluations, every component's view is a fixed shape
of a permutation of the randomness, whatever the pair of secrets. -/
theorem domDepView_equidistributed (s : Fin 2 → F × F) (i : Fin 6) :
    ∃ e : (Fin 2 → F × F × F × F) ≃ (Fin 2 → F × F × F × F), ∀ ω,
      domDepView s ω i = (fun ω e => domDepShape i (ω e)) (e ω) :=
  ⟨Equiv.piCongrRight fun e => ⟨domDepRe (s e) i, domDepReInv (s e) i,
    domDepReInv_re (s e) i, domDepRe_reInv (s e) i⟩,
    fun ω => funext fun e => domDepView₁_eq (s e) (ω e) i⟩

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

/-- **DOM-dependent multiplier traces are pairwise close**, as
`pairwiseClose_pi_gaussianMixture_domIndep` for the six components of the optimized
DOM-dependent multiplier; the averages are over the randomness through the views' shapes, and
only views of those shapes (the ones that occur) are constrained. -/
theorem pairwiseClose_pi_gaussianMixture_domDep
    {ℓ : Fin N → Fin 6 → (Fin 2 → F × F × F × F) → Fin d → ℝ} {A : Fin 6 → ℝ} (hσ : 0 < σsq)
    (hv : σsq ≤ v)
    (hA : ∀ j i (ω₀ : Fin 2 → F × F × F × F),
      ∑ k, (ℓ j i (fun e => domDepShape i (ω₀ e)) k - (Fintype.card (Fin 2 → F × F × F × F) : ℝ)⁻¹ *
        ∑ ω : Fin 2 → F × F × F × F, ℓ j i (fun e => domDepShape i (ω e)) k) ^ 2 ≤ A i ^ 2)
    (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s : Fin 2 → F × F => Measure.pi fun j =>
        gaussianMixture (viewLaw domDepView s) (fun x => ∑ i, ℓ j i (x i)) v)
      (N * componentCost 5 A σsq + Real.log (1 / δ)) (ENNReal.ofReal δ) :=
  pairwiseClose_pi_gaussianMixture_gadget (n := 5) (V := domDepView)
    (g := fun i ω e => domDepShape i (ω e)) (fun s i => domDepView_equidistributed s i) hσ hv hA hδ

end Traces

/-! ### Witnesses: kernel checks over `GF(2)` and a bounded-leakage instance -/

/-- Kernel check: over `GF(2) = ZMod 2` every DOM-independent view of one evaluation is a
bijection of the randomness. -/
private example :
    ∀ (s : ZMod 2 × ZMod 2) (i : Fin 4), Function.Bijective fun ω => domIndepView₁ s ω i := by
  decide +kernel

/-- Kernel check: over `GF(2)` every DOM-dependent view of one evaluation takes each value as
often as its secret-independent shape does. -/
private example :
    ∀ (s : ZMod 2 × ZMod 2) (i : Fin 6) (u : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2),
      (univ.filter fun ω => domDepView₁ s ω i = u).card =
        (univ.filter fun ω => domDepShape i ω = u).card := by
  decide +kernel

/-- A leakage function with values in `[0, 1]` stays within `1` of its average. -/
private theorem sq_sub_avg_le_one {Ω V : Type*} [Fintype Ω] [Nonempty Ω] (f : V → ℝ)
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (g : Ω → V) (u : V) :
    (f u - (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f (g ω)) ^ 2 ≤ 1 ^ 2 := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f (g ω) :=
    mul_nonneg (by positivity) (sum_nonneg fun ω _ => (hf _).1)
  have h1 : (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f (g ω) ≤ 1 := by
    rw [inv_mul_le_iff₀ hc, mul_one]
    exact (sum_le_sum fun ω _ => (hf _).2).trans_eq (by simp)
  obtain ⟨a, b⟩ := hf u
  nlinarith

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
      simpa using sq_sub_avg_le_one (ℓ j i) (hℓ j i) (id : (Fin 2 → F × F × F) → _) u) hδ

end Cslib.Probability
