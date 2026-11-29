/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.OptimalStopping.Prophet
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Minor.Contract
import CslibFrontier.Probability.OptimalStopping.ProphetSample
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# The matroid prophet inequality

Let `M : Matroid E` be a matroid on a finite ground set `E`, and let elements `e : E` have
independent nonnegative random weights drawn from `μ : E → PMF ℝ≥0` (`piFintype μ`). Elements
arrive one by one in an arbitrary fixed (adversarial) order `σ : Fin (Fintype.card E) ≃ E`. Upon
each arrival, an online algorithm observes the element's weight and irrevocably decides whether to
accept it, maintaining independence in `M`.

An offline prophet seeing all weights `w : E → ℝ≥0` collects `optWeight M w`, the maximum weight
of an independent subset of `M`. The **matroid prophet inequality** of Kleinberg and Weinberg
([KleinbergWeinberg2012]) guarantees that an online threshold algorithm achieves at least half of
the prophet's expected weight for every arrival order `σ`.

For any independent set `A`, let `residualOpt M A w := optWeight (M.contract (A : Set E)) w` be
the maximum weight of an independent subset of the contracted matroid `M.contract A`. When the
expected offline optimum `expectedOpt M μ` is finite, define the balanced threshold for accepting
`e` given currently accepted set `A` by
`balancedThreshold M μ A e = (E[residualOpt M A] - E[residualOpt M (insert e A)]) / 2`.
The online algorithm `onlineThresholdRun` accepts each arriving element `e` whenever `insert e A`
is independent in `M` and `balancedThreshold M μ A e ≤ w e`.

The proof decomposes each accepted weight into its threshold `τ(A_{<e}, e)` and excess
`(w e - τ(A_{<e}, e))⁺`:
1. The sum of thresholds telescopes deterministically to
   `(expectedOpt M μ - E_{w'}[residualOpt M (A w) w']) / 2`.
2. Symmetric basis exchange in `M` implies submodularity of `A ↦ residualOpt M A w` on independent
   sets (`marginalLoss_mono`), so marginal losses increase as `A` grows and sum over any
   independent `I` of `M.contract A` to at most `residualOpt M A w`
   (`sum_marginalLoss_le_residualOpt`).
3. Decoupling each arriving weight `w e` from `A_{<e}` via an independent copy `w'` shows the
   expected excess is at least `E_{w, w'}[residualOpt M (A w) w'] / 2`.
Adding the two parts gives `expectedOpt M μ ≤ 2 * expectedOnlineWeight ...`
(`expectedOpt_le_two_mul_expectedOnlineWeight`).

Specializing to the `k`-uniform matroid `uniformMatroid E k` yields the multiple-choice prophet
inequality (`expectedOpt_uniformMatroid_le_two_mul`), and specializing further to `k = 1` identifies
`expectedOpt` and `expectedOnlineWeight` with `Prophet.expectedMax` and the single-item
half-expectation threshold rule (`expectedOpt_uniformMatroid_one`,
`expectedOnlineWeight_uniformMatroid_one`).

## Main definitions

* `Cslib.Probability.OptimalStopping.MatroidProphet.piFintype`: product distribution of
  independent draws indexed by a `Fintype`.
* `Cslib.Probability.OptimalStopping.MatroidProphet.optWeight`,
  `Cslib.Probability.OptimalStopping.MatroidProphet.residualOpt`: offline maximum-weight
  independent set value in `M` and in the contracted matroid `M.contract A`.
* `Cslib.Probability.OptimalStopping.MatroidProphet.expectedOpt`,
  `Cslib.Probability.OptimalStopping.MatroidProphet.expectedResidualOpt`: expected offline
  optimal weight and expected residual optimal weight.
* `Cslib.Probability.OptimalStopping.MatroidProphet.balancedThreshold`: the Kleinberg–Weinberg
  balanced threshold `E[residualOpt M A - residualOpt M (insert e A)] / 2`.
* `Cslib.Probability.OptimalStopping.MatroidProphet.onlineThresholdRun`,
  `Cslib.Probability.OptimalStopping.MatroidProphet.expectedOnlineWeight`: the online greedy
  threshold algorithm and its expected weight under arrival order `σ`.
* `Cslib.Probability.OptimalStopping.MatroidProphet.uniformMatroid`: the `k`-uniform matroid on
  `E`.

## Main results

* `Cslib.Probability.OptimalStopping.MatroidProphet.onlineThresholdRun_indep`: the online
  threshold algorithm always outputs an independent set of `M`.
* `Cslib.Probability.OptimalStopping.MatroidProphet.expectedOpt_le_two_mul_expectedOnlineWeight`:
  the Kleinberg–Weinberg `1/2`-approximation matroid prophet inequality for every finite matroid
  `M` and every arrival order `σ`.
* `Cslib.Probability.OptimalStopping.MatroidProphet.expectedOpt_uniformMatroid_le_two_mul`:
  the `k`-uniform (multiple-choice) prophet inequality.
* `Cslib.Probability.OptimalStopping.MatroidProphet.expectedOpt_uniformMatroid_one`,
  `Cslib.Probability.OptimalStopping.MatroidProphet.expectedOnlineWeight_uniformMatroid_one`:
  the rank-1 uniform specialization identifying the matroid optimum and balanced-threshold
  algorithm with `Prophet.expectedMax` and `Prophet.thresholdRule (E[max] / 2)`.

## References

* [R. Kleinberg and S. M. Weinberg, *Matroid Prophet Inequalities*][KleinbergWeinberg2012]
-/

public section

namespace Cslib.Probability.OptimalStopping.MatroidProphet

open Cslib.Probability.PMF
open Cslib.Probability.OptimalStopping
open scoped ENNReal NNReal

private theorem tsum_finset_sum_ennreal {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑' a, ∑ i ∈ s, f i a = ∑ i ∈ s, ∑' a, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, tsum_add, ih]

/-! ### Independent product distribution over a `Fintype` -/

section ProductDistribution

variable {E α : Type*} [Fintype E]

/-- Independent draws from a `Fintype`-indexed family of distributions `μ : E → PMF α`, without
requiring `α` to be finite. -/
noncomputable def piFintype (μ : E → PMF α) : PMF (E → α) :=
  let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  (piFin (fun i => μ (e i))).map fun v x => v (e.symm x)

/-- Pushing `piFin (μ ∘ σ)` along `σ.symm` has product masses `∏ x, μ x (w x)`. -/
private theorem map_piFin_apply (μ : E → PMF α) {n : ℕ} (σ : Fin n ≃ E) (w : E → α) :
    ((piFin (fun i => μ (σ i))).map fun v x => v (σ.symm x)) w = ∏ x, μ x (w x) := by
  rw [PMF.map_apply, tsum_eq_single (fun i => w (σ i))]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, piFin_apply]
    exact Fintype.prod_equiv σ (fun i => μ (σ i) (w (σ i))) (fun x => μ x (w x)) fun _ => rfl
  · intro v hv
    refine ite_eq_right fun h => absurd ?_ hv
    funext i
    have hi := congrFun h (σ i)
    simpa using hi.symm

/-- Each weight vector has mass equal to the product of its coordinate masses. -/
@[simp] theorem piFintype_apply (μ : E → PMF α) (w : E → α) :
    piFintype μ w = ∏ x, μ x (w x) :=
  map_piFin_apply μ (Fintype.equivFin E).symm w

/-- `piFintype μ` agrees with pushing `piFin (μ ∘ σ)` along any arrival bijection `σ`. -/
theorem piFintype_eq_map_piFin (μ : E → PMF α) {n : ℕ} (σ : Fin n ≃ E) :
    piFintype μ = (piFin (fun i => μ (σ i))).map fun v x => v (σ.symm x) := by
  ext w
  rw [piFintype_apply, map_piFin_apply]

/-- Swapping coordinate `e` between two independent draws from `piFintype μ` preserves the product
weight, decoupling any functional of `w` that ignores `w e` from `w e`. -/
private theorem tsum_piFintype_decouple [DecidableEq E] (μ : E → PMF α) (e : E)
    (g : (E → α) → α → ℝ≥0∞) (hinv : ∀ w y z, g (Function.update w e z) y = g w y) :
    ∑' w, piFintype μ w * g w (w e) =
      ∑' w, piFintype μ w * ∑' w', piFintype μ w' * g w (w' e) := by
  let sw : (E → α) × (E → α) ≃ (E → α) × (E → α) :=
    { toFun := fun p => (Function.update p.1 e (p.2 e), Function.update p.2 e (p.1 e))
      invFun := fun p => (Function.update p.1 e (p.2 e), Function.update p.2 e (p.1 e))
      left_inv := fun ⟨w, w'⟩ => by
        ext x <;> by_cases hx : x = e <;> simp [hx]
      right_inv := fun ⟨w, w'⟩ => by
        ext x <;> by_cases hx : x = e <;> simp [hx] }
  have hprod (w w' : E → α) :
      piFintype μ (Function.update w e (w' e)) * piFintype μ (Function.update w' e (w e)) =
        piFintype μ w * piFintype μ w' := by
    simp only [piFintype_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
      ← Finset.mul_prod_erase _ (fun x => μ x (w x)) (Finset.mem_univ e),
      ← Finset.mul_prod_erase _ (fun x => μ x (w' x)) (Finset.mem_univ e)]
    have h1 : ∏ x ∈ Finset.univ.erase e, μ x (Function.update w e (w' e) x) =
        ∏ x ∈ Finset.univ.erase e, μ x (w x) :=
      Finset.prod_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
    have h2 : ∏ x ∈ Finset.univ.erase e, μ x (Function.update w' e (w e) x) =
        ∏ x ∈ Finset.univ.erase e, μ x (w' x) :=
      Finset.prod_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
    simp only [Function.update_self, h1, h2]
    ring
  calc ∑' w, piFintype μ w * g w (w e)
      = ∑' w, ∑' w', (piFintype μ w * piFintype μ w') * g w (w e) := by
          refine tsum_congr fun w => ?_
          have : ∑' w', (piFintype μ w * piFintype μ w') * g w (w e) =
              (piFintype μ w * g w (w e)) * ∑' w', piFintype μ w' := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun w' => by ring
          rw [this, PMF.tsum_coe, mul_one]
    _ = ∑' p : (E → α) × (E → α), (piFintype μ p.1 * piFintype μ p.2) * g p.1 (p.1 e) := by
          rw [tsum_prod']
    _ = ∑' p : (E → α) × (E → α),
          (piFintype μ (sw p).1 * piFintype μ (sw p).2) * g (sw p).1 ((sw p).1 e) :=
          (sw.tsum_eq _).symm
    _ = ∑' p : (E → α) × (E → α), (piFintype μ p.1 * piFintype μ p.2) * g p.1 (p.2 e) := by
          refine tsum_congr fun ⟨w, w'⟩ => ?_
          change (piFintype μ (Function.update w e (w' e)) *
            piFintype μ (Function.update w' e (w e))) *
              g (Function.update w e (w' e)) (Function.update w e (w' e) e) = _
          rw [hprod w w', Function.update_self, hinv w (w' e) (w' e)]
    _ = ∑' w, ∑' w', (piFintype μ w * piFintype μ w') * g w (w' e) := by rw [tsum_prod']
    _ = ∑' w, piFintype μ w * ∑' w', piFintype μ w' * g w (w' e) := by
          refine tsum_congr fun w => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun w' => by ring

end ProductDistribution

/-! ### Matroid contraction optimum and submodularity -/

section MatroidSubmodularity

/-- **Symmetric basis exchange**: for any two bases `B₁, B₂` of `M` and `e ∈ B₂ \ B₁`, there exists
`x ∈ B₁ \ B₂` such that both `insert e (B₁ \ {x})` and `insert x (B₂ \ {e})` are bases of `M`. -/
private theorem exists_symm_exchange {E : Type*} {M : Matroid E} {B₁ B₂ : Set E}
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) {e : E} (heB₂ : e ∈ B₂) (heB₁ : e ∉ B₁) :
    ∃ x ∈ B₁, x ∉ B₂ ∧ M.IsBase (insert e (B₁ \ {x})) ∧ M.IsBase (insert x (B₂ \ {e})) := by
  have heE : e ∈ M.E := hB₂.subset_ground heB₂
  have hC : M.IsCircuit (M.fundCircuit e B₁) := hB₁.fundCircuit_isCircuit heE heB₁
  have hK : M.IsCocircuit (M.fundCocircuit e B₂) := Matroid.fundCocircuit_isCocircuit heB₂ hB₂
  have heCK : e ∈ M.fundCircuit e B₁ ∩ M.fundCocircuit e B₂ :=
    ⟨M.mem_fundCircuit e B₁, M.mem_fundCocircuit e B₂⟩
  obtain ⟨x, ⟨hxC, hxK⟩, hxe⟩ := (hC.isCocircuit_inter_nontrivial hK ⟨e, heCK⟩).exists_ne e
  have hxB₁ : x ∈ B₁ := by
    have := M.fundCircuit_subset_insert e B₁ hxC
    exact (Set.mem_insert_iff.mp this).resolve_left hxe
  have hxB₂ : x ∉ B₂ := by
    have := M.fundCocircuit_subset_insert_compl e B₂ hxK
    exact ((Set.mem_insert_iff.mp this).resolve_left hxe).2
  have hind₁ : M.Indep (insert e B₁ \ {x}) :=
    (hB₁.indep.mem_fundCircuit_iff (by rwa [hB₁.closure_eq]) heB₁).mp hxC
  have hxC₂ : e ∈ M.fundCircuit x B₂ := (hB₂.mem_fundCocircuit_iff_mem_fundCircuit).mp hxK
  have hind₂ : M.Indep (insert x B₂ \ {e}) :=
    (hB₂.indep.mem_fundCircuit_iff
      (by rw [hB₂.closure_eq]; exact hB₁.subset_ground hxB₁) hxB₂).mp hxC₂
  have hb₁ : M.IsBase (insert e (B₁ \ {x})) := by
    rw [Set.insert_sdiff_singleton_comm hxe.symm]
    exact hB₁.exchange_isBase_of_indep' hxB₁ heB₁ hind₁
  have hb₂ : M.IsBase (insert x (B₂ \ {e})) := by
    rw [Set.insert_sdiff_singleton_comm hxe]
    exact hB₂.exchange_isBase_of_indep' heB₂ hxB₂ hind₂
  exact ⟨x, hxB₁, hxB₂, hb₁, hb₂⟩

variable {E : Type*} [Fintype E]

/-- Maximum total weight of an independent subset of a finite matroid `M` under nonnegative weights
`w : E → ℝ≥0`. -/
@[expose] noncomputable def optWeight (M : Matroid E) (w : E → ℝ≥0) : ℝ≥0 :=
  open scoped Classical in
  (Finset.univ.filter fun I : Finset E => M.Indep (I : Set E)).sup fun I => ∑ e ∈ I, w e

/-- Residual offline optimal weight after contracting `A`: the maximum weight of an independent
subset of `M.contract (A : Set E)`. -/
@[expose] noncomputable def residualOpt (M : Matroid E) (A : Finset E) (w : E → ℝ≥0) : ℝ≥0 :=
  optWeight (M.contract (A : Set E)) w

/-- Marginal loss of adding `e` to `A` under weights `w`. -/
private noncomputable def marginalLoss [DecidableEq E] (M : Matroid E) (A : Finset E) (e : E)
    (w : E → ℝ≥0) : ℝ≥0 :=
  residualOpt M A w - residualOpt M (insert e A) w

theorem sum_le_optWeight {M : Matroid E} {w : E → ℝ≥0} {I : Finset E}
    (hI : M.Indep (I : Set E)) : ∑ e ∈ I, w e ≤ optWeight M w := by
  classical
  exact Finset.le_sup (f := fun J : Finset E => ∑ e ∈ J, w e)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩)

private theorem residualOpt_empty (M : Matroid E) (w : E → ℝ≥0) :
    residualOpt M ∅ w = optWeight M w := by
  simp [residualOpt]

/-- Every nonnegative weight function on a finite matroid achieves `optWeight M w` on a base. -/
private theorem exists_isBase_optWeight (M : Matroid E) (w : E → ℝ≥0) :
    ∃ B : Finset E, M.IsBase (B : Set E) ∧ ∑ e ∈ B, w e = optWeight M w := by
  classical
  let S := Finset.univ.filter fun I : Finset E => M.Indep (I : Set E)
  have hSne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  obtain ⟨I, hI, hIeq⟩ := Finset.exists_mem_eq_sup S hSne (fun J : Finset E => ∑ e ∈ J, w e)
  have hIind : M.Indep (I : Set E) := (Finset.mem_filter.mp hI).2
  obtain ⟨Bset, hB, hIB⟩ := hIind.exists_isBase_superset
  refine ⟨Bset.toFinset, by simpa using hB, ?_⟩
  apply le_antisymm
  · exact sum_le_optWeight (by simpa using hB.indep)
  · have hopt : optWeight M w = ∑ e ∈ I, w e := by
      rw [← hIeq]
      simp only [optWeight, S]
    rw [hopt]
    exact Finset.sum_le_sum_of_subset fun x hx => Set.mem_toFinset.mpr (hIB hx)

/-- Contracting a larger independent set can only reduce the residual optimal weight. -/
private theorem residualOpt_anti {M : Matroid E} {A B : Finset E} (hB : M.Indep (B : Set E))
    (hAB : A ⊆ B) (w : E → ℝ≥0) :
    residualOpt M B w ≤ residualOpt M A w := by
  classical
  have hA : M.Indep (A : Set E) := hB.subset (Finset.coe_subset.mpr hAB)
  refine Finset.sup_le fun I hI => ?_
  have hI' : (M.contract (B : Set E)).Indep (I : Set E) := (Finset.mem_filter.mp hI).2
  rw [hB.contract_indep_iff] at hI'
  refine sum_le_optWeight (M := M.contract (A : Set E)) ?_
  rw [hA.contract_indep_iff]
  exact ⟨hI'.1.mono_right (Finset.coe_subset.mpr hAB),
    hI'.2.subset (Set.union_subset_union_right _ (Finset.coe_subset.mpr hAB))⟩

/-- Submodularity of contraction optima on an independent pair `{e, f}`. -/
private theorem optWeight_add_contract_pair_le {N : Matroid E} {e f : E}
    (hef : e ≠ f) (hpair : N.Indep ({e, f} : Set E)) (w : E → ℝ≥0) :
    optWeight N w + optWeight (N.contract ({e, f} : Set E)) w ≤
      optWeight (N.contract ({e} : Set E)) w + optWeight (N.contract ({f} : Set E)) w := by
  classical
  have he_ind : N.Indep ({e} : Set E) := hpair.subset (by simp)
  have hf_ind : N.Indep ({f} : Set E) := hpair.subset (by simp)
  obtain ⟨B₀, hB₀, hB₀w⟩ := exists_isBase_optWeight N w
  obtain ⟨Bef, hBef, hBefw⟩ := exists_isBase_optWeight (N.contract ({e, f} : Set E)) w
  have hBef_prop : N.IsBase ((Bef : Set E) ∪ ({e, f} : Set E)) ∧
      Disjoint (Bef : Set E) ({e, f} : Set E) :=
    (hpair.contract_isBase_iff).mp hBef
  have he_not_Bef : e ∉ Bef := fun h =>
    Set.disjoint_left.mp hBef_prop.2 h (Set.mem_insert e {f})
  have hf_not_Bef : f ∉ Bef := fun h =>
    Set.disjoint_left.mp hBef_prop.2 h (Set.mem_insert_of_mem e (Set.mem_singleton f))
  rw [← hB₀w, ← hBefw]
  by_cases he0 : e ∈ B₀
  · have h1 : (N.contract ({e} : Set E)).Indep ((B₀.erase e : Finset E) : Set E) := by
      rw [he_ind.contract_indep_iff]
      refine ⟨by simp, ?_⟩
      have : ((B₀.erase e : Finset E) : Set E) ∪ {e} = (B₀ : Set E) := by
        ext z; simp [he0]
      rw [this]
      exact hB₀.indep
    have h2 : (N.contract ({f} : Set E)).Indep ((insert e Bef : Finset E) : Set E) := by
      rw [hf_ind.contract_indep_iff]
      refine ⟨by simp [hef.symm, hf_not_Bef], ?_⟩
      have : ((insert e Bef : Finset E) : Set E) ∪ {f} = (Bef : Set E) ∪ {e, f} := by
        ext z; simp [or_left_comm]
      rw [this]
      exact hBef_prop.1.indep
    calc ∑ x ∈ B₀, w x + ∑ x ∈ Bef, w x
        = ∑ x ∈ B₀.erase e, w x + ∑ x ∈ insert e Bef, w x := by
            rw [Finset.sum_insert he_not_Bef, ← Finset.add_sum_erase B₀ w he0]
            ring
      _ ≤ optWeight (N.contract ({e} : Set E)) w + optWeight (N.contract ({f} : Set E)) w :=
            add_le_add (sum_le_optWeight h1) (sum_le_optWeight h2)
  · by_cases hf0 : f ∈ B₀
    · have h1 : (N.contract ({e} : Set E)).Indep ((insert f Bef : Finset E) : Set E) := by
        rw [he_ind.contract_indep_iff]
        refine ⟨by simp [hef, he_not_Bef], ?_⟩
        have : ((insert f Bef : Finset E) : Set E) ∪ {e} = (Bef : Set E) ∪ {e, f} := by
          ext z; simp
        rw [this]
        exact hBef_prop.1.indep
      have h2 : (N.contract ({f} : Set E)).Indep ((B₀.erase f : Finset E) : Set E) := by
        rw [hf_ind.contract_indep_iff]
        refine ⟨by simp, ?_⟩
        have : ((B₀.erase f : Finset E) : Set E) ∪ {f} = (B₀ : Set E) := by
          ext z; simp [hf0]
        rw [this]
        exact hB₀.indep
      calc ∑ x ∈ B₀, w x + ∑ x ∈ Bef, w x
          = ∑ x ∈ insert f Bef, w x + ∑ x ∈ B₀.erase f, w x := by
              rw [Finset.sum_insert hf_not_Bef, ← Finset.add_sum_erase B₀ w hf0]
              ring
        _ ≤ optWeight (N.contract ({e} : Set E)) w + optWeight (N.contract ({f} : Set E)) w :=
              add_le_add (sum_le_optWeight h1) (sum_le_optWeight h2)
    · have heB₂ : e ∈ (Bef : Set E) ∪ ({e, f} : Set E) := Or.inr (Set.mem_insert e {f})
      obtain ⟨x, hxB₀, hxB₂, hBe, hBf⟩ :=
        exists_symm_exchange hB₀ hBef_prop.1 heB₂ he0
      have hx_not_Bef : x ∉ Bef := fun h => hxB₂ (Or.inl h)
      have hxf : x ≠ f := fun h => hxB₂ (Or.inr (by simp [h]))
      have h1 : (N.contract ({e} : Set E)).Indep ((B₀.erase x : Finset E) : Set E) := by
        rw [he_ind.contract_indep_iff]
        refine ⟨by simp [he0], ?_⟩
        have : ((B₀.erase x : Finset E) : Set E) ∪ {e} = insert e ((B₀ : Set E) \ {x}) := by
          ext z; simp
        rw [this]
        exact hBe.indep
      have h2 : (N.contract ({f} : Set E)).Indep ((insert x Bef : Finset E) : Set E) := by
        rw [hf_ind.contract_indep_iff]
        refine ⟨by simp [hxf.symm, hf_not_Bef], ?_⟩
        have : ((insert x Bef : Finset E) : Set E) ∪ {f} =
            insert x (((Bef : Set E) ∪ ({e, f} : Set E)) \ {e}) := by
          ext z
          simp only [Finset.coe_insert, Set.union_singleton, Set.mem_insert_iff,
            Finset.mem_coe, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | rfl | hz)
            · exact Or.inr ⟨Or.inr (Or.inr rfl), hef.symm⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨Or.inl hz, fun h => he_not_Bef (h ▸ hz)⟩
          · rintro (rfl | ⟨hz | (rfl | rfl), hze⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hz)
            · exact absurd rfl hze
            · exact Or.inl rfl
        rw [this]
        exact hBf.indep
      have hxB₀' : x ∈ B₀ := hxB₀
      calc ∑ y ∈ B₀, w y + ∑ y ∈ Bef, w y
          = ∑ y ∈ B₀.erase x, w y + ∑ y ∈ insert x Bef, w y := by
              rw [Finset.sum_insert hx_not_Bef, ← Finset.add_sum_erase B₀ w hxB₀']
              ring
        _ ≤ optWeight (N.contract ({e} : Set E)) w + optWeight (N.contract ({f} : Set E)) w :=
              add_le_add (sum_le_optWeight h1) (sum_le_optWeight h2)

/-- Adding one element `f` to `A` can only increase the marginal loss of `e`. -/
private theorem marginalLoss_le_insert [DecidableEq E] {M : Matroid E} {A : Finset E} {e f : E}
    (hef : e ≠ f) (heA : e ∉ A) (hfA : f ∉ A)
    (hind : M.Indep ((insert e (insert f A) : Finset E) : Set E)) (w : E → ℝ≥0) :
    marginalLoss M A e w ≤ marginalLoss M (insert f A) e w := by
  have hA : M.Indep (A : Set E) :=
    hind.subset (Finset.coe_subset.mpr
      ((Finset.subset_insert f A).trans (Finset.subset_insert e _)))
  have hAe : M.Indep ((insert e A : Finset E) : Set E) := by
    refine hind.subset ?_
    intro z hz
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz ⊢
    rcases hz with rfl | hzA
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hzA)
  have hpair : (M.contract (A : Set E)).Indep ({e, f} : Set E) := by
    rw [hA.contract_indep_iff]
    refine ⟨by simp [heA, hfA], ?_⟩
    have : ({e, f} : Set E) ∪ (A : Set E) = ((insert e (insert f A) : Finset E) : Set E) := by
      ext z; simp [or_assoc]
    rw [this]
    exact hind
  have hsub := optWeight_add_contract_pair_le hef hpair w
  have hc (x : E) : (M.contract (A : Set E)).contract ({x} : Set E) =
      M.contract ((insert x A : Finset E) : Set E) := by
    rw [Matroid.contract_contract]
    congr 1; ext z; simp
  have hc3 : (M.contract (A : Set E)).contract ({e, f} : Set E) =
      M.contract ((insert e (insert f A) : Finset E) : Set E) := by
    rw [Matroid.contract_contract]
    congr 1; ext z; simp
  rw [hc e, hc f, hc3] at hsub
  change residualOpt M A w - residualOpt M (insert e A) w ≤
    residualOpt M (insert f A) w - residualOpt M (insert e (insert f A)) w
  have hle₁ : residualOpt M (insert e A) w ≤ residualOpt M A w :=
    residualOpt_anti hAe (Finset.subset_insert e A) w
  have hle₂ : residualOpt M (insert e (insert f A)) w ≤ residualOpt M (insert f A) w :=
    residualOpt_anti hind (Finset.subset_insert e (insert f A)) w
  rw [← NNReal.coe_le_coe, NNReal.coe_sub hle₁, NNReal.coe_sub hle₂]
  have hsub' : (residualOpt M A w : ℝ) + (residualOpt M (insert e (insert f A)) w : ℝ) ≤
      (residualOpt M (insert e A) w : ℝ) + (residualOpt M (insert f A) w : ℝ) := by
    exact_mod_cast hsub
  linarith

/-- Marginal loss is monotone in the contracted independent set `A ⊆ B`. -/
private theorem marginalLoss_mono [DecidableEq E] {M : Matroid E} {A B : Finset E} {e : E}
    (hAB : A ⊆ B) (heB : e ∉ B) (hind : M.Indep ((insert e B : Finset E) : Set E))
    (w : E → ℝ≥0) :
    marginalLoss M A e w ≤ marginalLoss M B e w := by
  have hB_eq : B = A ∪ (B \ A) := (Finset.union_sdiff_of_subset hAB).symm
  suffices ∀ (D : Finset E), Disjoint A D → e ∉ A ∪ D →
      M.Indep ((insert e (A ∪ D) : Finset E) : Set E) →
      marginalLoss M A e w ≤ marginalLoss M (A ∪ D) e w by
    rw [hB_eq]
    exact this (B \ A) Finset.disjoint_sdiff (by rwa [← hB_eq]) (by rwa [← hB_eq])
  intro D
  induction D using Finset.induction with
  | empty => intro _ _ _; simp
  | insert f D' hfD' ih =>
    intro hdisj heAD hind'
    have hdisj' : Disjoint A D' := hdisj.mono_right (Finset.subset_insert f D')
    have hfA : f ∉ A := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self f D')
    have hfAD' : f ∉ A ∪ D' := by simp [hfA, hfD']
    have heAD' : e ∉ A ∪ D' := fun h => heAD (by
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
    have hef : e ≠ f := fun h => heAD (by simp [h])
    have hunion : A ∪ insert f D' = insert f (A ∪ D') := by ext z; simp
    rw [hunion] at hind' ⊢
    have hind_sub : M.Indep ((insert e (A ∪ D') : Finset E) : Set E) := by
      refine hind'.subset ?_
      intro z hz
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz ⊢
      rcases hz with rfl | hz
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hz)
    exact (ih hdisj' heAD' hind_sub).trans (marginalLoss_le_insert hef heAD' hfAD' hind' w)

/-- Summing marginal losses over any independent set `I` of `M.contract A` is at most
`residualOpt M A w`. -/
private theorem sum_marginalLoss_le_residualOpt [DecidableEq E] {M : Matroid E} {A I : Finset E}
    (hA : M.Indep (A : Set E)) (hI : (M.contract (A : Set E)).Indep (I : Set E)) (w : E → ℝ≥0) :
    ∑ e ∈ I, marginalLoss M A e w ≤ residualOpt M A w := by
  suffices h : ∑ e ∈ I, marginalLoss M A e w ≤ residualOpt M A w - residualOpt M (A ∪ I) w from
    h.trans tsub_le_self
  induction I using Finset.induction with
  | empty => simp
  | insert e J heJ ih =>
    have hJ : (M.contract (A : Set E)).Indep (J : Set E) :=
      hI.subset (Finset.coe_subset.mpr (Finset.subset_insert e J))
    have hI' := (hA.contract_indep_iff).mp hI
    have heA : e ∉ A := Set.disjoint_left.mp hI'.1 (by simp)
    have heAJ : e ∉ A ∪ J := by simp [heA, heJ]
    have hAI_eq : A ∪ insert e J = insert e (A ∪ J) := by ext z; simp
    have hind_all : M.Indep ((insert e (A ∪ J) : Finset E) : Set E) := by
      have hset : ((insert e (A ∪ J) : Finset E) : Set E) =
          ((insert e J : Finset E) : Set E) ∪ (A : Set E) := by
        ext z; simp [or_comm, or_left_comm]
      rw [hset]
      exact hI'.2
    have hind_AJ : M.Indep ((A ∪ J : Finset E) : Set E) :=
      hind_all.subset (Finset.coe_subset.mpr (Finset.subset_insert e (A ∪ J)))
    have hstep := marginalLoss_mono Finset.subset_union_left heAJ hind_all w
    have hih := ih hJ
    rw [Finset.sum_insert heJ, hAI_eq]
    have hle1 : residualOpt M (A ∪ J) w ≤ residualOpt M A w :=
      residualOpt_anti hind_AJ Finset.subset_union_left w
    have hle2 : residualOpt M (insert e (A ∪ J)) w ≤ residualOpt M (A ∪ J) w :=
      residualOpt_anti hind_all (Finset.subset_insert e (A ∪ J)) w
    have hle3 : residualOpt M (insert e (A ∪ J)) w ≤ residualOpt M A w := hle2.trans hle1
    rw [← NNReal.coe_le_coe]
    have h1 : (marginalLoss M A e w : ℝ) ≤
        (residualOpt M (A ∪ J) w : ℝ) - (residualOpt M (insert e (A ∪ J)) w : ℝ) := by
      rw [← NNReal.coe_sub hle2]
      exact NNReal.coe_le_coe.mpr hstep
    have h2 : ((∑ x ∈ J, marginalLoss M A x w : ℝ≥0) : ℝ) ≤
        (residualOpt M A w : ℝ) - (residualOpt M (A ∪ J) w : ℝ) := by
      have := NNReal.coe_le_coe.mpr hih
      rwa [NNReal.coe_sub hle1] at this
    rw [NNReal.coe_add, NNReal.coe_sub hle3]
    linarith

end MatroidSubmodularity

/-! ### Balanced thresholds and the online algorithm -/

section OnlineAlgorithm

/-- One step of the online threshold algorithm: accept `e` if `insert e A` stays independent in `M`
and `w e` meets the state-dependent threshold `τ A e`. -/
@[expose] noncomputable def onlineThresholdStep {E : Type*} [DecidableEq E]
    (M : Matroid E) (τ : Finset E → E → ℝ≥0) (w : E → ℝ≥0) (A : Finset E) (e : E) : Finset E :=
  open scoped Classical in
  if M.Indep ((insert e A : Finset E) : Set E) ∧ τ A e ≤ w e then insert e A else A

/-- Online threshold selection along a list `L` of arriving elements, starting from `∅`. -/
@[expose] noncomputable def onlineThresholdRun {E : Type*} [DecidableEq E]
    (M : Matroid E) (τ : Finset E → E → ℝ≥0) (w : E → ℝ≥0) (L : List E) : Finset E :=
  L.foldl (onlineThresholdStep M τ w) ∅

/-- The arrival list induced by a bijection `σ : Fin (Fintype.card E) ≃ E`. -/
@[expose] def arrivalList {E : Type*} [Fintype E] (σ : Fin (Fintype.card E) ≃ E) : List E :=
  (List.finRange (Fintype.card E)).map σ

private theorem subset_onlineThresholdStep {E : Type*} [DecidableEq E]
    (M : Matroid E) (τ : Finset E → E → ℝ≥0) (w : E → ℝ≥0) (A : Finset E) (e : E) :
    A ⊆ onlineThresholdStep M τ w A e := by
  classical
  simp only [onlineThresholdStep]
  split_ifs
  · exact Finset.subset_insert e A
  · exact Finset.Subset.refl A

private theorem subset_foldl_onlineThresholdStep {E : Type*} [DecidableEq E]
    (M : Matroid E) (τ : Finset E → E → ℝ≥0) (w : E → ℝ≥0) (A : Finset E) (L : List E) :
    A ⊆ L.foldl (onlineThresholdStep M τ w) A := by
  induction L generalizing A with
  | nil => exact Finset.Subset.refl A
  | cons e rest ih =>
    exact (subset_onlineThresholdStep M τ w A e).trans (ih _)

private theorem foldl_onlineThresholdStep_indep {E : Type*} [DecidableEq E]
    (M : Matroid E) (τ : Finset E → E → ℝ≥0) (w : E → ℝ≥0)
    {A : Finset E} (hA : M.Indep (A : Set E)) (L : List E) :
    M.Indep ((L.foldl (onlineThresholdStep M τ w) A : Finset E) : Set E) := by
  induction L generalizing A with
  | nil => exact hA
  | cons e rest ih =>
    refine ih ?_
    classical
    simp only [onlineThresholdStep]
    split_ifs with h
    · exact h.1
    · exact hA

/-- The online threshold algorithm always produces an independent set of `M`. -/
theorem onlineThresholdRun_indep {E : Type*} [DecidableEq E]
    (M : Matroid E) (τ : Finset E → E → ℝ≥0) (w : E → ℝ≥0) (L : List E) :
    M.Indep ((onlineThresholdRun M τ w L : Finset E) : Set E) :=
  foldl_onlineThresholdStep_indep M τ w (by simp) L

private theorem foldl_onlineThresholdStep_update_of_notMem {E : Type*} [DecidableEq E]
    (M : Matroid E) (τ : Finset E → E → ℝ≥0) (w : E → ℝ≥0) {e : E} (z : ℝ≥0) (A : Finset E)
    {L : List E} (he : e ∉ L) :
    L.foldl (onlineThresholdStep M τ (Function.update w e z)) A =
      L.foldl (onlineThresholdStep M τ w) A := by
  induction L generalizing A with
  | nil => rfl
  | cons x rest ih =>
    have hxe : x ≠ e := fun h => he (h ▸ List.mem_cons_self ..)
    have her : e ∉ rest := fun h => he (List.mem_cons_of_mem x h)
    simp only [List.foldl_cons]
    have hstep : onlineThresholdStep M τ (Function.update w e z) A x =
        onlineThresholdStep M τ w A x := by
      classical
      simp [onlineThresholdStep, Function.update_of_ne hxe]
    rw [hstep]
    exact ih _ her

/-- Threshold revenue accumulated during `L.foldl (onlineThresholdStep M τ w) A`. -/
private noncomputable def thresholdRev {E : Type*} [DecidableEq E]
    (M : Matroid E) (τ : Finset E → E → ℝ≥0) (w : E → ℝ≥0) : Finset E → List E → ℝ≥0∞
  | _, [] => 0
  | A, e :: rest =>
      open scoped Classical in
      (if M.Indep ((insert e A : Finset E) : Set E) ∧ τ A e ≤ w e then (τ A e : ℝ≥0∞) else 0) +
        thresholdRev M τ w (onlineThresholdStep M τ w A e) rest

/-- Excess utility accumulated during `L.foldl (onlineThresholdStep M τ w) A`, evaluated on
weights `w'` for the excess while running the trajectory on `w`. -/
private noncomputable def excessUtil {E : Type*} [DecidableEq E]
    (M : Matroid E) (τ : Finset E → E → ℝ≥0) (w w' : E → ℝ≥0) : Finset E → List E → ℝ≥0∞
  | _, [] => 0
  | A, e :: rest =>
      open scoped Classical in
      (if M.Indep ((insert e A : Finset E) : Set E) then ((w' e - τ A e : ℝ≥0) : ℝ≥0∞) else 0) +
        excessUtil M τ w w' (onlineThresholdStep M τ w A e) rest

/-- Exact pointwise decomposition of the weight collected during `L` into threshold revenue and
excess utility. -/
private theorem sum_foldl_eq_add_thresholdRev_excessUtil {E : Type*} [DecidableEq E]
    (M : Matroid E) (τ : Finset E → E → ℝ≥0) (w : E → ℝ≥0) :
    ∀ (L : List E) (A : Finset E), L.Nodup → (∀ x ∈ L, x ∉ A) →
      ∑ x ∈ L.foldl (onlineThresholdStep M τ w) A, (w x : ℝ≥0∞) =
        (∑ x ∈ A, (w x : ℝ≥0∞)) + thresholdRev M τ w A L + excessUtil M τ w w A L
  | [], A, _, _ => by simp [thresholdRev, excessUtil]
  | e :: rest, A, hnd, hdisj => by
    classical
    obtain ⟨her, hnd'⟩ := List.nodup_cons.mp hnd
    have heA : e ∉ A := hdisj e (List.mem_cons_self ..)
    have hdisj' : ∀ x ∈ rest, x ∉ onlineThresholdStep M τ w A e := by
      intro x hx
      have hxA : x ∉ A := hdisj x (List.mem_cons_of_mem e hx)
      have hxe : x ≠ e := fun h => her (h ▸ hx)
      simp only [onlineThresholdStep]
      split_ifs <;> simp [hxA, hxe]
    rw [List.foldl_cons, sum_foldl_eq_add_thresholdRev_excessUtil M τ w rest _ hnd' hdisj',
      thresholdRev, excessUtil]
    simp only [onlineThresholdStep]
    by_cases h1 : M.Indep ((insert e A : Finset E) : Set E)
    · by_cases h2 : τ A e ≤ w e
      · simp only [h1, h2, and_self, ↓reduceIte, Finset.sum_insert heA]
        have hw : (w e : ℝ≥0∞) = (τ A e : ℝ≥0∞) + ((w e - τ A e : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.coe_add, add_tsub_cancel_of_le h2]
        rw [hw]
        ring
      · have hzero : (w e - τ A e : ℝ≥0) = 0 := tsub_eq_zero_of_le (le_of_not_ge h2)
        simp only [h1, h2, and_false, ↓reduceIte, hzero, ENNReal.coe_zero, zero_add]
    · simp only [h1, false_and, ↓reduceIte, zero_add]

open scoped Classical in
/-- Rewriting `excessUtil` as a sum over positions in `L`. -/
private theorem excessUtil_eq_sum_fin {E : Type*} [DecidableEq E]
    (M : Matroid E) (τ : Finset E → E → ℝ≥0) (w w' : E → ℝ≥0) :
    ∀ (L : List E) (A : Finset E),
      excessUtil M τ w w' A L =
        ∑ k : Fin L.length,
          if M.Indep ((insert L[k.val] ((L.take k.val).foldl (onlineThresholdStep M τ w) A) :
              Finset E) : Set E) then
            ((w' L[k.val] - τ ((L.take k.val).foldl (onlineThresholdStep M τ w) A) L[k.val] :
              ℝ≥0) : ℝ≥0∞)
          else 0
  | [], A => by simp [excessUtil]
  | e :: rest, A => by
    rw [excessUtil, excessUtil_eq_sum_fin M τ w w' rest (onlineThresholdStep M τ w A e)]
    change _ = ∑ k : Fin (rest.length + 1),
      if M.Indep ((insert (e :: rest)[k.val]
          (((e :: rest).take k.val).foldl (onlineThresholdStep M τ w) A) : Finset E) : Set E) then
        ((w' (e :: rest)[k.val] -
          τ (((e :: rest).take k.val).foldl (onlineThresholdStep M τ w) A) (e :: rest)[k.val] :
            ℝ≥0) : ℝ≥0∞)
      else 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, List.take_zero, List.foldl_nil,
      Fin.val_succ, List.getElem_cons_succ, List.take_succ_cons, List.foldl_cons]
    rfl

variable {E : Type*} [Fintype E]

/-- Expected offline optimal weight in `M` under independent weights `μ`. -/
noncomputable def expectedOpt (M : Matroid E) (μ : E → PMF ℝ≥0) : ℝ≥0∞ :=
  ∑' w, piFintype μ w * (optWeight M w : ℝ≥0∞)

/-- Expected residual offline optimal weight in `M.contract A` under independent weights `μ`. -/
noncomputable def expectedResidualOpt (M : Matroid E) (μ : E → PMF ℝ≥0) (A : Finset E) : ℝ≥0∞ :=
  ∑' w, piFintype μ w * (residualOpt M A w : ℝ≥0∞)

private theorem expectedResidualOpt_empty (M : Matroid E) (μ : E → PMF ℝ≥0) :
    expectedResidualOpt M μ ∅ = expectedOpt M μ := by
  simp [expectedResidualOpt, expectedOpt, residualOpt_empty]

private theorem expectedResidualOpt_anti {M : Matroid E} (μ : E → PMF ℝ≥0) {A B : Finset E}
    (hB : M.Indep (B : Set E)) (hAB : A ⊆ B) :
    expectedResidualOpt M μ B ≤ expectedResidualOpt M μ A :=
  tsum_le_tsum fun w => by gcongr; exact residualOpt_anti hB hAB w

private theorem expectedResidualOpt_ne_top {M : Matroid E} {μ : E → PMF ℝ≥0}
    (hOpt : expectedOpt M μ ≠ ⊤) {A : Finset E} (hA : M.Indep (A : Set E)) :
    expectedResidualOpt M μ A ≠ ⊤ := by
  refine ne_top_of_le_ne_top hOpt ?_
  rw [← expectedResidualOpt_empty]
  exact expectedResidualOpt_anti μ hA (Finset.empty_subset A)

/-- The Kleinberg–Weinberg balanced threshold for element `e` given currently accepted set `A`:
half the expected marginal loss `E[residualOpt M A - residualOpt M (insert e A)]`. -/
noncomputable def balancedThreshold [DecidableEq E] (M : Matroid E) (μ : E → PMF ℝ≥0)
    (A : Finset E) (e : E) : ℝ≥0 :=
  ((expectedResidualOpt M μ A - expectedResidualOpt M μ (insert e A)) / 2).toNNReal

/-- Expected weight collected by `onlineThresholdRun M τ` under independent weights `μ` and
arrival order `σ`. -/
noncomputable def expectedOnlineWeight [DecidableEq E] (M : Matroid E) (τ : Finset E → E → ℝ≥0)
    (μ : E → PMF ℝ≥0) (σ : Fin (Fintype.card E) ≃ E) : ℝ≥0∞ :=
  ∑' w, piFintype μ w * ∑ e ∈ onlineThresholdRun M τ w (arrivalList σ), (w e : ℝ≥0∞)

variable [DecidableEq E]

/-- Twice the balanced threshold equals the expected marginal loss when `expectedOpt M μ < ⊤`. -/
private theorem two_mul_balancedThreshold_eq {M : Matroid E} {μ : E → PMF ℝ≥0}
    (hOpt : expectedOpt M μ ≠ ⊤) {A : Finset E} {e : E}
    (hind : M.Indep ((insert e A : Finset E) : Set E)) :
    2 * (balancedThreshold M μ A e : ℝ≥0∞) =
      ∑' w, piFintype μ w * (marginalLoss M A e w : ℝ≥0∞) := by
  have hA : M.Indep (A : Set E) := hind.subset (Finset.coe_subset.mpr (Finset.subset_insert e A))
  have hfinA := expectedResidualOpt_ne_top hOpt hA
  have hfinAe := expectedResidualOpt_ne_top hOpt hind
  have hsub_ne_top : expectedResidualOpt M μ A - expectedResidualOpt M μ (insert e A) ≠ ⊤ :=
    ENNReal.sub_ne_top hfinA
  have h2 : 2 * (balancedThreshold M μ A e : ℝ≥0∞) =
      expectedResidualOpt M μ A - expectedResidualOpt M μ (insert e A) := by
    rw [balancedThreshold, ENNReal.coe_toNNReal (ENNReal.div_ne_top hsub_ne_top two_ne_zero),
      ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [h2]
  refine ENNReal.sub_eq_of_eq_add hfinAe ?_
  rw [expectedResidualOpt, expectedResidualOpt, ← tsum_add]
  refine tsum_congr fun w => ?_
  rw [← mul_add, ← ENNReal.coe_add, marginalLoss,
    tsub_add_cancel_of_le (residualOpt_anti hind (Finset.subset_insert e A) w)]

/-- Twice the balanced threshold plus the next expected residual optimum equals the current
expected residual optimum. -/
private theorem two_mul_balancedThreshold_add {M : Matroid E} {μ : E → PMF ℝ≥0}
    (hOpt : expectedOpt M μ ≠ ⊤) {A : Finset E} {e : E}
    (hind : M.Indep ((insert e A : Finset E) : Set E)) :
    2 * (balancedThreshold M μ A e : ℝ≥0∞) + expectedResidualOpt M μ (insert e A) =
      expectedResidualOpt M μ A := by
  have hA : M.Indep (A : Set E) := hind.subset (Finset.coe_subset.mpr (Finset.subset_insert e A))
  have hfinA := expectedResidualOpt_ne_top hOpt hA
  have hsub_ne_top : expectedResidualOpt M μ A - expectedResidualOpt M μ (insert e A) ≠ ⊤ :=
    ENNReal.sub_ne_top hfinA
  rw [balancedThreshold, ENNReal.coe_toNNReal (ENNReal.div_ne_top hsub_ne_top two_ne_zero),
    ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top,
    tsub_add_cancel_of_le (expectedResidualOpt_anti μ hind (Finset.subset_insert e A))]

private theorem balancedThreshold_mono {M : Matroid E} {μ : E → PMF ℝ≥0}
    (hOpt : expectedOpt M μ ≠ ⊤) {A B : Finset E} {e : E}
    (hAB : A ⊆ B) (heB : e ∉ B) (hind : M.Indep ((insert e B : Finset E) : Set E)) :
    balancedThreshold M μ A e ≤ balancedThreshold M μ B e := by
  have hindA : M.Indep ((insert e A : Finset E) : Set E) :=
    hind.subset (Finset.coe_subset.mpr (Finset.insert_subset_insert e hAB))
  have h2le : 2 * (balancedThreshold M μ A e : ℝ≥0∞) ≤
      2 * (balancedThreshold M μ B e : ℝ≥0∞) := by
    rw [two_mul_balancedThreshold_eq hOpt hindA, two_mul_balancedThreshold_eq hOpt hind]
    exact tsum_le_tsum fun w => by gcongr; exact marginalLoss_mono hAB heB hind w
  have hcoe : (balancedThreshold M μ A e : ℝ≥0∞) ≤ (balancedThreshold M μ B e : ℝ≥0∞) :=
    (ENNReal.mul_le_mul_iff_right (a := 2) two_ne_zero ENNReal.ofNat_ne_top).mp h2le
  exact_mod_cast hcoe

private theorem two_mul_sum_balancedThreshold_le {M : Matroid E} {μ : E → PMF ℝ≥0}
    (hOpt : expectedOpt M μ ≠ ⊤) {A I : Finset E}
    (hA : M.Indep (A : Set E)) (hI : (M.contract (A : Set E)).Indep (I : Set E)) :
    2 * ∑ e ∈ I, (balancedThreshold M μ A e : ℝ≥0∞) ≤ expectedResidualOpt M μ A := by
  have hI' := (hA.contract_indep_iff).mp hI
  calc 2 * ∑ e ∈ I, (balancedThreshold M μ A e : ℝ≥0∞)
      = ∑ e ∈ I, 2 * (balancedThreshold M μ A e : ℝ≥0∞) := Finset.mul_sum ..
    _ = ∑ e ∈ I, ∑' w, piFintype μ w * (marginalLoss M A e w : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun e he => two_mul_balancedThreshold_eq hOpt ?_
          refine hI'.2.subset ?_
          intro z hz
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
          rcases hz with rfl | hzA
          · exact Or.inl he
          · exact Or.inr hzA
    _ = ∑' w, ∑ e ∈ I, piFintype μ w * (marginalLoss M A e w : ℝ≥0∞) :=
          (tsum_finset_sum_ennreal I _).symm
    _ = ∑' w, piFintype μ w * ((∑ e ∈ I, marginalLoss M A e w : ℝ≥0) : ℝ≥0∞) := by
          refine tsum_congr fun w => ?_
          rw [← Finset.mul_sum]
          push_cast
          rfl
    _ ≤ expectedResidualOpt M μ A :=
          tsum_le_tsum fun w => by gcongr; exact sum_marginalLoss_le_residualOpt hA hI w

/-- Deterministic telescoping of twice the balanced threshold revenue along any arrival list `L`. -/
private theorem two_mul_thresholdRev_add_expectedResidualOpt {M : Matroid E} {μ : E → PMF ℝ≥0}
    (hOpt : expectedOpt M μ ≠ ⊤) (w : E → ℝ≥0) :
    ∀ (L : List E) (A : Finset E), M.Indep (A : Set E) →
      2 * thresholdRev M (balancedThreshold M μ) w A L +
          expectedResidualOpt M μ (L.foldl (onlineThresholdStep M (balancedThreshold M μ) w) A) =
        expectedResidualOpt M μ A
  | [], A, _ => by simp [thresholdRev]
  | e :: rest, A, hA => by
    classical
    rw [List.foldl_cons, thresholdRev, mul_add]
    have hstep_ind : M.Indep ((onlineThresholdStep M (balancedThreshold M μ) w A e : Finset E) :
        Set E) := by
      simp only [onlineThresholdStep]
      split_ifs with h
      · exact h.1
      · exact hA
    have ih := two_mul_thresholdRev_add_expectedResidualOpt hOpt w rest _ hstep_ind
    rw [add_assoc, ih]
    simp only [onlineThresholdStep]
    split_ifs with h
    · exact two_mul_balancedThreshold_add hOpt h.1
    · simp

/-- Decoupling the expected excess utility onto an independent weight copy `w'`. -/
private theorem tsum_excessUtil_eq_decoupled (M : Matroid E) (τ : Finset E → E → ℝ≥0)
    (μ : E → PMF ℝ≥0) {L : List E} (hnd : L.Nodup) :
    ∑' w, piFintype μ w * excessUtil M τ w w ∅ L =
      ∑' w, piFintype μ w * ∑' w', piFintype μ w' * excessUtil M τ w w' ∅ L := by
  classical
  have h1 : ∑' w, piFintype μ w * excessUtil M τ w w ∅ L =
      ∑ k : Fin L.length, ∑' w, piFintype μ w *
        (if M.Indep ((insert L[k.val] ((L.take k.val).foldl (onlineThresholdStep M τ w) ∅) :
            Finset E) : Set E) then
          ((w L[k.val] - τ ((L.take k.val).foldl (onlineThresholdStep M τ w) ∅) L[k.val] :
            ℝ≥0) : ℝ≥0∞)
        else 0) := by
    rw [← tsum_finset_sum_ennreal]
    refine tsum_congr fun w => ?_
    rw [excessUtil_eq_sum_fin, Finset.mul_sum]
  have h2 : ∑' w, piFintype μ w * ∑' w', piFintype μ w' * excessUtil M τ w w' ∅ L =
      ∑ k : Fin L.length, ∑' w, piFintype μ w * ∑' w', piFintype μ w' *
        (if M.Indep ((insert L[k.val] ((L.take k.val).foldl (onlineThresholdStep M τ w) ∅) :
            Finset E) : Set E) then
          ((w' L[k.val] - τ ((L.take k.val).foldl (onlineThresholdStep M τ w) ∅) L[k.val] :
            ℝ≥0) : ℝ≥0∞)
        else 0) := by
    rw [← tsum_finset_sum_ennreal]
    refine tsum_congr fun w => ?_
    rw [← Finset.mul_sum, ← tsum_finset_sum_ennreal]
    congr 1
    refine tsum_congr fun w' => ?_
    rw [excessUtil_eq_sum_fin, Finset.mul_sum]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnotmem : L[k.val] ∉ L.take k.val := by
    intro hm
    rw [List.mem_iff_getElem] at hm
    obtain ⟨j, hj, hget⟩ := hm
    have hjlt : j < k.val := by
      have := List.length_take_le k.val L
      omega
    rw [List.getElem_take] at hget
    have hjeq := hnd.getElem_inj_iff.mp hget
    omega
  refine tsum_piFintype_decouple μ L[k.val] (fun w y =>
    if M.Indep ((insert L[k.val] ((L.take k.val).foldl (onlineThresholdStep M τ w) ∅) :
        Finset E) : Set E) then
      ((y - τ ((L.take k.val).foldl (onlineThresholdStep M τ w) ∅) L[k.val] : ℝ≥0) : ℝ≥0∞)
    else 0) fun w y z => ?_
  rw [foldl_onlineThresholdStep_update_of_notMem M τ w z ∅ hnotmem]

/-- Pointwise lower bound on the decoupled excess utility for a fixed pair `(w, w')`. -/
private theorem two_mul_residualOpt_le_excessUtil_add {M : Matroid E} {μ : E → PMF ℝ≥0}
    (hOpt : expectedOpt M μ ≠ ⊤) (σ : Fin (Fintype.card E) ≃ E) (w w' : E → ℝ≥0) :
    let τ := balancedThreshold M μ
    let A := onlineThresholdRun M τ w (arrivalList σ)
    2 * (residualOpt M A w' : ℝ≥0∞) ≤
      2 * excessUtil M τ w w' ∅ (arrivalList σ) + expectedResidualOpt M μ A := by
  classical
  intro τ A
  have hA : M.Indep (A : Set E) := onlineThresholdRun_indep M τ w (arrivalList σ)
  obtain ⟨I, hIbase, hIw'⟩ := exists_isBase_optWeight (M.contract (A : Set E)) w'
  have hI : (M.contract (A : Set E)).Indep (I : Set E) := hIbase.indep
  have hI' := (hA.contract_indep_iff).mp hI
  have hlen : (arrivalList σ).length = Fintype.card E := by simp [arrivalList]
  let F : Fin (arrivalList σ).length → ℝ≥0∞ := fun k =>
    if M.Indep ((insert (arrivalList σ)[k.val]
        (((arrivalList σ).take k.val).foldl (onlineThresholdStep M τ w) ∅) : Finset E) : Set E)
    then
      ((w' (arrivalList σ)[k.val] -
        τ (((arrivalList σ).take k.val).foldl (onlineThresholdStep M τ w) ∅)
          (arrivalList σ)[k.val] : ℝ≥0) : ℝ≥0∞)
    else 0
  let emb : E ↪ Fin (arrivalList σ).length :=
    ⟨fun e => ⟨(σ.symm e).val, by rw [hlen]; exact (σ.symm e).isLt⟩, fun e₁ e₂ h => by
      have hval : (σ.symm e₁).val = (σ.symm e₂).val := by simpa using congrArg Fin.val h
      exact σ.symm.injective (Fin.ext hval)⟩
  have hterm : ∀ e ∈ I, (w' e : ℝ≥0∞) ≤ F (emb e) + (τ A e : ℝ≥0∞) := by
    intro e heI
    set k : Fin (arrivalList σ).length := emb e
    have hget : (arrivalList σ)[k.val] = e := by
      change ((List.finRange (Fintype.card E)).map σ)[(σ.symm e).val]'(by
        simp) = e
      simp
    set Ak := ((arrivalList σ).take k.val).foldl (onlineThresholdStep M τ w) ∅
    have hAkA : Ak ⊆ A := by
      have hsplit : arrivalList σ = (arrivalList σ).take k.val ++ (arrivalList σ).drop k.val :=
        (List.take_append_drop k.val _).symm
      change Ak ⊆ (arrivalList σ).foldl (onlineThresholdStep M τ w) ∅
      rw [hsplit, List.foldl_append]
      exact subset_foldl_onlineThresholdStep M τ w Ak _
    have heA : e ∉ A := Set.disjoint_left.mp hI'.1 heI
    have hindAe : M.Indep ((insert e A : Finset E) : Set E) := by
      refine hI'.2.subset ?_
      intro z hz
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
      rcases hz with rfl | hzA
      · exact Or.inl heI
      · exact Or.inr hzA
    have hindAke : M.Indep ((insert e Ak : Finset E) : Set E) :=
      hindAe.subset (Finset.coe_subset.mpr (Finset.insert_subset_insert e hAkA))
    have hmono : τ Ak e ≤ τ A e := balancedThreshold_mono hOpt hAkA heA hindAe
    have hF : F (emb e) = ((w' e - τ Ak e : ℝ≥0) : ℝ≥0∞) := by
      change (if M.Indep ((insert (arrivalList σ)[k.val] Ak : Finset E) : Set E) then
        ((w' (arrivalList σ)[k.val] - τ Ak (arrivalList σ)[k.val] : ℝ≥0) : ℝ≥0∞) else 0) = _
      rw [hget]
      exact ite_eq_left_iff.mpr fun h => absurd hindAke h
    rw [hF, ← ENNReal.coe_add]
    have hnn : w' e ≤ (w' e - τ Ak e) + τ A e :=
      calc w' e ≤ (w' e - τ Ak e) + τ Ak e := le_tsub_add
        _ ≤ (w' e - τ Ak e) + τ A e := by gcongr
    exact_mod_cast hnn
  have hsumI : (residualOpt M A w' : ℝ≥0∞) ≤
      excessUtil M τ w w' ∅ (arrivalList σ) + ∑ e ∈ I, (τ A e : ℝ≥0∞) := by
    rw [residualOpt, ← hIw']
    push_cast
    calc ∑ e ∈ I, (w' e : ℝ≥0∞)
        ≤ ∑ e ∈ I, (F (emb e) + (τ A e : ℝ≥0∞)) := Finset.sum_le_sum hterm
      _ = (∑ e ∈ I, F (emb e)) + ∑ e ∈ I, (τ A e : ℝ≥0∞) := Finset.sum_add_distrib
      _ ≤ excessUtil M τ w w' ∅ (arrivalList σ) + ∑ e ∈ I, (τ A e : ℝ≥0∞) := by
            gcongr
            rw [excessUtil_eq_sum_fin, ← Finset.sum_map I emb F]
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc 2 * (residualOpt M A w' : ℝ≥0∞)
      ≤ 2 * (excessUtil M τ w w' ∅ (arrivalList σ) + ∑ e ∈ I, (τ A e : ℝ≥0∞)) := by gcongr
    _ = 2 * excessUtil M τ w w' ∅ (arrivalList σ) + 2 * ∑ e ∈ I, (τ A e : ℝ≥0∞) := mul_add ..
    _ ≤ 2 * excessUtil M τ w w' ∅ (arrivalList σ) + expectedResidualOpt M μ A := by
          gcongr
          exact two_mul_sum_balancedThreshold_le hOpt hA hI

/-- **Kleinberg–Weinberg Matroid Prophet Inequality** ([KleinbergWeinberg2012]):
for any finite matroid `M : Matroid E`, independent nonnegative weight laws `μ : E → PMF ℝ≥0`
with finite expected optimal weight `expectedOpt M μ ≠ ⊤`, and any fixed arrival order
`σ : Fin (Fintype.card E) ≃ E`, the online algorithm using `balancedThreshold M μ` selects an
independent set (`onlineThresholdRun_indep`) of expected weight at least `expectedOpt M μ / 2`. -/
theorem expectedOpt_le_two_mul_expectedOnlineWeight (M : Matroid E) (μ : E → PMF ℝ≥0)
    (σ : Fin (Fintype.card E) ≃ E) (hOpt : expectedOpt M μ ≠ ⊤) :
    expectedOpt M μ ≤
      2 * expectedOnlineWeight M (balancedThreshold M μ) μ σ := by
  set τ := balancedThreshold M μ
  set L := arrivalList σ
  have hnd : L.Nodup := (List.nodup_finRange _).map σ.injective
  have hrev :
      2 * (∑' w, piFintype μ w * thresholdRev M τ w ∅ L) +
          (∑' w, piFintype μ w * expectedResidualOpt M μ (onlineThresholdRun M τ w L)) =
        expectedOpt M μ := by
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
    calc ∑' w, (2 * (piFintype μ w * thresholdRev M τ w ∅ L) +
            piFintype μ w * expectedResidualOpt M μ (onlineThresholdRun M τ w L))
        = ∑' w, piFintype μ w * (2 * thresholdRev M τ w ∅ L +
            expectedResidualOpt M μ (onlineThresholdRun M τ w L)) :=
            tsum_congr fun w => by ring
      _ = ∑' w, piFintype μ w * expectedResidualOpt M μ ∅ :=
            tsum_congr fun w => by
              rw [onlineThresholdRun,
                two_mul_thresholdRev_add_expectedResidualOpt hOpt w L ∅ (by simp)]
      _ = expectedOpt M μ := by
            rw [tsum_pmf_mul_const, expectedResidualOpt_empty]
  have hexcess :
      ∑' w, piFintype μ w * expectedResidualOpt M μ (onlineThresholdRun M τ w L) ≤
        2 * ∑' w, piFintype μ w * excessUtil M τ w w ∅ L := by
    rw [tsum_excessUtil_eq_decoupled M τ μ hnd, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun w => ?_
    have hA : M.Indep ((onlineThresholdRun M τ w L : Finset E) : Set E) :=
      onlineThresholdRun_indep M τ w L
    have hfinA := expectedResidualOpt_ne_top hOpt hA
    have hstep : 2 * expectedResidualOpt M μ (onlineThresholdRun M τ w L) ≤
        2 * (∑' w', piFintype μ w' * excessUtil M τ w w' ∅ L) +
          expectedResidualOpt M μ (onlineThresholdRun M τ w L) := by
      calc 2 * expectedResidualOpt M μ (onlineThresholdRun M τ w L)
          = ∑' w', piFintype μ w' *
              (2 * (residualOpt M (onlineThresholdRun M τ w L) w' : ℝ≥0∞)) := by
              rw [expectedResidualOpt, ← ENNReal.tsum_mul_left]
              exact tsum_congr fun w' => by ring
        _ ≤ ∑' w', piFintype μ w' * (2 * excessUtil M τ w w' ∅ L +
              expectedResidualOpt M μ (onlineThresholdRun M τ w L)) :=
              tsum_le_tsum fun w' => by
                gcongr
                exact two_mul_residualOpt_le_excessUtil_add hOpt σ w w'
        _ = 2 * (∑' w', piFintype μ w' * excessUtil M τ w w' ∅ L) +
              expectedResidualOpt M μ (onlineThresholdRun M τ w L) := by
              simp_rw [mul_add, tsum_add, tsum_pmf_mul_const]
              congr 1
              rw [← ENNReal.tsum_mul_left]
              exact tsum_congr fun w' => by ring
    have hcancel : expectedResidualOpt M μ (onlineThresholdRun M τ w L) ≤
        2 * ∑' w', piFintype μ w' * excessUtil M τ w w' ∅ L := by
      refine ENNReal.le_of_add_le_add_right hfinA ?_
      rwa [← two_mul]
    calc piFintype μ w * expectedResidualOpt M μ (onlineThresholdRun M τ w L)
        ≤ piFintype μ w * (2 * ∑' w', piFintype μ w' * excessUtil M τ w w' ∅ L) := by gcongr
      _ = 2 * (piFintype μ w * ∑' w', piFintype μ w' * excessUtil M τ w w' ∅ L) := by ring
  have hdecomp : expectedOnlineWeight M τ μ σ =
      (∑' w, piFintype μ w * thresholdRev M τ w ∅ L) +
        (∑' w, piFintype μ w * excessUtil M τ w w ∅ L) := by
    rw [expectedOnlineWeight, ← tsum_add]
    refine tsum_congr fun w => ?_
    rw [onlineThresholdRun,
      sum_foldl_eq_add_thresholdRev_excessUtil M τ w L ∅ hnd (by simp),
      Finset.sum_empty, zero_add, mul_add]
  rw [hdecomp, mul_add, ← hrev]
  gcongr

end OnlineAlgorithm

/-! ### Uniform matroids: multiple-choice and rank-1 corollaries -/

section UniformCorollaries

/-- The `k`-uniform matroid on `E`: every finite subset of cardinality at most `k` is
independent. -/
noncomputable def uniformMatroid (E : Type*) (k : ℕ) : Matroid E :=
  letI := Classical.decEq E
  (IndepMatroid.ofFinset Set.univ (fun I : Finset E => I.card ≤ k)
    (show (∅ : Finset E).card ≤ k by simp)
    (fun _ _ hB hAB => (Finset.card_le_card hAB).trans hB)
    (fun I J _ hJ hlt => by
      have hne : (J \ I).Nonempty := Finset.sdiff_nonempty.mpr fun hJI =>
        not_le_of_gt hlt (Finset.card_le_card hJI)
      obtain ⟨e, he⟩ := hne
      obtain ⟨heJ, heI⟩ := Finset.mem_sdiff.mp he
      exact ⟨e, heJ, heI, by rw [Finset.card_insert_of_notMem heI]; omega⟩)
    (fun _ _ => Set.subset_univ _)).matroid

@[simp] theorem uniformMatroid_ground (E : Type*) (k : ℕ) :
    (uniformMatroid E k).E = Set.univ := by
  classical
  unfold uniformMatroid
  rw [IndepMatroid.matroid_E, IndepMatroid.ofFinset_E]

@[simp] theorem uniformMatroid_indep_finset_iff {E : Type*} {k : ℕ} {I : Finset E} :
    (uniformMatroid E k).Indep (I : Set E) ↔ I.card ≤ k := by
  classical
  unfold uniformMatroid
  rw [IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]

/-- **Multiple-choice (`k`-uniform) prophet inequality**: for any capacity `k : ℕ`, independent
nonnegative weights `μ : E → PMF ℝ≥0` with finite expected top-`k` sum, and any arrival order `σ`,
the online threshold algorithm always selects at most `k` elements and achieves expected total
weight at least half the expected maximum sum of at most `k` elements. -/
theorem expectedOpt_uniformMatroid_le_two_mul {E : Type*} [Fintype E] [DecidableEq E]
    (k : ℕ) (μ : E → PMF ℝ≥0) (σ : Fin (Fintype.card E) ≃ E)
    (hOpt : expectedOpt (uniformMatroid E k) μ ≠ ⊤) :
    (∑' w : E → ℝ≥0, piFintype μ w *
      (((Finset.univ.filter fun I : Finset E => I.card ≤ k).sup fun I => ∑ e ∈ I, w e : ℝ≥0) :
        ℝ≥0∞)) ≤
      2 * expectedOnlineWeight (uniformMatroid E k)
        (balancedThreshold (uniformMatroid E k) μ) μ σ ∧
    ∀ w : E → ℝ≥0,
      (onlineThresholdRun (uniformMatroid E k)
        (balancedThreshold (uniformMatroid E k) μ) w (arrivalList σ)).card ≤ k := by
  refine ⟨?_, fun w =>
    uniformMatroid_indep_finset_iff.mp (onlineThresholdRun_indep (uniformMatroid E k) _ w _)⟩
  have h := expectedOpt_le_two_mul_expectedOnlineWeight (uniformMatroid E k) μ σ hOpt
  simpa [expectedOpt, optWeight, uniformMatroid_indep_finset_iff] using h

/-- On the rank-1 uniform matroid, `optWeight` equals `Prophet.listMax` of the weights in any
arrival order `σ`. -/
private theorem optWeight_uniformMatroid_one {E : Type*} [Fintype E] (w : E → ℝ≥0)
    (σ : Fin (Fintype.card E) ≃ E) :
    optWeight (uniformMatroid E 1) w = Prophet.listMax (List.ofFn (w ∘ σ)) := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun I hI => ?_
    have hcard : I.card ≤ 1 := uniformMatroid_indep_finset_iff.mp (Finset.mem_filter.mp hI).2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
      exact zero_le
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton]
      exact (Prophet.listMax_le_iff _ _).mp le_rfl (w e)
        (List.mem_ofFn.mpr ⟨σ.symm e, by simp⟩)
  · rw [Prophet.listMax_le_iff]
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    have h1 : (uniformMatroid E 1).Indep (({σ i} : Finset E) : Set E) :=
      uniformMatroid_indep_finset_iff.mpr (by simp)
    simpa using sum_le_optWeight (M := uniformMatroid E 1) (w := w) h1

/-- On the rank-1 uniform matroid, `expectedOpt` equals `Prophet.expectedMax` in any arrival order
`σ`. -/
theorem expectedOpt_uniformMatroid_one {E : Type*} [Fintype E] (μ : E → PMF ℝ≥0)
    (σ : Fin (Fintype.card E) ≃ E) :
    expectedOpt (uniformMatroid E 1) μ = Prophet.expectedMax (List.ofFn (μ ∘ σ)) := by
  rw [expectedOpt, piFintype_eq_map_piFin μ σ, tsum_map_mul, Prophet.expectedMax,
    Prophet.tsum_jointLaw_ofFn_mul]
  refine tsum_congr fun v => ?_
  congr 2
  have hfn : (fun x => v (σ.symm x)) ∘ σ = v := by funext i; simp
  rw [optWeight_uniformMatroid_one _ σ, hfn]

/-- On the rank-1 uniform matroid, contracting any singleton leaves residual optimum `0`. -/
private theorem residualOpt_uniformMatroid_one_singleton {E : Type*} [Fintype E]
    (e : E) (w : E → ℝ≥0) :
    residualOpt (uniformMatroid E 1) {e} w = 0 := by
  classical
  have hsing : (uniformMatroid E 1).Indep (({e} : Finset E) : Set E) :=
    uniformMatroid_indep_finset_iff.mpr (by simp)
  rw [residualOpt, ← nonpos_iff_eq_zero]
  refine Finset.sup_le fun I hI => ?_
  have hI' := (hsing.contract_indep_iff).mp (Finset.mem_filter.mp hI).2
  have heI : e ∉ I := Set.disjoint_left.mp hI'.1.symm (by simp)
  have hcard : (insert e I).card ≤ 1 := by
    have : (uniformMatroid E 1).Indep ((insert e I : Finset E) : Set E) := by
      have hset : ((insert e I : Finset E) : Set E) = (I : Set E) ∪ ({e} : Set E) := by
        ext z; simp
      rw [hset]
      simpa only [Finset.coe_singleton] using hI'.2
    exact uniformMatroid_indep_finset_iff.mp this
  rw [Finset.card_insert_of_notMem heI] at hcard
  have hI0 : I = ∅ := Finset.card_eq_zero.mp (by omega)
  simp [hI0]

/-- On the rank-1 uniform matroid, the balanced threshold at `∅` is `expectedMax / 2`. -/
private theorem balancedThreshold_uniformMatroid_one_empty {E : Type*} [Fintype E] [DecidableEq E]
    (μ : E → PMF ℝ≥0) (σ : Fin (Fintype.card E) ≃ E) (e : E) :
    balancedThreshold (uniformMatroid E 1) μ ∅ e =
      (Prophet.expectedMax (List.ofFn (μ ∘ σ)) / 2).toNNReal := by
  rw [balancedThreshold, expectedResidualOpt_empty, Finset.insert_empty,
    expectedOpt_uniformMatroid_one μ σ]
  have h0 : expectedResidualOpt (uniformMatroid E 1) μ {e} = 0 := by
    simp [expectedResidualOpt, residualOpt_uniformMatroid_one_singleton]
  rw [h0, tsub_zero]

private theorem sum_onlineThresholdRun_uniformMatroid_one {E : Type*} [DecidableEq E]
    (t : ℝ≥0) (τ : Finset E → E → ℝ≥0) (hτ0 : ∀ e, τ ∅ e = t) (w : E → ℝ≥0) :
    ∀ (L : List E) (past : List ℝ≥0),
      ∑ e ∈ onlineThresholdRun (uniformMatroid E 1) τ w L, (w e : ℝ≥0∞) =
        payoff (Prophet.thresholdRule t) Prophet.reward past (L.map w)
  | [], _ => by simp [onlineThresholdRun, payoff_nil]
  | e :: rest, past => by
    classical
    rw [onlineThresholdRun, List.foldl_cons, List.map_cons, payoff_cons]
    have hnl : (uniformMatroid E 1).IsNonloop e := by
      rw [← Matroid.indep_singleton, ← Finset.coe_singleton, uniformMatroid_indep_finset_iff]
      simp
    have hstep : onlineThresholdStep (uniformMatroid E 1) τ w ∅ e =
        if t ≤ w e then {e} else ∅ := by
      simp [onlineThresholdStep, hτ0 e, hnl]
    rw [hstep]
    by_cases htw : t ≤ w e
    · have hrule : Prophet.thresholdRule t (w e :: past) = true := by
        simp [Prophet.thresholdRule, Prophet.acceptRule, htw]
      simp only [htw, ↓reduceIte, hrule, Prophet.reward]
      have hstay : ∀ (M' : List E), M'.foldl (onlineThresholdStep (uniformMatroid E 1) τ w) {e} =
          {e} := by
        intro M'
        induction M' with
        | nil => rfl
        | cons x xs ih =>
          rw [List.foldl_cons]
          have hno : onlineThresholdStep (uniformMatroid E 1) τ w {e} x = {e} := by
            simp only [onlineThresholdStep, uniformMatroid_indep_finset_iff]
            by_cases hxe : x = e
            · subst hxe; simp
            · have h2 : ¬ (insert x ({e} : Finset E)).card ≤ 1 := by
                rw [Finset.card_insert_of_notMem (by simp [hxe]), Finset.card_singleton]
                omega
              simp [h2]
          rw [hno]
          exact ih
      rw [hstay rest, Finset.sum_singleton]
    · have hrule : Prophet.thresholdRule t (w e :: past) = false := by
        simp [Prophet.thresholdRule, Prophet.acceptRule, htw]
      simp only [htw, ↓reduceIte, hrule, Bool.false_eq_true]
      exact sum_onlineThresholdRun_uniformMatroid_one t τ hτ0 w rest (w e :: past)

/-- **Rank-1 specialization**: on `uniformMatroid E 1`, the expected weight collected by the
Kleinberg–Weinberg balanced-threshold algorithm equals `Prophet.expectedReward` of the single-item
half-expectation threshold rule `Prophet.thresholdRule (E[max] / 2)` for every arrival order `σ`.
Combined with `expectedOpt_uniformMatroid_one` and `expectedOpt_le_two_mul_expectedOnlineWeight`,
this recovers the `1/2` single-item prophet inequality. -/
theorem expectedOnlineWeight_uniformMatroid_one {E : Type*} [Fintype E] [DecidableEq E]
    (μ : E → PMF ℝ≥0) (σ : Fin (Fintype.card E) ≃ E) :
    expectedOnlineWeight (uniformMatroid E 1) (balancedThreshold (uniformMatroid E 1) μ) μ σ =
      Prophet.expectedReward
        (Prophet.thresholdRule (Prophet.expectedMax (List.ofFn (μ ∘ σ)) / 2).toNNReal)
        (List.ofFn (μ ∘ σ)) := by
  rw [expectedOnlineWeight, piFintype_eq_map_piFin μ σ, tsum_map_mul, Prophet.expectedReward,
    Prophet.tsum_jointLaw_ofFn_mul]
  refine tsum_congr fun v => ?_
  congr 1
  rw [sum_onlineThresholdRun_uniformMatroid_one
    (Prophet.expectedMax (List.ofFn (μ ∘ σ)) / 2).toNNReal
    (balancedThreshold (uniformMatroid E 1) μ)
    (balancedThreshold_uniformMatroid_one_empty μ σ) _ (arrivalList σ) []]
  have hmap : (arrivalList σ).map (fun x => v (σ.symm x)) = List.ofFn v := by
    simp [arrivalList, List.map_map, Function.comp_def, List.ofFn_eq_map]
  rw [hmap]

end UniformCorollaries

end Cslib.Probability.OptimalStopping.MatroidProphet
