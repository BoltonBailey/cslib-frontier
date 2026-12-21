/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.MidpointSystem
public import CslibFrontier.Foundations.MeasureTheory.ProbabilityMeasure.RandomImage
import CslibFrontier.Foundations.Data.Fin.AddFlip

/-!
# Linked slice averaging on consistent systems

For two linked settings of a block of extra coordinates, take pointwise midpoints
of the corresponding slices. The resulting distance table preserves the prescribed
linked lengths. Appending the extra block after the retained coordinates lets us fix
the first retained coordinate before or after averaging. Every permutation of the
retained coordinates also lifts to one of the whole grid.

## Main definitions

* `suffixWord` places the extra coordinates after the retained word.
* `suffixMidpointTable` evaluates the midpoint expressions on two slices.
* `linkedSuffixAverage` gives a continuous map of grids for linked slices.

## Main results

* `linkedAverage_mem_midpointSystems` proves that finite mixtures of linked slice
  averages preserve consistency, with no restriction on the weights besides normalization.
* `average_mem_of_ae_suffix` covers the second averaging step. Almost sure agreement
  with the raw midpoint tables already implies almost everywhere measurability.

## References

* [OpenAI2026HamiltonianPermanent], proof of Lemma 6.4, both averaging steps.
-/

public noncomputable section

open Cslib.CAT0 MeasureTheory MeasureTheory.ProbabilityMeasure
  Cslib.ForMathlib.MeasureTheory.ProbabilityMeasure
open Cslib.ForMathlib.Fin (append_comp_finAddFlip)
open scoped NNReal

namespace Cslib.CAT0.HadamardClass.MidpointGrid

variable {A B : Type*} {M : HadamardClass} {d : A → A → ℝ} {a b : A}

/-- Append the block setting to the retained word, indexed in system dimension `j + n`. -/
@[expose] def suffixWord {n j : ℕ} (x : Fin n → B) (u : Fin j → B) : Fin (j + n) → B :=
  Fin.append x u ∘ Fin.cast (Nat.add_comm j n)

/-- Prefixing the retained word leaves the extra block at the end. -/
theorem suffixWord_cons {n j : ℕ} (z : B) (x : Fin n → B) (u : Fin j → B) :
    suffixWord (Fin.cons z x) u = Fin.cons z (suffixWord x u) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [suffixWord, Fin.append_cons]

private def swapBlocks (j n : ℕ) : Equiv.Perm (Fin (j + n)) :=
  (finCongr (Nat.add_comm j n)).trans finAddFlip

private theorem append_swapBlocks {n j : ℕ} (x : Fin n → B) (u : Fin j → B) :
    Fin.append u x ∘ swapBlocks j n = suffixWord x u := by
  exact congrArg (· ∘ Fin.cast (Nat.add_comm j n)) (append_comp_finAddFlip x u)

/-- The raw table of midpoint slices, including pairs of suffix settings with arbitrary
separation. -/
@[expose] def suffixMidpointTable {j n : ℕ} (u v : Fin j → Option A)
    (t : M.MidpointGrid d a b (j + n)) :
    FreeMagma (Fin n → Option A) → FreeMagma (Fin n → Option A) → ℝ :=
  pullMidpointTable (fun x : Fin n → Option A =>
    FreeMagma.of (suffixWord x u) * .of (suffixWord x v)) t.val

/-- Take pointwise midpoints of two slices at linked settings of the extra coordinates. -/
def linkedSuffixAverage
    {j n : ℕ} (u v : Fin j → Option A) (huv : ∀ i, MidpointLinked a b (u i) (v i)) :
    C(M.MidpointGrid d a b (j + n), M.MidpointGrid d a b n) where
  toFun t := ⟨_, pullMidpointTable_mem_of_linked_slices huv
    (t := (permute (swapBlocks j n) t).val) (permute (swapBlocks j n) t).property⟩
  continuous_toFun := ((continuous_pullMidpointTable (midpointSliceLabels u v)).comp
    (continuous_subtypeVal.comp (permute (swapBlocks j n)).continuous)).subtype_mk _

private theorem table_congr (t : FreeMagma B → FreeMagma B → ℝ)
    (f g : FreeMagma A →ₙ* FreeMagma B) (p q : FreeMagma A)
    (h : ∀ x, f (.of x) = g (.of x)) : t (f p) (f q) = t (g p) (g q) := by
  rw [FreeMagma.hom_ext (f := f) (g := g) (funext h)]

/-- The resulting table evaluates each leaf at the midpoint of its two slice vertices. -/
theorem linkedSuffixAverage_apply
    {j n : ℕ} (u v : Fin j → Option A) (huv : ∀ i, MidpointLinked a b (u i) (v i))
    (t : M.MidpointGrid d a b (j + n)) (p q : FreeMagma (Fin n → Option A)) :
    (linkedSuffixAverage u v huv t).val p q =
      suffixMidpointTable u v t p q := by
  let π := swapBlocks j n
  refine table_congr t.val ((FreeMagma.map (fun y => y ∘ π)).comp
    (FreeMagma.lift (midpointSliceLabels u v (n := n)))) (FreeMagma.lift
    (fun x => FreeMagma.of (suffixWord x u) * .of (suffixWord x v))) p q fun x => ?_
  change FreeMagma.of (Fin.append u x ∘ π) * .of (Fin.append v x ∘ π) = _
  simp [π, append_swapBlocks]

private theorem raw_fixFirst
    {j n : ℕ} (u v : Fin j → Option A) (z : Option A) (t : M.MidpointGrid d a b (j + (n + 1)))
    (p q : FreeMagma (Fin n → Option A)) :
    suffixMidpointTable u v t (FreeMagma.map (Fin.cons z) p) (FreeMagma.map (Fin.cons z) q) =
      suffixMidpointTable u v (fixFirst z t) p q := by
  let label {k : ℕ} (x : Fin k → Option A) :=
    FreeMagma.of (suffixWord x u) * .of (suffixWord x v)
  refine table_congr t.val ((FreeMagma.lift (label (k := n + 1))).comp (FreeMagma.map (Fin.cons z)))
    ((FreeMagma.map (Fin.cons z)).comp (FreeMagma.lift (label (k := n)))) p q fun x => ?_
  change FreeMagma.of (suffixWord (Fin.cons z x) u) * .of (suffixWord (Fin.cons z x) v) = _
  simp [suffixWord_cons, label]

private def extendPerm (j : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (j + n)) :=
  let e := (finCongr (Nat.add_comm j n)).trans (finSumFinEquiv (m := n) (n := j)).symm
  (e.trans (π.sumCongr (Equiv.refl _))).trans e.symm

private theorem suffixWord_permute {n j : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → B)
    (u : Fin j → B) : suffixWord (x ∘ π) u = suffixWord x u ∘ extendPerm j π := by
  funext i
  simp only [suffixWord, Function.comp_apply, extendPerm, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, finCongr_apply, finCongr_symm, Fin.cast_cast, Fin.cast_refl]
  generalize i.cast (Nat.add_comm j n) = k
  refine Fin.addCases (fun p => ?_) (fun q => ?_) k <;> simp

private theorem raw_permute {j n : ℕ} (u v : Fin j → Option A)
    (π : Equiv.Perm (Fin n)) (t : M.MidpointGrid d a b (j + n))
    (p q : FreeMagma (Fin n → Option A)) :
    suffixMidpointTable u v t (FreeMagma.map (fun x => x ∘ π) p)
      (FreeMagma.map (fun x => x ∘ π) q) =
      suffixMidpointTable u v (permute (extendPerm j π) t) p q := by
  let label (x : Fin n → Option A) := FreeMagma.of (suffixWord x u) * .of (suffixWord x v)
  refine table_congr t.val ((FreeMagma.lift label).comp (FreeMagma.map (fun x => x ∘ π)))
    ((FreeMagma.map (fun y => y ∘ extendPerm j π)).comp (FreeMagma.lift label)) p q fun x => ?_
  change FreeMagma.of (suffixWord (x ∘ π) u) * .of (suffixWord (x ∘ π) v) = _
  rw [suffixWord_permute, suffixWord_permute]
  rfl

private theorem aemeasurable_of_ae_suffix [Finite A] {n j : ℕ}
    (u v : Fin j → Option A) {μ : Measure (M.MidpointGrid d a b (j + n))}
    {S : M.MidpointGrid d a b (j + n) → M.MidpointGrid d a b n}
    (hS : ∀ᵐ t ∂μ, (S t).val = suffixMidpointTable u v t) : AEMeasurable S μ := by
  have hc := M.isCompact_midpointTermTables (M.isCompact_midpointPowerTables d a b n)
  apply (MeasurableEmbedding.subtypeVal hc.isClosed.measurableSet).aemeasurable_comp_iff.mp
  have h : Continuous (suffixMidpointTable (M := M) (d := d) (a := a) (b := b) (n := n) u v) :=
    (continuous_pullMidpointTable _).comp continuous_subtypeVal
  exact h.measurable.aemeasurable.congr (Filter.EventuallyEq.symm hS)

/-- A finite mixture of slice maps preserves a consistent system whenever the maps
agree almost surely with the raw midpoint tables. This suffices for almost everywhere
measurability, so no separate measurability assumption is needed. -/
theorem average_mem_of_ae_suffix [Fintype A] {I : Type*} [Fintype I]
    (w : I → ℝ≥0) (hw : ∑ i, w i = 1) {j : ℕ}
    (u v : I → Fin j → Option A) {μ : ∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)}
    (hμ : μ ∈ M.midpointSystems d a b)
    (S : ∀ n, I → M.MidpointGrid d a b (j + n) → M.MidpointGrid d a b n)
    (hS : ∀ n i,
      ∀ᵐ t ∂(μ (j + n) : Measure (M.MidpointGrid d a b (j + n))),
        (S n i t).val = suffixMidpointTable (u i) (v i) t) :
    (fun n => weightedImage w hw (S n) (μ (j + n))) ∈ M.midpointSystems d a b := by
  have hSm (n i) := aemeasurable_of_ae_suffix (u i) (v i) (S := S n i) (hS n i)
  let T (n i) := (hSm n i).mk (S n i)
  have hT (n i) : ∀ᵐ t ∂(μ (j + n) : Measure _),
      (T n i t).val = suffixMidpointTable (u i) (v i) t :=
    ((hSm n i).ae_eq_mk.and (hS n i)).mono fun _ ⟨he, ht⟩ => (congrArg Subtype.val he.symm).trans ht
  have hTm (n i) : Measurable (T n i) := (hSm n i).measurable_mk
  have happly (n) {s} (hs : MeasurableSet s) :
      weightedImage w hw (S n) (μ (j + n)) s = ∑ i, w i * μ (j + n) (T n i ⁻¹' s) :=
    (weightedImage_apply _ _ _ _ (hSm n) hs).trans <| Finset.sum_congr rfl fun i _ =>
      congrArg (w i * ·) (congrArg ENNReal.toNNReal (measure_congr ((hSm n i).ae_eq_mk.preimage s)))
  have hEq {m k₁ k₂ n : ℕ} (f₁ : M.MidpointGrid d a b k₁ → M.MidpointGrid d a b n)
      (g₁ : M.MidpointGrid d a b m → M.MidpointGrid d a b k₁)
      (f₂ : M.MidpointGrid d a b k₂ → M.MidpointGrid d a b n)
      (g₂ : M.MidpointGrid d a b m → M.MidpointGrid d a b k₂) (s : Set (M.MidpointGrid d a b n))
      (he : (fun t => f₁ (g₁ t)) =ᵐ[(μ m : Measure _)] fun t => f₂ (g₂ t)) :
      μ m (g₁ ⁻¹' (f₁ ⁻¹' s)) = μ m (g₂ ⁻¹' (f₂ ⁻¹' s)) :=
    congrArg ENNReal.toNNReal (measure_congr (he.preimage s))
  refine fun n => ⟨fun π => ProbabilityMeasure.eq_of_forall_apply_eq _ _ fun s hs => ?_,
    ProbabilityMeasure.eq_of_forall_apply_eq _ _ fun s hs => ?_⟩
  · rw [ProbabilityMeasure.map_apply _ (permute π).continuous.measurable.aemeasurable hs,
      happly n ((permute π).continuous.measurable hs), happly n hs]
    refine Finset.sum_congr rfl fun i _ => congrArg (w i * ·) ?_
    let ρ := permute (M := M) (d := d) (a := a) (b := b) (extendPerm j π)
    have hinv := (hμ (j + n)).1 (extendPerm j π)
    have hρ : ∀ᵐ t ∂(μ (j + n) : Measure _),
        (T n i (ρ t)).val = suffixMidpointTable (u i) (v i) (ρ t) :=
      ae_of_ae_map ρ.continuous.measurable.aemeasurable <| by
        rw [← ProbabilityMeasure.toMeasure_map, hinv]
        exact hT n i
    rw [hEq (permute π) (T n i) (T n i) ρ s <|
        (hT n i).and hρ |>.mono fun t ⟨ht, htρ⟩ =>
        Subtype.ext <| funext fun p => funext fun q => by
          change (T n i t).val (FreeMagma.map (fun x => x ∘ π) p)
            (FreeMagma.map (fun x => x ∘ π) q) = _
          rw [ht, htρ]
          exact raw_permute (u i) (v i) π t p q,
      ← ProbabilityMeasure.map_apply _ ρ.continuous.measurable.aemeasurable (hTm n i hs), hinv]
  · rw [happly n hs, ← (hμ (j + n)).2, restrictFirst_apply _ _ hs]
    simp_rw [happly _ ((fixFirst _).continuous.measurable hs),
      restrictFirst_apply _ _ (hTm _ _ hs), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => ?_
    rw [mul_left_comm]
    exact congrArg _ <| congrArg _ <| hEq (fixFirst z) (T (n + 1) i) (T n i) (fixFirst z) s <|
      (hT (n + 1) i).and (ae_fixFirst_of_mem hμ (hT n i) z) |>.mono fun t ⟨ht, htz⟩ =>
        Subtype.ext <| funext fun p => funext fun q => by
          change (T (n + 1) i t).val (FreeMagma.map (Fin.cons z) p)
            (FreeMagma.map (Fin.cons z) q) = _
          rw [ht, htz]
          exact raw_fixFirst (u i) (v i) z t p q

/-- A finite random choice of linked slice settings preserves the linked distances,
permutation invariance and consistency under uniform coordinate fixing. -/
theorem linkedAverage_mem_midpointSystems [Fintype A] {I : Type*} [Fintype I]
    (w : I → ℝ≥0) (hw : ∑ i, w i = 1)
    {j : ℕ} (u v : I → Fin j → Option A) (huv : ∀ i k, MidpointLinked a b (u i k) (v i k))
    {μ : ∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)} (hμ : μ ∈ M.midpointSystems d a b) :
    (fun n => randomImage w hw (fun i => linkedSuffixAverage (u i) (v i) (huv i))
      (μ (j + n))) ∈ M.midpointSystems d a b :=
  average_mem_of_ae_suffix w hw u v hμ (fun _ i => linkedSuffixAverage (u i) (v i) (huv i))
    (fun _ i => Filter.Eventually.of_forall fun t =>
      funext fun p => funext (linkedSuffixAverage_apply (u i) (v i) (huv i) t p))

end Cslib.CAT0.HadamardClass.MidpointGrid
