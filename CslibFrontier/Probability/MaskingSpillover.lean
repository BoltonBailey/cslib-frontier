/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MaskingWholeTrace

/-!
# Masked Gaussian traces with spill-over between consecutive blocks

`Cslib.Probability.pairwiseClose_pi_gaussianMixture_wholeTrace` bounds `q` masked Gaussian traces
whose randomness is drawn afresh and independently for every trace. Here consecutive traces share
randomness: trace `j` also shows a **spill-over** from block `j - 1` (the state block `j - 1` left
in the registers, or samples straddling the two blocks' cycles that sum both blocks' leakage).

**Setting.** Block `j` of `q` draws its randomness `w j` from `μ` on a finite set, independently
across blocks, and sample `k` of trace `j` is
`g j (w j) k + h (j - 1) (w (j - 1)) k` plus Gaussian noise of variance `V`, independent across
samples and traces (`Cslib.Probability.spillRecord`). The block indices are taken in `Fin q`
(cyclically, so trace `0` receives the spill-over of block `q - 1`); a record without
wrap-around is the case `h (q - 1) = 0`. Consecutive traces are then not independent.

**The bound** (`Cslib.Probability.pairwiseClose_spillRecord_wholeTrace`). If the mean of every
trace is the same for all secrets and every block's own leakage `g j w` and spill-over `h j w`
stay within `R` of their means jointly (`‖g j w - ḡ j‖² + ‖h j w - h̄ j‖² ≤ R²`), the records
with noise variance `v + v`, `σsq ≤ v`, are `(q c + log (1 / δ), δ)`-pairwise close with
`c = wholeTraceCost R σsq`, about `(R² / σsq)²` per block: the cost grows linearly in `q`, as for
independent traces, and not like the cost of one trace of radius `√q R`, which is about
`q² (R² / σsq)²` and grows super-exponentially in `q`.

**The proof gives the attacker more.** Split the noise of trace `j` as `z₁ j + z₂ (j - 1)` with
`z₁`, `z₂` independent of variance `v` (`Cslib.Probability.map_spillNoise`). The record is the
image, under a fixed linear map, of the augmented record whose block `j` is
`(g j (w j) + z₁ j, h j (w j) + z₂ j)`: a Gaussian mixture over `w j` alone, so the augmented
blocks are independent (`Cslib.Probability.spillRecord_eq_map`). The independent-trace bound
applies to them, and post-processing preserves pairwise closeness
(`Cslib.Privacy.PairwiseClose.map`). Only the means of whole traces need to be
secret-independent: the split of a trace's mean between `g` and `h` may depend on the secret,
since moving a constant between `g j` and `h (j - 1)` changes neither the record nor the
deviations. Halving the noise costs a factor of about `4` against independent traces of variance
`v + v`.

The bound needs the spill-over to be **additive**. A sample whose leakage couples the two blocks
non-additively (for example the Hamming distance of a register's values across the boundary,
a product of the two blocks' bits in `±1` form) is not covered.

A motivating case is a masked block cipher run on many blocks with fresh mask randomness per
block, whose first cycles in block `j` still show block `j - 1`'s last-round state shares.

The statements and proofs are ours.

## Main definitions

* `Cslib.Probability.spillRecord`: the law of `q` traces with spill-over.

## Main results

* `Cslib.Probability.spillRecord_eq_map`: the record as the image of independent augmented blocks.
* `Cslib.Probability.pairwiseClose_spillRecord_wholeTrace`: `q` traces with spill-over are
  pairwise close with the whole-trace cost per block.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal

/-! ### Reindexing and splitting product measures -/

section Pi

/-- A product of identical measures is invariant under reindexing its coordinates. -/
private theorem map_comp_equiv_pi {ι ι' X : Type*} [Fintype ι] [Fintype ι'] [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] (e : ι' ≃ ι) :
    (Measure.pi fun _ : ι => ν).map (fun x => x ∘ e) = Measure.pi fun _ : ι' => ν := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (f := fun x : ι → X => x ∘ e)
    (measurable_pi_iff.2 fun i => measurable_pi_apply (e i)) (MeasurableSet.univ_pi hs)]
  have : (fun x : ι → X => x ∘ e) ⁻¹' Set.univ.pi s = Set.univ.pi fun i => s (e.symm i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    exact ⟨fun h i => by simpa using h (e.symm i), fun h i => by simpa using h (e i)⟩
  rw [this, Measure.pi_pi]
  exact e.symm.prod_comp fun i => ν (s i)

/-- A product of identical measures on `Fin (d + d)` splits into its two halves. -/
private theorem map_halves_pi {X : Type*} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (d : ℕ) :
    (Measure.pi fun _ : Fin (d + d) => ν).map
        (fun x => (fun k => x (Fin.castAdd d k), fun k => x (Fin.natAdd d k))) =
      (Measure.pi fun _ : Fin d => ν).prod (Measure.pi fun _ : Fin d => ν) := by
  have h := (measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ν)).map_eq
  rw [← map_comp_equiv_pi ν (finSumFinEquiv : Fin d ⊕ Fin d ≃ Fin (d + d)),
    Measure.map_map (g := ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin d ⊕ Fin d => X))
      (f := fun x : Fin (d + d) → X => x ∘ ⇑finSumFinEquiv) (MeasurableEquiv.measurable _)
      (measurable_pi_iff.2 fun i => measurable_pi_apply _)] at h
  refine Eq.trans ?_ h
  congr 1

end Pi

/-! ### Mixtures as images of randomness and noise -/

section Mixture

variable {W : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] {d : ℕ}

/-- A finite Gaussian mixture is the law of `c w + z` for independent `w ~ ρ` and centred
Gaussian noise `z`. -/
private theorem gaussianMixture_eq_map (ρ : Measure W) (c : W → Fin d → ℝ)
    (v : ℝ≥0) :
    gaussianMixture ρ c v =
      (ρ.prod (Measure.pi fun _ : Fin d => gaussianReal 0 v)).map fun p => c p.1 + p.2 := by
  have hF : Measurable fun p : W × (Fin d → ℝ) => c p.1 + p.2 :=
    ((measurable_of_countable c).comp measurable_fst).add measurable_snd
  ext A hA
  rw [gaussianMixture_eq_sum, Measure.map_apply hF hA, Measure.prod_apply (hF hA),
    lintegral_fintype]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_comm]
  congr 1
  have hmap : (Measure.pi fun _ : Fin d => gaussianReal 0 v).map (fun x k => c w k + x k) =
      Measure.pi fun k => gaussianReal (c w k) v := by
    refine (Measure.pi_map_pi (f := fun k (x : ℝ) => c w k + x)
      fun _ => (measurable_const_add _).aemeasurable).trans ?_
    simp only [gaussianReal_map_const_add, zero_add]
  rw [← hmap, Measure.map_apply (by fun_prop) hA]
  rfl

/-- `q` independent Gaussian mixtures are the law of `j ↦ c j (w j) + z j` for independent
`w j ~ ρ` and centred Gaussian noise `z`. -/
private theorem pi_gaussianMixture_eq_map (ρ : Measure W) [IsProbabilityMeasure ρ] {q : ℕ}
    (c : Fin q → W → Fin d → ℝ) (v : ℝ≥0) :
    Measure.pi (fun j => gaussianMixture ρ (c j) v) =
      ((Measure.pi fun _ : Fin q => ρ).prod
        (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin d => gaussianReal 0 v)).map
          fun p j => c j (p.1 j) + p.2 j := by
  have hF (j : Fin q) : Measurable fun p : W × (Fin d → ℝ) => c j p.1 + p.2 :=
    ((measurable_of_countable (c j)).comp measurable_fst).add measurable_snd
  simp only [gaussianMixture_eq_map]
  rw [← Measure.pi_map_pi (f := fun j (p : W × (Fin d → ℝ)) => c j p.1 + p.2)
      fun j => (hF j).aemeasurable,
    ← (measurePreserving_arrowProdEquivProdArrow W (Fin d → ℝ) (Fin q) (fun _ => ρ)
      (fun _ => Measure.pi fun _ : Fin d => gaussianReal 0 v)).symm.map_eq,
    Measure.map_map (g := fun x : Fin q → W × (Fin d → ℝ) => fun j => c j (x j).1 + (x j).2)
      (measurable_pi_iff.2 fun j => (hF j).comp (measurable_pi_apply j))
      (MeasurableEquiv.measurable _)]
  rfl

end Mixture

/-! ### Records with spill-over -/

section Spill

variable {W : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] {d q : ℕ}
  [NeZero q]

/-- **The law of `q` traces with spill-over.** Block `j` draws `w j ~ μ` independently, and
sample `k` of trace `j` is `g j (w j) k + h (j - 1) (w (j - 1)) k` (indices in `Fin q`) plus
independent centred Gaussian noise of variance `V`. -/
@[expose] noncomputable def spillRecord (μ : Measure W) (g h : Fin q → W → Fin d → ℝ)
    (V : ℝ≥0) : Measure (Fin q → Fin d → ℝ) :=
  ((Measure.pi fun _ : Fin q => μ).prod
    (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin d => gaussianReal 0 V)).map
      fun p j k => g j (p.1 j) k + h (j - 1) (p.1 (j - 1)) k + p.2 j k

/-- **Splitting the noise.** For independent centred Gaussian noise `z` of variance `v` on
`q` blocks of `d + d` samples, `z j (first half) + z (j - 1) (second half)` is independent
centred Gaussian noise of variance `v + v` on `q` blocks of `d` samples. -/
theorem map_spillNoise (v : ℝ≥0) :
    (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin (d + d) => gaussianReal 0 v).map
        (fun z j k => z j (Fin.castAdd d k) + z (j - 1) (Fin.natAdd d k)) =
      Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin d => gaussianReal 0 (v + v) := by
  set ν := Measure.pi fun _ : Fin d => gaussianReal 0 v
  set e : Fin q ≃ Fin q := Equiv.subRight 1
  have hsplit : (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin (d + d) => gaussianReal 0 v).map
      (fun z j => ((fun k => z j (Fin.castAdd d k)), fun k => z j (Fin.natAdd d k))) =
      Measure.pi fun _ : Fin q => ν.prod ν := by
    have : ∀ _ : Fin q, SigmaFinite ((Measure.pi fun _ : Fin (d + d) => gaussianReal 0 v).map
        (fun x => (fun k => x (Fin.castAdd d k), fun k => x (Fin.natAdd d k)))) := fun _ => by
      rw [map_halves_pi]
      infer_instance
    refine (Measure.pi_map_pi (f := fun (_ : Fin q) (x : Fin (d + d) → ℝ) =>
      ((fun k => x (Fin.castAdd d k)), fun k => x (Fin.natAdd d k))) fun _ => by fun_prop).trans ?_
    simp only [map_halves_pi, ν]
  have hprod := (measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) (Fin d → ℝ) (Fin q)
    (fun _ => ν) (fun _ => ν)).map_eq
  have hshift : ((Measure.pi fun _ : Fin q => ν).prod (Measure.pi fun _ : Fin q => ν)).map
      (Prod.map id fun b => b ∘ e) =
      (Measure.pi fun _ : Fin q => ν).prod (Measure.pi fun _ : Fin q => ν) := by
    rw [← Measure.map_prod_map (f := id) (g := fun b : Fin q → Fin d → ℝ => b ∘ e) _ _
      measurable_id (measurable_pi_iff.2 fun i => measurable_pi_apply (e i)), Measure.map_id,
      map_comp_equiv_pi ν e]
  have hback := (measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) (Fin d → ℝ) (Fin q)
    (fun _ => ν) (fun _ => ν)).symm.map_eq
  have hadd : (Measure.pi fun _ : Fin q => ν.prod ν).map (fun x j => (x j).1 + (x j).2) =
      Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin d => gaussianReal 0 (v + v) := by
    refine (Measure.pi_map_pi (f := fun _ (x : (Fin d → ℝ) × (Fin d → ℝ)) => x.1 + x.2)
      fun _ => by fun_prop).trans ?_
    simp only [ν, map_add_prod_pi_gaussianReal, add_zero]
  rw [← hadd, ← hback, ← hshift, ← hprod, ← hsplit, Measure.map_map, Measure.map_map,
    Measure.map_map, Measure.map_map]
  · rfl
  all_goals first
    | exact MeasurableEquiv.measurable _
    | fun_prop

/-- **The record as the image of independent augmented blocks.** With noise of variance `v + v`,
the record with spill-over is the image, under the fixed linear map
`x ↦ (j ↦ x j (first half) + x (j - 1) (second half))`, of `q` independent Gaussian mixtures of
variance `v` whose block `j` has the centre `(g j w, h j w)` (`Fin.append`). -/
theorem spillRecord_eq_map (μ : Measure W) [IsProbabilityMeasure μ] (g h : Fin q → W → Fin d → ℝ)
    (v : ℝ≥0) :
    spillRecord μ g h (v + v) =
      (Measure.pi fun j => gaussianMixture μ (fun w => Fin.append (g j w) (h j w)) v).map
        fun x j k => x j (Fin.castAdd d k) + x (j - 1) (Fin.natAdd d k) := by
  have hW : Measurable fun w : Fin q → W => fun j k =>
      g j (w j) k + h (j - 1) (w (j - 1)) k := measurable_of_countable _
  have hS : Measurable fun z : Fin q → Fin (d + d) → ℝ => fun j k =>
      z j (Fin.castAdd d k) + z (j - 1) (Fin.natAdd d k) := by fun_prop
  have hA : Measurable fun p : (Fin q → W) × (Fin q → Fin (d + d) → ℝ) =>
      fun j => Fin.append (g j (p.1 j)) (h j (p.1 j)) + p.2 j :=
    measurable_pi_iff.2 fun j => ((measurable_of_countable
      (fun w : W => Fin.append (g j w) (h j w))).comp
        ((measurable_pi_apply j).comp measurable_fst)).add
          ((measurable_pi_apply j).comp measurable_snd)
  have hF : Measurable fun p : (Fin q → W) × (Fin q → Fin d → ℝ) =>
      fun j k => g j (p.1 j) k + h (j - 1) (p.1 (j - 1)) k + p.2 j k :=
    (hW.comp measurable_fst).add measurable_snd
  have hprod := Measure.map_prod_map (Measure.pi fun _ : Fin q => μ)
    (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin (d + d) => gaussianReal 0 v)
    measurable_id hS
  rw [Measure.map_id] at hprod
  rw [pi_gaussianMixture_eq_map, Measure.map_map hS hA, spillRecord, ← map_spillNoise, hprod,
    Measure.map_map hF (measurable_id.prodMap hS)]
  congr 1
  funext p
  funext j k
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, Pi.add_apply,
    Fin.append_left, Fin.append_right]
  ring

/-- **Masked Gaussian traces with spill-over are pairwise close (Rényi order 2).** Under secret
`s`, block `j` of `q` draws its randomness from `μ s` on a finite set, independently across
blocks, and trace `j` is `g s j (w j) + h s (j - 1) (w (j - 1))` plus Gaussian noise of variance
`v + v`, `σsq ≤ v`, independent across samples and traces (`spillRecord`). If the mean of every
trace is the same for all secrets and every block's own leakage and spill-over are jointly within
`R` of their means, then for every `0 < δ` the records are
`(q c + log (1 / δ), δ)`-pairwise close with `c = wholeTraceCost R σsq`: the cost of independent
traces per block. -/
theorem pairwiseClose_spillRecord_wholeTrace {S : Type*} (μ : S → Measure W)
    [∀ s, IsProbabilityMeasure (μ s)] (g h : S → Fin q → W → Fin d → ℝ)
    {m : Fin q → Fin d → ℝ} {R σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hm : ∀ s j, mixMean (fun x => (μ s).real {x}) (g s j) +
      mixMean (fun x => (μ s).real {x}) (h s (j - 1)) = m j)
    (hR : ∀ s j w, ∑ k, (g s j w k - mixMean (fun x => (μ s).real {x}) (g s j) k) ^ 2 +
      ∑ k, (h s j w k - mixMean (fun x => (μ s).real {x}) (h s j) k) ^ 2 ≤ R ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s => spillRecord (μ s) (g s) (h s) (v + v))
      (q * wholeTraceCost R σsq + log (1 / δ)) (ENNReal.ofReal δ) := by
  have h1 (s : S) : ∑ x, (μ s).real {x} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  -- Move the mean of every block's own leakage into the spill-over of the previous block.
  set g' : S → Fin q → W → Fin d → ℝ :=
    fun s j w => g s j w - mixMean (fun x => (μ s).real {x}) (g s j) with hg'
  set h' : S → Fin q → W → Fin d → ℝ :=
    fun s j w => h s j w + mixMean (fun x => (μ s).real {x}) (g s (j + 1)) with hh'
  have hrec (s : S) : spillRecord (μ s) (g s) (h s) (v + v) =
      spillRecord (μ s) (g' s) (h' s) (v + v) := by
    simp only [spillRecord]
    congr 1
    funext p j k
    simp only [hg', hh', Pi.add_apply, Pi.sub_apply, sub_add_cancel]
    ring
  have hmean' (s : S) (j : Fin q) : mixMean (fun x => (μ s).real {x})
      (fun w => Fin.append (g' s j w) (h' s j w)) = Fin.append 0 (m (j + 1)) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [mixMean, Fin.append_left, Pi.zero_apply, hg', Pi.sub_apply, mul_sub,
        sum_sub_distrib, ← sum_mul, h1, one_mul, sub_self]
    · have := congrFun (hm s (j + 1)) i
      simp only [add_sub_cancel_right, Pi.add_apply, mixMean] at this
      simp only [mixMean, Fin.append_right, hh', Pi.add_apply, mul_add, sum_add_distrib,
        ← sum_mul, h1, one_mul]
      linarith
  simp only [hrec, spillRecord_eq_map]
  refine Cslib.Privacy.PairwiseClose.map ?_ (by fun_prop)
  refine pairwiseClose_pi_gaussianMixture_wholeTrace μ
    (fun s j w => Fin.append (g' s j w) (h' s j w)) (m := fun j => Fin.append 0 (m (j + 1)))
    hσ hv (fun s j => hmean' s j) (fun s j w => ?_) hδ
  have hm1 := congrFun (hm s (j + 1))
  simp only [add_sub_cancel_right, Pi.add_apply] at hm1
  calc ∑ k, (Fin.append (g' s j w) (h' s j w) k - Fin.append 0 (m (j + 1)) k) ^ 2
      = ∑ k, (g s j w k - mixMean (fun x => (μ s).real {x}) (g s j) k) ^ 2 +
          ∑ k, (h s j w k - mixMean (fun x => (μ s).real {x}) (h s j) k) ^ 2 := by
        rw [Fin.sum_univ_add]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_)
          (Finset.sum_congr rfl fun k _ => ?_)
        · simp [hg']
        · simp only [Fin.append_right, hh', Pi.add_apply, ← hm1 k]
          ring
    _ ≤ R ^ 2 := hR s j w

end Spill

/-! ### A witness: a masked bit whose second share spills into the next trace -/

/-- The uniform law of a mask bit. -/
private noncomputable def maskLaw : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance : IsProbabilityMeasure maskLaw :=
  ⟨by simp [maskLaw, ← two_mul, ENNReal.mul_inv_cancel]⟩

private theorem maskLaw_real (r : Bool) : maskLaw.real {r} = 1 / 2 := by
  cases r <;> simp [maskLaw, measureReal_def, ENNReal.toReal_inv]

/-- The indicator of a bit. -/
private def ind (b : Bool) : ℝ := if b then 1 else 0

/-- Block `j` leaks both shares `r` and `x xor r` of the secret bit `x` in its own trace and the
second share again in the first sample of the next trace. -/
private def bitOwn (x : Bool) (_ : Fin 100) (r : Bool) : Fin 2 → ℝ :=
  ![ind r, ind (xor x r)]

private def bitSpill (x : Bool) (_ : Fin 100) (r : Bool) : Fin 2 → ℝ :=
  ![ind (xor x r), 0]

/-- A concrete, assumption-free witness: `100` traces of a masked bit with spill-over, noise
variance `2` and `δ = 1 / 2`. The hypotheses of `pairwiseClose_spillRecord_wholeTrace` are
satisfiable with `R = 1`. -/
private example :
    Cslib.Privacy.PairwiseClose
      (fun x => spillRecord maskLaw (bitOwn x) (bitSpill x) (1 + 1))
      ((100 : ℕ) * wholeTraceCost 1 1 + log (1 / (1 / 2))) (ENNReal.ofReal (1 / 2)) := by
  refine pairwiseClose_spillRecord_wholeTrace (fun _ => maskLaw) bitOwn bitSpill
    (m := fun _ => ![1, 1 / 2]) one_pos le_rfl (fun x j => ?_) (fun x j r => ?_) (by norm_num)
  · funext k
    fin_cases k <;> cases x <;>
      simp [mixMean, maskLaw_real, bitOwn, bitSpill, ind] <;> norm_num
  · cases x <;> cases r <;>
      simp [mixMean, maskLaw_real, bitOwn, bitSpill, ind, Fin.sum_univ_two] <;> norm_num

end Cslib.Probability
