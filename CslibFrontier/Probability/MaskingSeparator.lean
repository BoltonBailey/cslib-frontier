/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MaskingSpillover

/-!
# Masked Gaussian traces with spill-over, given separating randomness

`Cslib.Probability.pairwiseClose_spillRecord_wholeTrace` bounds `q` masked Gaussian traces in
which trace `j` adds a spill-over of block `j - 1` to block `j`'s own leakage. Here both parts
may also depend on further randomness `c`, drawn from a law `ν` that is the same for every secret
and independent of the blocks' randomness: for example the inputs of a separator block run
between two independent sessions, which every boundary sample then reads in place of the other
session.

**The record** (`Cslib.Probability.sepJointRecord`, `Cslib.Probability.sepRecord`). Draw `c ~ ν`
on a countable set and, independently, `w j ~ μ` for each of `q` blocks; sample `k` of trace `j`
is `g c j (w j) k + h c (j - 1) (w (j - 1)) k` plus independent centred Gaussian noise of variance
`V`. `sepJointRecord` is the joint law of `c` and the traces; `sepRecord` is the law of the traces
alone, its image under `Prod.snd`. Given `c`, the traces have law
`Cslib.Probability.spillRecord μ (g c) (h c) V`, so the joint record is the `ν`-mixture of these
records paired with `c` (`Cslib.Probability.sepJointRecord_eq_bind`).

**The bound** (`Cslib.Probability.pairwiseClose_sepJointRecord_wholeTrace`). If, for
`ν`-almost every `c`, the mean over `w` of every trace is the same for all secrets (it may depend
on `c`) and every block's own leakage and spill-over stay jointly within `R` of their means, the
joint records with noise variance `v + v`, `σsq ≤ v`, are
`(q · wholeTraceCost R σsq + log (1 / δ), δ)`-pairwise close: the cost of
`Cslib.Probability.pairwiseClose_spillRecord_wholeTrace`, with no charge for `c`. The joint law
reveals `c`, so the bound holds against distinguishers that see `c` and may branch on it
(`Cslib.Privacy.PairwiseClose.mixture_prodMk`); the bound for the traces alone
(`Cslib.Probability.pairwiseClose_sepRecord_wholeTrace`) follows by post-processing. Neither
bound gains anything from hiding `c`. The hypotheses that `ν` does not depend on the secret and
that `c` is independent of the blocks' randomness are built into the records; the law `μ` of the
blocks' randomness may depend on the secret.

The statements and proofs are ours.

## Main definitions

* `Cslib.Probability.sepJointRecord`: the joint law of the separating randomness and `q` traces
  with spill-over.
* `Cslib.Probability.sepRecord`: the law of the traces alone.

## Main results

* `Cslib.Probability.sepJointRecord_eq_bind`: the joint record is a `ν`-mixture of spill-over
  records paired with `c`.
* `Cslib.Probability.pairwiseClose_sepJointRecord_wholeTrace`: the joint records are pairwise
  close with the whole-trace cost per block.
* `Cslib.Probability.pairwiseClose_sepRecord_wholeTrace`: the same for the traces alone.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal

namespace Cslib.Probability

variable {C W : Type*} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]
  [MeasurableSpace W] [MeasurableSingletonClass W] {d q : ℕ} [NeZero q]

/-- **The joint law of separating randomness and `q` traces with spill-over.** Draw `c ~ ν` and,
independently, `w j ~ μ` for each block `j`; the record is `c` together with the traces, sample
`k` of trace `j` being `g c j (w j) k + h c (j - 1) (w (j - 1)) k` (indices in `Fin q`) plus
independent centred Gaussian noise of variance `V`. -/
@[expose] noncomputable def sepJointRecord (ν : Measure C) (μ : Measure W)
    (g h : C → Fin q → W → Fin d → ℝ) (V : ℝ≥0) : Measure (C × (Fin q → Fin d → ℝ)) :=
  (ν.prod ((Measure.pi fun _ : Fin q => μ).prod
    (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin d => gaussianReal 0 V))).map
      fun ⟨c, w, z⟩ => (c, fun j k => g c j (w j) k + h c (j - 1) (w (j - 1)) k + z j k)

/-- **The law of `q` traces with spill-over and separating randomness**: the traces of
`sepJointRecord`, without `c`. -/
@[expose] noncomputable def sepRecord (ν : Measure C) (μ : Measure W)
    (g h : C → Fin q → W → Fin d → ℝ) (V : ℝ≥0) : Measure (Fin q → Fin d → ℝ) :=
  (sepJointRecord ν μ g h V).map Prod.snd

/-- **Given the separating randomness, a record with spill-over.** The joint record is the
`ν`-mixture over `c` of `spillRecord μ (g c) (h c) V` paired with `c`. -/
theorem sepJointRecord_eq_bind [Finite W] (ν : Measure C) (μ : Measure W)
    (g h : C → Fin q → W → Fin d → ℝ) (V : ℝ≥0) :
    sepJointRecord ν μ g h V =
      ν.bind fun c => (spillRecord μ (g c) (h c) V).map (Prod.mk c) := by
  have hL : Measurable fun x : C × (Fin q → W) => fun j k =>
      g x.1 j (x.2 j) k + h x.1 (j - 1) (x.2 (j - 1)) k := measurable_of_countable _
  have hT : Measurable fun p : C × (Fin q → W) × (Fin q → Fin d → ℝ) =>
      fun j k => g p.1 j (p.2.1 j) k + h p.1 (j - 1) (p.2.1 (j - 1)) k + p.2.2 j k :=
    (hL.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
      (measurable_snd.comp measurable_snd)
  have hF := measurable_fst.prodMk hT
  ext A hA
  rw [sepJointRecord, Measure.map_apply hF hA, Measure.prod_apply (hF hA),
    Measure.bind_apply hA (measurable_of_countable _).aemeasurable]
  refine lintegral_congr fun c => ?_
  have hTc : Measurable fun p : (Fin q → W) × (Fin q → Fin d → ℝ) =>
      fun j k => g c j (p.1 j) k + h c (j - 1) (p.1 (j - 1)) k + p.2 j k :=
    hT.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply measurable_prodMk_left hA, spillRecord,
    Measure.map_apply hTc (measurable_prodMk_left hA)]
  rfl

/-- **Masked Gaussian traces with spill-over are pairwise close even given the separating
randomness.** Under secret `s`, draw `c ~ ν` (the same law for every secret) and, independently,
block `j`'s randomness `w j ~ μ s` on a finite set, independently across blocks; trace `j` is
`g s c j (w j) + h s c (j - 1) (w (j - 1))` plus Gaussian noise of variance `v + v`, `σsq ≤ v`,
independent across samples and traces. If, for `ν`-almost every `c`, the mean over `w` of every
trace is the same for all secrets and every block's own leakage and spill-over are jointly within
`R` of their means, then for every `0 < δ` the joint laws of `c` and the traces
(`sepJointRecord`) are `(q · wholeTraceCost R σsq + log (1 / δ), δ)`-pairwise close. -/
theorem pairwiseClose_sepJointRecord_wholeTrace {S : Type*} [Fintype W] (ν : Measure C)
    [IsProbabilityMeasure ν] (μ : S → Measure W) [∀ s, IsProbabilityMeasure (μ s)]
    (g h : S → C → Fin q → W → Fin d → ℝ)
    {m : C → Fin q → Fin d → ℝ} {R σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hm : ∀ᵐ c ∂ν, ∀ s j, mixMean (fun x => (μ s).real {x}) (g s c j) +
      mixMean (fun x => (μ s).real {x}) (h s c (j - 1)) = m c j)
    (hR : ∀ᵐ c ∂ν, ∀ s j w,
      ∑ k, (g s c j w k - mixMean (fun x => (μ s).real {x}) (g s c j) k) ^ 2 +
        ∑ k, (h s c j w k - mixMean (fun x => (μ s).real {x}) (h s c j) k) ^ 2 ≤ R ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s => sepJointRecord ν (μ s) (g s) (h s) (v + v))
      (q * wholeTraceCost R σsq + log (1 / δ)) (ENNReal.ofReal δ) := by
  simp only [sepJointRecord_eq_bind]
  exact Cslib.Privacy.PairwiseClose.mixture_prodMk measure_univ.le
    (fun _ => (measurable_of_countable _).aemeasurable) <| (hm.and hR).mono fun c hc =>
      pairwiseClose_spillRecord_wholeTrace μ (fun s => g s c) (fun s => h s c) hσ hv hc.1 hc.2 hδ

/-- **Masked Gaussian traces with spill-over and separating randomness are pairwise close.**
Under the hypotheses of `pairwiseClose_sepJointRecord_wholeTrace`, the laws of the traces alone
(`sepRecord`) are `(q · wholeTraceCost R σsq + log (1 / δ), δ)`-pairwise close. -/
theorem pairwiseClose_sepRecord_wholeTrace {S : Type*} [Fintype W] (ν : Measure C)
    [IsProbabilityMeasure ν] (μ : S → Measure W) [∀ s, IsProbabilityMeasure (μ s)]
    (g h : S → C → Fin q → W → Fin d → ℝ)
    {m : C → Fin q → Fin d → ℝ} {R σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hm : ∀ᵐ c ∂ν, ∀ s j, mixMean (fun x => (μ s).real {x}) (g s c j) +
      mixMean (fun x => (μ s).real {x}) (h s c (j - 1)) = m c j)
    (hR : ∀ᵐ c ∂ν, ∀ s j w,
      ∑ k, (g s c j w k - mixMean (fun x => (μ s).real {x}) (g s c j) k) ^ 2 +
        ∑ k, (h s c j w k - mixMean (fun x => (μ s).real {x}) (h s c j) k) ^ 2 ≤ R ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    Cslib.Privacy.PairwiseClose (fun s => sepRecord ν (μ s) (g s) (h s) (v + v))
      (q * wholeTraceCost R σsq + log (1 / δ)) (ENNReal.ofReal δ) :=
  (pairwiseClose_sepJointRecord_wholeTrace ν μ g h hσ hv hm hR hδ).map measurable_snd

/-! ### A witness: a masked bit whose spill-over is read together with a separator bit -/

/-- The uniform law of a bit. -/
private noncomputable def coinLaw : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance : IsProbabilityMeasure coinLaw :=
  ⟨by simp [coinLaw, ← two_mul, ENNReal.mul_inv_cancel]⟩

private theorem coinLaw_real (r : Bool) : coinLaw.real {r} = 1 / 2 := by
  cases r <;> simp [coinLaw, measureReal_def, ENNReal.toReal_inv]

/-- The indicator of a bit. -/
private def ind (b : Bool) : ℝ := if b then 1 else 0

/-- Block `j` leaks both shares `r` and `x xor r` of the secret bit `x` in its own trace. -/
private def bitOwn (x : Bool) (_ : Bool) (_ : Fin 100) (r : Bool) : Fin 2 → ℝ :=
  ![ind r, ind (xor x r)]

/-- The next trace sees the second share combined with the separator bit `c`, and `c` itself. -/
private def bitSep (x : Bool) (c : Bool) (_ : Fin 100) (r : Bool) : Fin 2 → ℝ :=
  ![ind (xor c (xor x r)), ind c]

/-- A concrete, assumption-free witness: `100` traces of a masked bit whose spill-over also reads
a uniform separator bit, noise variance `2` and `δ = 1 / 2`. The hypotheses of
`pairwiseClose_sepRecord_wholeTrace` are satisfiable with `R = 1`, and the common mean depends on
the separator bit. -/
private example :
    Cslib.Privacy.PairwiseClose
      (fun x => sepRecord coinLaw coinLaw (bitOwn x) (bitSep x) (1 + 1))
      ((100 : ℕ) * wholeTraceCost 1 1 + log (1 / (1 / 2))) (ENNReal.ofReal (1 / 2)) := by
  refine pairwiseClose_sepRecord_wholeTrace coinLaw (fun _ => coinLaw) bitOwn bitSep
    (m := fun c _ => ![1, 1 / 2 + ind c]) one_pos le_rfl (.of_forall fun c x j => ?_)
    (.of_forall fun c x j r => ?_)
    (by norm_num)
  · funext k
    fin_cases k <;> cases x <;> cases c <;>
      simp [mixMean, coinLaw_real, bitOwn, bitSep, ind] <;> norm_num
  · cases x <;> cases c <;> cases r <;>
      simp [mixMean, coinLaw_real, bitOwn, bitSep, ind, Fin.sum_univ_two] <;> norm_num

end Cslib.Probability
