/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.UniformOn
import CslibFrontier.Foundations.MeasureTheory.Function.Round
import CslibFrontier.Foundations.MeasureTheory.Measure.ProdMap
import CslibFrontier.Tactic.LinarithCast

/-!
# Hybrid LWE sample spaces, re-randomization group, and sublattice periodicity

This module formalizes Section 3.1 (Definition 3.1, Lemma 3.2, and the algebraic/distributional
core of Lemma 3.3) of Anthropic, "Public-key encryption from GapSVP within Õ(n), classically: an
adaptive reduction to decision LWE in dimension kn with exponential modulus" (2026; hereafter
"Paper 4").

In the classical reduction from GapSVP to LWE, intermediate hybrid distributions produce samples
`(a₀, …, a_{k-1}, b) ∈ (ℤ_q^n)^k × ℝ/qℤ` (`HybridSample`). Re-randomization acts on the right by
uniform matrices from the block-unitriangular group `BlockUnitri k n q` (`𝒰`, Definition 3.1(c)),
mixing the blocks `a_i` and adding a linear combination to `b`.

## Main definitions

* `Cslib.Crypto.LWE.AdaptiveHybrids.HybridSample`, `RoundedPair`: continuous-last-entry samples in
  `(Fin k × Fin n → ZMod q) × AddCircle q` and rounded samples in `(ι → ZMod q) × ZMod q`.
* `Cslib.Crypto.LWE.AdaptiveHybrids.incl`, `roundModQ`, `roundSample`: canonical inclusion
  `ℤ_q ↪ ℝ/qℤ` and nearest-integer rounding `ℝ/qℤ → ℤ_q`.
* `Cslib.Crypto.LWE.AdaptiveHybrids.BlockUnitri`, `actSample`, `rerand`: the block-unitriangular
  re-randomization group `𝒰`, its right action on samples, and the re-randomization map on sample
  tuples.
* `Cslib.Crypto.LWE.AdaptiveHybrids.widthGaussian`, `uniformSample`, `topHybrid`, `roundedLWE`:
  width-`w` centered real Gaussian `D_w`, the uniform distribution `ℛ_{k+1}`, the top hybrid
  `ℛ_k(Ω)`, and `m`-sample rounded-Gaussian LWE.
* `Cslib.Crypto.LWE.AdaptiveHybrids.SublatticeFamily`, `SublatticeFamily.Valid`,
  `SublatticeFamily.blocks`, `SublatticeFamily.sampleGiven`: sublattice basis families and their
  conditional sample distributions given coordinate values `y`.

## Main results

* `Cslib.Crypto.LWE.AdaptiveHybrids.exists_subgroup_blockUnitri`: `BlockUnitri k n q` is a
  subgroup of `GL ((Fin k × Fin n) ⊕ Unit) (ZMod q)` (Definition 3.1(c)).
* `Cslib.Crypto.LWE.AdaptiveHybrids.roundSample_actSample`: explicit LWE secret formula under
  `actSample` via `-E⁻¹` (Section 1.2).
* `Cslib.Crypto.LWE.AdaptiveHybrids.rerand_one`: for `k = 1`, re-randomization adds `⟨a, v⟩` to
  the last entry with uniform `v` (Section 3.1).
* `Cslib.Crypto.LWE.AdaptiveHybrids.rerand_map_actSample`: shear invariance of re-randomization
  under `BlockUnitri k n q` (Lemma 3.2(a)).
* `Cslib.Crypto.LWE.AdaptiveHybrids.map_roundSample_rerand_topHybrid` and
  `Cslib.Crypto.LWE.AdaptiveHybrids.map_roundSample_rerand_uniformSample`: re-randomizing and
  rounding `m` i.i.d. draws from `topHybrid` yields `roundedLWE`, and from `uniformSample` yields
  the uniform distribution (Lemma 3.2(b)).
* `Cslib.Crypto.LWE.AdaptiveHybrids.SublatticeFamily.Valid.ncard_blocks`: homomorphisms on each
  primitive sublattice extend to `Λ` with equal fiber size (Section 3.1).
* `Cslib.Crypto.LWE.AdaptiveHybrids.bind_sampleGiven_map_actSample`: periodicity under block
  shears `T = 1 + Zᵀ` transfers via an element `E ∈ BlockUnitri k n q` on any measure supported on
  integer non-top coordinates (algebraic/distributional core of Lemma 3.3).

## References

* Anthropic, *Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to
  decision LWE in dimension kn with exponential modulus* (2026,
  `anthropics/formal-math@6bb031d7ecd6f25331359cd20e5d4333f389da9b`), Section 3.1 (Definition 3.1,
  Lemmas 3.2 and 3.3).
-/

public section

namespace Cslib.Crypto.LWE.AdaptiveHybrids

open MeasureTheory ProbabilityTheory Matrix Real
open Cslib.ForMathlib.MeasureTheory (measurable_round)
open scoped ENNReal NNReal

/-- Discrete measurable space on `ZMod q`. -/
scoped instance instDiscreteMeasurableSpaceZMod (q : ℕ) : DiscreteMeasurableSpace (ZMod q) :=
  ⟨fun _ => trivial⟩

private instance instMeasurableSingletonClassMatrix {m n α : Type*} [Finite m] [Finite n]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (Matrix m n α) :=
  inferInstanceAs <| MeasurableSingletonClass (m → n → α)

private instance instDiscreteMeasurableSpaceMatrix {m n α : Type*} [Finite m] [Finite n]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    DiscreteMeasurableSpace (Matrix m n α) := by
  have : Countable (Matrix m n α) := inferInstanceAs <| Countable (m → n → α)
  exact ⟨fun s => (Set.to_countable s).measurableSet⟩

/-! ### Measure-theoretic helpers -/

section MeasureHelpers

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

open Classical in
private theorem uniformOn_singleton_apply [DiscreteMeasurableSpace α]
    {s : Set α} (a : α) : uniformOn s {a} = if a ∈ s then ((s.encard : ℝ≥0∞))⁻¹ else 0 := by
  rw [uniformOn, cond_apply .of_discrete, Measure.count_apply .of_discrete]
  by_cases ha : a ∈ s
  · simp [ha]
  · simp [ha, Set.inter_singleton_eq_empty.2 ha]

/-- Pushing forward a finite uniform measure along a bijection on its support. -/
private theorem uniformOn_map_bijOn [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    {s : Set α} {t : Set β} {f : α → β} (hf : Set.BijOn f s t) :
    (uniformOn s).map f = uniformOn t := by
  refine Measure.ext fun A _ => ?_
  have himg : f '' (s ∩ f ⁻¹' A) = t ∩ A := by rw [Set.image_inter_preimage, hf.image_eq]
  rw [Measure.map_apply .of_discrete .of_discrete, uniformOn, uniformOn,
    cond_apply .of_discrete, cond_apply .of_discrete,
    Measure.count_apply .of_discrete, Measure.count_apply .of_discrete,
    Measure.count_apply .of_discrete, Measure.count_apply .of_discrete,
    ← himg, ← hf.image_eq, hf.2.1.encard_image, (hf.2.1.mono Set.inter_subset_left).encard_image]

/-- Product of two uniform measures on finite sets is uniform on the product set. -/
private theorem uniformOn_prod [Countable α] [Countable β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    {s : Set α} {t : Set β} (hs : s.Finite) (ht : t.Finite) :
    (uniformOn s).prod (uniformOn t) = uniformOn (s ×ˢ t) := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ => ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton,
    uniformOn_singleton_apply, uniformOn_singleton_apply, uniformOn_singleton_apply,
    Set.mem_prod, Set.encard_prod, ENat.toENNReal_mul]
  have hs' : (s.encard : ℝ≥0∞) ≠ ⊤ := by simpa [ENat.toENNReal_eq_top] using hs.encard_lt_top.ne
  have ht' : (t.encard : ℝ≥0∞) ≠ ⊤ := by simpa [ENat.toENNReal_eq_top] using ht.encard_lt_top.ne
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;>
    simp [ha, hb, ENNReal.mul_inv (Or.inr ht') (Or.inl hs')]

/-- Almost every point under `uniformOn s` lies in `s` when `s` is finite. -/
private theorem ae_mem_uniformOn [DiscreteMeasurableSpace α] {s : Set α} (hs : s.Finite) :
    ∀ᵐ x ∂uniformOn s, x ∈ s := by
  rw [ae_iff, uniformOn_eq_zero_iff hs]
  exact Set.inter_compl_self s

/-- A probability measure on a finite type giving equal mass to all singletons is `uniformOn univ`.
-/
private theorem eq_uniformOn_univ [Finite α] [DiscreteMeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (h : ∀ a b, μ {a} = μ {b}) :
    μ = uniformOn Set.univ := by
  have := Fintype.ofFinite α
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  refine Measure.ext_of_singleton fun a => ?_
  have hsum : μ {a} * (Fintype.card α : ℝ≥0∞) = 1 := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      Finset.sum_congr rfl fun b _ => h a b, ← measure_biUnion_finset
        (fun _ _ _ _ hne => Set.disjoint_singleton.2 hne) (fun _ _ => .of_discrete),
      show (⋃ b ∈ (Finset.univ : Finset α), ({b} : Set α)) = Set.univ by ext; simp, measure_univ]
  rw [uniformOn_univ, Measure.count_singleton, one_div]
  exact ENNReal.eq_inv_of_mul_eq_one_left hsum

end MeasureHelpers

/-! ### Samples, inclusion, rounding, and Gaussian widths -/

section Samples

variable {k n q m : ℕ}

scoped instance instFactPosNatCast [NeZero q] : Fact (0 < (q : ℝ)) :=
  ⟨Nat.cast_pos.2 (NeZero.pos q)⟩

/-- A hybrid sample `(a₀, …, a_{k-1}, b)` with blocks `a_i ∈ ℤ_q^n` and last entry `b ∈ ℝ/qℤ`
(Paper 4, Definition 3.1(b)). -/
abbrev HybridSample (k n q : ℕ) : Type := (Fin k × Fin n → ZMod q) × AddCircle (q : ℝ)

/-- A rounded sample `(a, b) ∈ ℤ_q^ι × ℤ_q`. -/
abbrev RoundedPair (ι : Type*) (q : ℕ) : Type _ := (ι → ZMod q) × ZMod q

/-- The block index of a coordinate in `(Fin k × Fin n) ⊕ Unit`: block `i < k` for `(i, r)` and
block `k` for the last coordinate. -/
@[expose] def blockIndex : (Fin k × Fin n) ⊕ Unit → ℕ :=
  Sum.elim (fun p => p.1.val) fun _ => k

/-- Width-`w` centered real Gaussian `D_w`, with density `w⁻¹ exp(-π x² / w²)` and variance
`w² / (2π)` for `w > 0` (`widthGaussian 0 = Measure.dirac 0`,
`widthGaussian (-w) = widthGaussian w`). -/
@[expose] noncomputable def widthGaussian (w : ℝ) : Measure ℝ :=
  gaussianReal 0 (w ^ 2 / (2 * π)).toNNReal

instance isProbabilityMeasure_widthGaussian (w : ℝ) : IsProbabilityMeasure (widthGaussian w) := by
  unfold widthGaussian
  infer_instance

variable [NeZero q]

/-- The canonical inclusion `ℤ_q ↪ ℝ/qℤ`. -/
noncomputable def incl (z : ZMod q) : AddCircle (q : ℝ) :=
  ((z.val : ℝ) : AddCircle (q : ℝ))

/-- Nearest-integer rounding `ℝ/qℤ → ℤ_q` (Paper 4, Section 3.1). -/
noncomputable def roundModQ (b : AddCircle (q : ℝ)) : ZMod q :=
  (round (AddCircle.equivIco (q : ℝ) 0 b).val : ℤ)

/-- Round the last coordinate of a `HybridSample` to `ZMod q`. -/
@[expose] noncomputable def roundSample (ϱ : HybridSample k n q) : RoundedPair (Fin k × Fin n) q :=
  (ϱ.1, roundModQ ϱ.2)

/-- Rounding a real number modulo `q` agrees with nearest-integer rounding reduced modulo `q`
(Paper 4, Section 3.1). -/
theorem roundModQ_coe (x : ℝ) : roundModQ (q := q) x = (round x : ℤ) := by
  have h : ((AddCircle.equivIco (q : ℝ) 0 x).val : AddCircle (q : ℝ)) = x :=
    (AddCircle.equivIco (q : ℝ) 0).symm_apply_apply x
  obtain ⟨t, ht⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  have hsub : (AddCircle.equivIco (q : ℝ) 0 x).val = x - (t * q : ℤ) := by
    rw [zsmul_eq_mul] at ht
    cast_linarith [ht]
  rw [roundModQ, hsub, round_sub_intCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, mul_zero, sub_zero]

/-- Rounding modulo `q` commutes with addition of elements of `ℤ_q` (Paper 4, Section 3.1). -/
theorem roundModQ_add_incl (b : AddCircle (q : ℝ)) (z : ZMod q) :
    roundModQ (b + incl z) = roundModQ b + z := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [incl, ← AddCircle.coe_add, roundModQ_coe, roundModQ_coe, round_add_natCast, Int.cast_add,
    Int.cast_natCast, ZMod.natCast_zmod_val]

theorem incl_intCast (z : ℤ) : incl (z : ZMod q) = ((z : ℝ) : AddCircle (q : ℝ)) := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (z : ZMod q).val z q).1 (by simp)
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨t, ?_⟩)
  rw [zsmul_eq_mul]
  cast_linarith [ht]

theorem incl_add (z z' : ZMod q) : incl (z + z') = incl z + incl z' := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
  obtain ⟨z', rfl⟩ := ZMod.intCast_surjective z'
  rw [← Int.cast_add, incl_intCast, incl_intCast, incl_intCast, Int.cast_add, AddCircle.coe_add]

@[fun_prop]
theorem measurable_roundModQ : Measurable (roundModQ (q := q)) :=
  (Measurable.of_discrete (f := ((↑) : ℤ → ZMod q))).comp
    (measurable_round.comp
      (measurable_subtypeVal.comp (AddCircle.measurableEquivIco (q : ℝ) 0).measurable))

@[fun_prop]
theorem measurable_roundSample : Measurable (roundSample (k := k) (n := n) (q := q)) :=
  measurable_fst.prodMk (measurable_roundModQ.comp measurable_snd)

theorem measurable_roundSample_pi {ρ : Type*} :
    Measurable fun ϱ : ρ → HybridSample k n q => fun l => roundSample (ϱ l) :=
  Measurable.of_eval fun l => measurable_roundSample.comp (measurable_pi_apply l)

/-- Rounding a uniform element of `ℝ/qℤ` produces a uniform element of `ℤ_q`. -/
theorem measurePreserving_roundModQ :
    MeasurePreserving (roundModQ (q := q)) AddCircle.haarAddCircle (uniformOn Set.univ) := by
  refine ⟨measurable_roundModQ, eq_uniformOn_univ _ fun a b => ?_⟩
  rw [Measure.map_apply measurable_roundModQ .of_discrete,
    Measure.map_apply measurable_roundModQ .of_discrete,
    ← measure_preimage_add_right _ (incl (b - a)) (roundModQ ⁻¹' {b})]
  congr 1 with x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, roundModQ_add_incl]
  exact ⟨fun h => by rw [h]; abel,
    fun h => by rw [← add_sub_cancel_right (roundModQ x) (b - a), h]; abel⟩

/-- The uniform sample distribution `ℛ_{k+1}` on `(ℤ_q^n)^k × ℝ/qℤ`. -/
@[expose] noncomputable def uniformSample (k n q : ℕ) [NeZero q] : Measure (HybridSample k n q) :=
  (uniformOn Set.univ).prod AddCircle.haarAddCircle

instance isProbabilityMeasure_uniformSample : IsProbabilityMeasure (uniformSample k n q) := by
  unfold uniformSample
  infer_instance

/-- The top hybrid distribution `ℛ_k(Ω)` with uniform blocks and width-`√Ω` Gaussian last entry
modulo `q`. -/
@[expose] noncomputable def topHybrid (k n q : ℕ) (Ω : ℝ) : Measure (HybridSample k n q) :=
  (uniformOn Set.univ).prod ((widthGaussian √Ω).map (↑))

instance isProbabilityMeasure_topHybrid (Ω : ℝ) : IsProbabilityMeasure (topHybrid k n q Ω) := by
  unfold topHybrid
  infer_instance

/-- `m` independent LWE samples with uniform secret in `ℤ_q^ι` and rounded width-`w` Gaussian
errors (Paper 4, Definition 1.1(c), where `w = α q`). -/
@[expose] noncomputable def roundedLWE (ι : Type*) [Fintype ι] (m q : ℕ) (w : ℝ) :
    Measure (Fin m → RoundedPair ι q) :=
  ((uniformOn (Set.univ : Set (ι → ZMod q))).prod
    (Measure.pi fun _ : Fin m =>
      (uniformOn (Set.univ : Set (ι → ZMod q))).prod (widthGaussian w))).map
    fun x l => ((x.2 l).1, (x.2 l).1 ⬝ᵥ x.1 + (round (x.2 l).2 : ℤ))

/-- Measurability of the map constructing `m` rounded-Gaussian LWE samples from a secret and
independent `(a_l, e_l)` pairs. -/
theorem measurable_roundedLWE_map {ι : Type*} [Fintype ι] {m q : ℕ} :
    Measurable fun x : (ι → ZMod q) × (Fin m → (ι → ZMod q) × ℝ) =>
      fun l : Fin m => ((x.2 l).1, (x.2 l).1 ⬝ᵥ x.1 + (round (x.2 l).2 : ℤ)) := by
  have : Countable (ZMod q) := by
    cases q
    · exact inferInstanceAs (Countable ℤ)
    · infer_instance
  exact Measurable.of_eval fun l =>
    let hfst := measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd)
    hfst.prodMk <|
      ((Measurable.of_discrete (f := fun p : (ι → ZMod q) × (ι → ZMod q) => p.1 ⬝ᵥ p.2)).comp
        (hfst.prodMk measurable_fst)).add
        ((Measurable.of_discrete (f := ((↑) : ℤ → ZMod q))).comp
          (measurable_round.comp (measurable_snd.comp
            ((measurable_pi_apply l).comp measurable_snd))))

instance isProbabilityMeasure_roundedLWE {ι : Type*} [Fintype ι] (m q : ℕ) [NeZero q] (w : ℝ) :
    IsProbabilityMeasure (roundedLWE ι m q w) := by
  unfold roundedLWE
  infer_instance

end Samples

/-! ### The re-randomization group `𝒰` and Lemma 3.2 -/

section Rerandomization

variable {k n q m : ℕ}

/-- The block-unitriangular matrix set `𝒰` of Paper 4, Definition 3.1(c), with identity diagonal
blocks of sizes `(n, …, n, 1)` and arbitrary entries strictly above the block diagonal. -/
@[expose] def BlockUnitri (k n q : ℕ) :
    Set (Matrix ((Fin k × Fin n) ⊕ Unit) ((Fin k × Fin n) ⊕ Unit) (ZMod q)) :=
  {E | ∀ a b, blockIndex b ≤ blockIndex a → E a b = (1 : Matrix _ _ (ZMod q)) a b}

/-- Right action of a matrix `E` on a hybrid sample `(a, b)`. -/
@[expose] noncomputable def actSample (ϱ : HybridSample k n q)
    (E : Matrix ((Fin k × Fin n) ⊕ Unit) ((Fin k × Fin n) ⊕ Unit) (ZMod q)) :
    HybridSample k n q :=
  (ϱ.1 ᵥ* E.toBlocks₁₁, ϱ.2 + incl (ϱ.1 ⬝ᵥ fun a => E (.inl a) (.inr ())))

/-- Re-randomization of a distribution of sample tuples by a uniform element of `BlockUnitri k n q`.
-/
@[expose] noncomputable def rerand {ρ : Type*} (μ : Measure (ρ → HybridSample k n q)) :
    Measure (ρ → HybridSample k n q) :=
  (μ.prod (uniformOn (BlockUnitri k n q))).map fun x l => actSample (x.1 l) x.2

private theorem blockUnitri_mul_mem {E E'} (hE : E ∈ BlockUnitri k n q)
    (hE' : E' ∈ BlockUnitri k n q) : E * E' ∈ BlockUnitri k n q := by
  intro a b hle
  have hoff (c) (hc : c ≠ a) : E a c * E' c b = 0 := by
    rcases le_or_gt (blockIndex c) (blockIndex a) with hbelow | habove
    · rw [hE a c hbelow, Matrix.one_apply_ne hc.symm, zero_mul]
    · have hne : c ≠ b := fun e => (hle.trans_lt habove).ne (by rw [e])
      rw [hE' c b (hle.trans habove.le), Matrix.one_apply_ne hne, mul_zero]
  rw [Matrix.mul_apply, Fintype.sum_eq_single a hoff, hE a a le_rfl, Matrix.one_apply_eq, one_mul,
    hE' a b hle]

private theorem blockTriangular_det_one {m α R : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder α] [CommRing R] (f : m → α) {M : Matrix m m R}
    (hM : ∀ a b, f b ≤ f a → M a b = (1 : Matrix m m R) a b) : M.det = 1 := by
  classical
  have htri : M.BlockTriangular f := fun a b hlt => by
    rw [hM a b hlt.le, Matrix.one_apply_ne fun e => hlt.ne (by rw [e])]
  have hdiag (i) : M.toSquareBlock f i = 1 := ext fun a b => by
    rw [Matrix.toSquareBlock_def, Matrix.toBlock_apply,
      hM a.val b.val (b.property.trans a.property.symm).le, Matrix.one_apply, Matrix.one_apply]
    simp [Subtype.ext_iff]
  simp only [htri.det, hdiag, det_one, Finset.prod_const_one]

theorem blockUnitri_det {E} (hE : E ∈ BlockUnitri k n q) : E.det = 1 :=
  blockTriangular_det_one blockIndex hE

private theorem blockUnitri_last_row {E} (hE : E ∈ BlockUnitri k n q) (b) :
    E (.inr ()) b = if b = .inr () then 1 else 0 := by
  rcases b with b | b
  · simpa only [Matrix.one_apply, reduceCtorEq, ↓reduceIte] using hE (.inr ()) (.inl b) b.1.isLt.le
  · simpa only [Matrix.one_apply, ↓reduceIte] using hE (.inr ()) (.inr b) le_rfl

/-- The upper-left `kn × kn` block-unitriangular matrices. -/
private def UpperBlockUnitri (k n q : ℕ) :
    Set (Matrix (Fin k × Fin n) (Fin k × Fin n) (ZMod q)) :=
  {U₀ | ∀ a b, b.1 ≤ a.1 → U₀ a b = (1 : Matrix _ _ (ZMod q)) a b}

/-- Bordering an upper-left `kn × kn` matrix `U₀` by a last column `u`. -/
private def borderMatrix
    (x : (Fin k × Fin n → ZMod q) × Matrix (Fin k × Fin n) (Fin k × Fin n) (ZMod q)) :
    Matrix ((Fin k × Fin n) ⊕ Unit) ((Fin k × Fin n) ⊕ Unit) (ZMod q) :=
  fromBlocks x.2 (.of fun a _ => x.1 a) 0 1

private theorem borderMatrix_mem {U₀} (hU : U₀ ∈ UpperBlockUnitri k n q) (u) :
    borderMatrix (u, U₀) ∈ BlockUnitri k n q := by
  rintro (a | a) (b | b) hle
  · have hle' : b.1 ≤ a.1 := Fin.le_def.2 hle
    simpa only [borderMatrix, fromBlocks_apply₁₁, Matrix.one_apply, Sum.inl.injEq] using
      hU a b hle'
  · exact absurd hle a.1.isLt.not_ge
  · simp [borderMatrix]
  · simp [borderMatrix]

private theorem bijOn_borderMatrix :
    Set.BijOn borderMatrix (Set.univ ×ˢ UpperBlockUnitri k n q) (BlockUnitri k n q) := by
  refine ⟨fun x hx => borderMatrix_mem hx.2 x.1, fun x _ y _ h => ?_, fun E hE => ?_⟩
  · obtain ⟨hsq, hcol, -⟩ := fromBlocks_inj.1 h
    exact Prod.ext (funext fun a => congrFun₂ hcol a ()) hsq
  · refine ⟨(fun a => E (.inl a) (.inr ()), E.toBlocks₁₁), ⟨trivial, fun a b hle => ?_⟩, ?_⟩
    · have hle' : blockIndex (.inl b) ≤ blockIndex (.inl a) := hle
      simpa only [toBlocks₁₁, of_apply, Matrix.one_apply, Sum.inl.injEq] using
        hE (.inl a) (.inl b) hle'
    · ext (a | a) (b | b) <;> simp [borderMatrix, toBlocks₁₁, blockUnitri_last_row hE]

variable [NeZero q]

private theorem blockUnitri_bijOn_mul {E} (hE : E ∈ BlockUnitri k n q) :
    Set.BijOn (E * ·) (BlockUnitri k n q) (BlockUnitri k n q) := by
  have hmaps : Set.MapsTo (E * ·) (BlockUnitri k n q) (BlockUnitri k n q) :=
    fun _ => blockUnitri_mul_mem hE
  have hunit : IsUnit E := (isUnit_iff_isUnit_det E).2 (blockUnitri_det hE ▸ isUnit_one)
  exact ((Set.toFinite _).injOn_iff_bijOn_of_mapsTo hmaps).1 hunit.mul_right_injective.injOn

omit [NeZero q] in
/-- The block-unitriangular set `BlockUnitri k n q` is the underlying set of a subgroup of
`GL ((Fin k × Fin n) ⊕ Unit) (ZMod q)` (Paper 4, Definition 3.1(c)). -/
theorem exists_subgroup_blockUnitri (k n q : ℕ) :
    ∃ G : Subgroup (GL ((Fin k × Fin n) ⊕ Unit) (ZMod q)),
      Units.val '' (G : Set _) = BlockUnitri k n q := by
  have hle_k (a : (Fin k × Fin n) ⊕ Unit) : blockIndex a ≤ k := by
    rcases a with ⟨⟨_, hi⟩, _⟩ | ⟨⟩ <;> simp only [blockIndex, Sum.elim_inl, Sum.elim_inr] <;> omega
  have hinv {E : GL _ (ZMod q)} (hE : E.val ∈ BlockUnitri k n q) :
      E⁻¹.val ∈ BlockUnitri k n q := by
    suffices ∀ d a b, k - blockIndex a = d → blockIndex b ≤ blockIndex a →
        E⁻¹.val a b = (1 : Matrix _ _ (ZMod q)) a b from fun a b => this _ a b rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a b hd hle
      have hmul := congrFun₂ (Units.mul_inv E) a b
      rw [Matrix.mul_apply, Fintype.sum_eq_single a, hE a a le_rfl, Matrix.one_apply_eq,
        one_mul] at hmul
      · exact hmul
      · intro c hc
        rcases le_or_gt (blockIndex c) (blockIndex a) with hbelow | habove
        · rw [hE a c hbelow, Matrix.one_apply_ne hc.symm, zero_mul]
        · have hcb : blockIndex b < blockIndex c := hle.trans_lt habove
          rw [ih (k - blockIndex c) (by have := hle_k c; omega) c b rfl hcb.le,
            Matrix.one_apply_ne (fun e => hcb.ne (by rw [e])), mul_zero]
  refine ⟨⟨⟨⟨{E | E.val ∈ BlockUnitri k n q}, blockUnitri_mul_mem⟩, fun _ _ _ => rfl⟩, hinv⟩,
    Set.ext fun E => ⟨fun ⟨_, hE, h⟩ => h ▸ hE, fun hE =>
      let ⟨U, hU⟩ := (isUnit_iff_isUnit_det E).2 (blockUnitri_det hE ▸ isUnit_one)
      ⟨U, show U.val ∈ BlockUnitri k n q from hU.symm ▸ hE, hU⟩⟩⟩

instance isProbabilityMeasure_uniformOn_blockUnitri :
    IsProbabilityMeasure (uniformOn (BlockUnitri k n q)) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨1, fun _ _ _ => rfl⟩

@[fun_prop]
theorem measurable_actSample :
    Measurable fun x : HybridSample k n q ×
      Matrix ((Fin k × Fin n) ⊕ Unit) ((Fin k × Fin n) ⊕ Unit) (ZMod q) => actSample x.1 x.2 := by
  have h : Measurable fun x : HybridSample k n q ×
      Matrix ((Fin k × Fin n) ⊕ Unit) ((Fin k × Fin n) ⊕ Unit) (ZMod q) => (x.1.1, x.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact ((Measurable.of_discrete (f := fun p => p.1 ᵥ* toBlocks₁₁ p.2)).comp h).prodMk
    ((measurable_snd.comp measurable_fst).add
      ((Measurable.of_discrete (f := fun p => incl (p.1 ⬝ᵥ fun a => p.2 (.inl a) (.inr ())))).comp
        h))

theorem measurable_actSample_pi {ρ : Type*} :
    Measurable fun x : (ρ → HybridSample k n q) ×
      Matrix ((Fin k × Fin n) ⊕ Unit) ((Fin k × Fin n) ⊕ Unit) (ZMod q) =>
      fun l => actSample (x.1 l) x.2 :=
  Measurable.of_eval fun l =>
    (measurable_actSample (k := k) (n := n) (q := q)).comp
      (f := fun x : (ρ → HybridSample k n q) × _ => (x.1 l, x.2))
      (((measurable_pi_apply l).comp measurable_fst).prodMk measurable_snd)

/-- Re-randomizing a probability measure yields a probability measure. -/
instance isProbabilityMeasure_rerand {ρ : Type*} (μ : Measure (ρ → HybridSample k n q))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (rerand μ) := by
  unfold rerand
  infer_instance

/-- Composition law for the right action `actSample` on `BlockUnitri k n q`. -/
theorem actSample_mul (ϱ : HybridSample k n q) {E E'} (hE' : E' ∈ BlockUnitri k n q) :
    actSample (actSample ϱ E) E' = actSample ϱ (E * E') := by
  have hsq : (E * E').toBlocks₁₁ = E.toBlocks₁₁ * E'.toBlocks₁₁ :=
    ext fun a b => by
      simp [toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, blockUnitri_last_row hE']
  have hcol : (fun a => (E * E') (.inl a) (.inr ())) =
      (fun a => E (.inl a) (.inr ())) + E.toBlocks₁₁ *ᵥ fun a => E' (.inl a) (.inr ()) :=
    funext fun a => by
      simp [toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, blockUnitri_last_row hE', mulVec,
        dotProduct, add_comm]
  simp only [actSample, hsq, hcol, vecMul_vecMul, dotProduct_add, incl_add, dotProduct_mulVec,
    add_assoc]

/-- Re-randomization is invariant under right multiplication by any element of `BlockUnitri k n q`
(Paper 4, Lemma 3.2(a)). -/
theorem rerand_map_actSample {ρ : Type*} (μ : Measure (ρ → HybridSample k n q)) {E}
    (hE : E ∈ BlockUnitri k n q) :
    rerand (μ.map fun ϱ l => actSample (ϱ l) E) = rerand μ := by
  have hmul : (uniformOn (BlockUnitri k n q)).map (E * ·) = uniformOn (BlockUnitri k n q) :=
    uniformOn_map_bijOn (blockUnitri_bijOn_mul hE)
  have hact1 : Measurable fun ϱ : ρ → HybridSample k n q => fun l => actSample (ϱ l) E :=
    measurable_actSample_pi.comp (measurable_id.prodMk measurable_const)
  unfold rerand
  conv_rhs => rw [← hmul, Measure.map_map_prod_right _ _ .of_discrete measurable_actSample_pi]
  rw [Measure.map_map_prod_left _ _ hact1 measurable_actSample_pi]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_mem_uniformOn (Set.toFinite _))]
    with x hx
  exact funext fun l => actSample_mul _ hx

/-- After applying `E ∈ BlockUnitri k n q` and rounding, the secret is minus the upper part of the
last column of `E⁻¹` (Paper 4, Section 1.2). -/
theorem roundSample_actSample {E} (hE : E ∈ BlockUnitri k n q) (ϱ : HybridSample k n q) :
    roundSample (actSample ϱ E) =
      (ϱ.1 ᵥ* E.toBlocks₁₁,
        (ϱ.1 ᵥ* E.toBlocks₁₁) ⬝ᵥ (-fun a => E⁻¹ (.inl a) (.inr ())) + roundModQ ϱ.2) := by
  obtain ⟨⟨u, U₀⟩, ⟨-, hU⟩, rfl⟩ := bijOn_borderMatrix.surjOn hE
  have hdet : U₀.det = 1 := by
    simpa only [borderMatrix, det_fromBlocks_zero₂₁, det_one, mul_one] using blockUnitri_det hE
  have hcancel : U₀ * U₀⁻¹ = 1 := mul_nonsing_inv _ (hdet ▸ isUnit_one)
  have hinv : (borderMatrix (u, U₀))⁻¹ = borderMatrix (-(U₀⁻¹ *ᵥ u), U₀⁻¹) :=
    inv_eq_right_inv <| by
      rw [borderMatrix, borderMatrix, fromBlocks_multiply,
        show U₀ * (of fun a (_ : Unit) => (-(U₀⁻¹ *ᵥ u)) a) = of fun a _ => (U₀ *ᵥ -(U₀⁻¹ *ᵥ u)) a
          from rfl, mulVec_neg, mulVec_mulVec, hcancel, ← fromBlocks_one]
      congr 1 <;> ext <;> simp
  rw [hinv]
  simp only [roundSample, actSample, borderMatrix, toBlocks_fromBlocks₁₁, fromBlocks_apply₁₂,
    of_apply, neg_neg, roundModQ_add_incl, ← dotProduct_mulVec, mulVec_mulVec, hcancel, one_mulVec,
    add_comm]

/-- For `k = 1`, re-randomization simply adds `⟨a, v⟩` to the last entry for a single uniform
vector `v` (Paper 4, Section 3.1). -/
theorem rerand_one {ρ : Type*} (μ : Measure (ρ → HybridSample 1 n q)) :
    rerand μ = (μ.prod (uniformOn Set.univ)).map
      fun x l => ((x.1 l).1, (x.1 l).2 + incl ((x.1 l).1 ⬝ᵥ (x.2 : Fin 1 × Fin n → ZMod q))) := by
  have hcol : Set.BijOn (fun u => borderMatrix (u, 1)) Set.univ (BlockUnitri 1 n q) :=
    ⟨fun u _ => borderMatrix_mem (fun _ _ _ => rfl) u,
      fun _ _ _ _ he => funext fun a => congrFun₂ he (.inl a) (.inr ()),
      fun E hE => by
        obtain ⟨⟨u, U₀⟩, ⟨-, hU⟩, rfl⟩ := bijOn_borderMatrix.surjOn hE
        exact ⟨u, trivial, congrArg (borderMatrix ⟨u, ·⟩)
          (ext fun a b => (hU a b (Subsingleton.elim b.1 a.1).le).symm)⟩⟩
  rw [rerand, ← uniformOn_map_bijOn hcol,
    Measure.map_map_prod_right _ _ .of_discrete measurable_actSample_pi]
  congr 1 with x l : 2
  simp [actSample, borderMatrix]

private theorem measurePreserving_uniformOn_univ {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {f : α → α} (hf : f.Injective) :
    MeasurePreserving f (uniformOn Set.univ) (uniformOn Set.univ) :=
  ⟨.of_discrete, uniformOn_map_bijOn
    ⟨fun _ _ => trivial, hf.injOn, fun y _ =>
      let ⟨x, hx⟩ := (Finite.injective_iff_bijective.1 hf).2 y
      ⟨x, trivial, hx⟩⟩⟩

private noncomputable def withSecret
    (x : (Fin m → HybridSample k n q) × (Fin k × Fin n → ZMod q)) (l : Fin m) :
    RoundedPair (Fin k × Fin n) q :=
  ((x.1 l).1, (x.1 l).1 ⬝ᵥ x.2 + roundModQ (x.1 l).2)

private theorem measurable_withSecret :
    Measurable (withSecret (k := k) (n := n) (q := q) (m := m)) :=
  Measurable.of_eval fun l =>
    let hfst := measurable_fst.comp ((measurable_pi_apply l).comp measurable_fst)
    hfst.prodMk <|
      ((Measurable.of_discrete (f := fun p : (Fin k × Fin n → ZMod q) × _ => p.1 ⬝ᵥ p.2)).comp
        (hfst.prodMk measurable_snd)).add
        (measurable_roundModQ.comp (measurable_snd.comp
          ((measurable_pi_apply l).comp measurable_fst)))

private theorem map_roundSample_rerand_pi (β : Measure (AddCircle (q : ℝ)))
    [IsProbabilityMeasure β] :
    (rerand (Measure.pi fun _ : Fin m =>
        ((uniformOn Set.univ).prod β : Measure (HybridSample k n q)))).map
      (fun ϱ l => roundSample (ϱ l)) =
    ((Measure.pi fun _ : Fin m => (uniformOn Set.univ).prod β).prod (uniformOn Set.univ)).map
      withSecret := by
  have : IsProbabilityMeasure (uniformOn (UpperBlockUnitri k n q)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨1, fun _ _ _ => rfl⟩
  have hbd : Measurable fun x : (Fin m → HybridSample k n q) ×
      ((Fin k × Fin n → ZMod q) × Matrix (Fin k × Fin n) (Fin k × Fin n) (ZMod q)) =>
      ((fun ϱ l => roundSample (ϱ l)) ∘ fun y l => actSample (y.1 l) y.2)
        (x.1, borderMatrix x.2) :=
    (measurable_roundSample_pi.comp measurable_actSample_pi).comp
      (measurable_fst.prodMk ((Measurable.of_discrete (f := borderMatrix)).comp measurable_snd))
  rw [rerand, Measure.map_map measurable_roundSample_pi measurable_actSample_pi,
    ← uniformOn_map_bijOn bijOn_borderMatrix, ← uniformOn_prod Set.finite_univ (Set.toFinite _),
    Measure.map_map_prod_right _ _ .of_discrete
      (measurable_roundSample_pi.comp measurable_actSample_pi),
    ← Measure.prodAssoc_prod, Measure.map_map hbd MeasurableEquiv.prodAssoc.measurable]
  refine Measure.map_prod_eq_of_ae _ _ (hbd.comp MeasurableEquiv.prodAssoc.measurable) ?_
  filter_upwards [ae_mem_uniformOn (Set.toFinite _)] with U₀ hU
  have hdet : U₀.det = 1 := by
    simpa only [borderMatrix, det_fromBlocks_zero₂₁, det_one, mul_one] using
      blockUnitri_det (borderMatrix_mem hU 0)
  have hunit : IsUnit U₀ := (isUnit_iff_isUnit_det _).2 (hdet ▸ isUnit_one)
  have hboth := (measurePreserving_pi _ _ fun _ : Fin m =>
      (measurePreserving_uniformOn_univ (vecMul_injective_of_isUnit hunit)).prod (.id β)).prod
    (measurePreserving_uniformOn_univ (mulVec_injective_of_isUnit (isUnit_nonsing_inv_iff.2 hunit)))
  conv_rhs => rw [← hboth.map_eq, Measure.map_map measurable_withSecret hboth.measurable]
  congr 1 with x l : 2
  simp [withSecret, roundSample, actSample, borderMatrix, MeasurableEquiv.prodAssoc,
    roundModQ_add_incl, ← dotProduct_mulVec, mul_nonsing_inv _ (hdet ▸ isUnit_one), add_comm]

/-- Re-randomizing and rounding `m` i.i.d. draws from `topHybrid k n q Ω` yields exact
rounded-Gaussian LWE samples of width `√Ω` (Paper 4, Lemma 3.2(b), first part). -/
theorem map_roundSample_rerand_topHybrid (m : ℕ) (Ω : ℝ) :
    (rerand (Measure.pi fun _ : Fin m => topHybrid k n q Ω)).map (fun ϱ l => roundSample (ϱ l)) =
      roundedLWE (Fin k × Fin n) m q √Ω := by
  let U : Measure (Fin k × Fin n → ZMod q) := uniformOn Set.univ
  have hsample : MeasurePreserving (Prod.map id ((↑) : ℝ → AddCircle (q : ℝ)))
      (U.prod (widthGaussian √Ω)) (U.prod ((widthGaussian √Ω).map (↑))) :=
    (MeasurePreserving.id U).prod (AddCircle.measurable_mk'.measurePreserving (widthGaussian √Ω))
  have hall := ((measurePreserving_pi _ _ fun _ : Fin m => hsample).prod (.id U)).comp
    Measure.measurePreserving_swap
  rw [topHybrid, map_roundSample_rerand_pi, ← hall.map_eq,
    Measure.map_map measurable_withSecret hall.measurable, roundedLWE]
  congr 1 with x l : 2
  simp [withSecret, roundModQ_coe]

/-- Re-randomizing and rounding `m` i.i.d. draws from `uniformSample k n q` yields the uniform
distribution on `m` rounded pairs (Paper 4, Lemma 3.2(b), second part). -/
theorem map_roundSample_rerand_uniformSample (m : ℕ) :
    (rerand (Measure.pi fun _ : Fin m => uniformSample k n q)).map
      (fun ϱ l => roundSample (ϱ l)) = uniformOn Set.univ := by
  rw [uniformSample, map_roundSample_rerand_pi]
  refine Measure.map_prod_eq_of_ae _ _ measurable_withSecret (.of_forall fun s => ?_)
  have hshift : Function.Injective fun p : RoundedPair (Fin k × Fin n) q =>
      (p.1, p.1 ⬝ᵥ s + p.2) := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (by rwa [h1, add_right_inj] at h2)
  have hrounded := (MeasurePreserving.id
    (uniformOn (Set.univ : Set (Fin k × Fin n → ZMod q)))).prod
    (measurePreserving_roundModQ (q := q))
  rw [uniformOn_prod Set.finite_univ Set.finite_univ, Set.univ_prod_univ] at hrounded
  conv_rhs => rw [← Set.pi_univ (s := Set.univ), uniformOn_pi]
  exact (measurePreserving_pi _ _ fun _ : Fin m =>
    (measurePreserving_uniformOn_univ hshift).comp hrounded).map_eq

end Rerandomization

/-! ### Sublattice families and Lemma 3.3 periodicity -/

section SublatticePeriodicity

/-- A family of sublattice basis vectors indexed by `ι`, where each vector `a` belongs to block
`lev a`, sits at position `pos a`, and has integer coordinates `u a` in the fixed basis of `Λ`. -/
structure SublatticeFamily (n : ℕ) (ι : Type*) where
  /-- Block level of each basis vector. -/
  lev : ι → ℕ
  /-- Position of each basis vector within its block level. -/
  pos : ι → ℕ
  /-- Integer coordinates of each basis vector in the ambient lattice basis. -/
  u : ι → Fin n → ℤ

namespace SublatticeFamily

variable {k n q : ℕ} {ι : Type*}

/-- Validity of a sublattice family up to level `k`: every vector has level `≤ k`, level `k` has
at most one vector, positions are unique within each level, and each block `i < k` spans a
primitive sublattice (admitting dual integer vectors `w a`). -/
structure Valid (k : ℕ) (F : SublatticeFamily n ι) : Prop where
  lev_le : ∀ a, F.lev a ≤ k
  top : ∀ a b, F.lev a = k → F.lev b = k → a = b
  inj : ∀ a b, F.lev a = F.lev b → F.pos a = F.pos b → a = b
  primitive : ∃ w : ι → Fin n → ℤ,
    (∀ a, F.lev a < k → w a ⬝ᵥ F.u a = 1) ∧
    (∀ a b, F.lev a = F.lev b → F.lev a < k → a ≠ b → w a ⬝ᵥ F.u b = 0)

/-- Embed vectors `v a` into their respective blocks `i < k`, placing `1` in block `k`. -/
private def emb {R : Type*} [Zero R] [One R] (k : ℕ) (F : SublatticeFamily n ι)
    (v : ι → Fin n → R) : Matrix ι ((Fin k × Fin n) ⊕ Unit) R :=
  .of fun a =>
    Sum.elim (fun p => if F.lev a = p.1 then v a p.2 else 0) fun _ => if F.lev a = k then 1 else 0

/-- Restrict `v a` to blocks `i < k`. -/
@[expose] def res {R : Type*} [Zero R] (k : ℕ) (F : SublatticeFamily n ι) (v : ι → Fin n → R) :
    Matrix ι (Fin k × Fin n) R :=
  .of fun a p => if F.lev a = p.1 then v a p.2 else 0

/-- Evaluation matrix of the blocks `a_0, …, a_{k-1}` on the basis vectors of `F`. -/
abbrev values (k q : ℕ) (F : SublatticeFamily n ι) : Matrix ι (Fin k × Fin n) (ZMod q) :=
  F.res k fun a r => F.u a r

/-- Blocks taking prescribed values `t b` on all basis vectors of level `< k`. -/
private def fiber (k q : ℕ) (F : SublatticeFamily n ι) (t : ι → ZMod q) :
    Set (Fin k × Fin n → ZMod q) :=
  {a | ∀ b, F.lev b < k → (F.values k q *ᵥ a) b = t b}

/-- Blocks matching `round (y b) mod q` on each basis vector `b` in block `i < k`
(Paper 4, Definition 3.1(b)). -/
@[expose] def blocks (k q : ℕ) (F : SublatticeFamily n ι) (y : ι → ℝ) :
    Set (Fin k × Fin n → ZMod q) :=
  {a | ∀ (i : Fin k) b, F.lev b = i →
    ∑ r, a (i, r) * (F.u b r : ZMod q) = (round (y b) : ℤ)}

/-- The last-entry measure given `y`: a point mass at `y_k mod q` if block `k` is present, or Haar
measure on `ℝ/qℤ` otherwise. -/
@[expose] noncomputable def lastMeasure [Fintype ι] (k q : ℕ) [NeZero q]
    (F : SublatticeFamily n ι) (y : ι → ℝ) : Measure (AddCircle (q : ℝ)) :=
  if ∃ a, F.lev a = k then .dirac (∑ a with F.lev a = k, y a : ℝ) else AddCircle.haarAddCircle

/-- Conditional distribution of a sample given coordinate values `y`
(Paper 4, Definition 3.1(b)). -/
@[expose] noncomputable def sampleGiven [Fintype ι] (k q : ℕ) [NeZero q]
    (F : SublatticeFamily n ι) (y : ι → ℝ) : Measure (HybridSample k n q) :=
  (uniformOn (F.blocks k q y)).prod (F.lastMeasure k q y)

private theorem sum_lev {R : Type*} [AddCommMonoid R] (l : ℕ) (g : Fin k × Fin n → R) :
    ∑ p : Fin k × Fin n, (if l = p.1 then g p else 0) =
      if h : l < k then ∑ r, g (⟨l, h⟩, r) else 0 := by
  rw [Fintype.sum_prod_type]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨l, h⟩
      (fun i _ hi => Finset.sum_eq_zero fun _ _ => ite_eq_right fun e => hi (Fin.ext e.symm))
      (by simp)]
    simp
  · exact Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun _ _ => ite_eq_right fun e : l = i => h (e ▸ i.isLt)

private theorem emb_mul {R : Type*} [CommSemiring R] {F : SublatticeFamily n ι}
    (h : ∀ a, F.lev a ≤ k) (v w : ι → Fin n → R) (a b : ι) :
    (F.emb k v * (F.emb k w)ᵀ) a b =
      if F.lev a = F.lev b then if F.lev a = k then 1 else v a ⬝ᵥ w b else 0 := by
  simp only [Matrix.mul_apply, emb, transpose_apply, of_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, ite_mul, zero_mul, sum_lev, Finset.univ_unique, Finset.sum_singleton]
  have ha := h a
  have hb := h b
  split_ifs <;> first | omega | simp [dotProduct]

private theorem blocks_eq_fiber (F : SublatticeFamily n ι) (y : ι → ℝ) :
    F.blocks k q y = F.fiber k q fun b => (round (y b) : ℤ) := by
  ext a
  simp only [blocks, fiber, Set.mem_ofPred_eq, mulVec, dotProduct, res, of_apply, ite_mul,
    zero_mul, sum_lev]
  exact ⟨fun h b hb => by simpa [hb, mul_comm] using h ⟨_, hb⟩ b rfl,
    fun h ⟨i, hi⟩ b hb => by subst hb; simpa [hi, mul_comm] using h b hi⟩

private theorem Valid.emb_mul_eq_one [DecidableEq ι] {F : SublatticeFamily n ι} (h : F.Valid k)
    (R : Type*) [CommRing R] :
    ∃ w : ι → Fin n → ℤ,
      F.emb k (fun a r => (F.u a r : R)) * (F.emb k fun a r => (w a r : R))ᵀ = 1 := by
  obtain ⟨w, hw1, hw0⟩ := h.primitive
  refine ⟨w, ext fun a b => ?_⟩
  rw [emb_mul h.lev_le, Matrix.one_apply]
  by_cases e : F.lev a = F.lev b
  · by_cases e' : F.lev a = k
    · obtain rfl := h.top a b e' (e ▸ e')
      simp [e']
    · have hlt : F.lev b < k := e ▸ (h.lev_le a).lt_of_ne e'
      by_cases hab : a = b
      · subst hab
        simpa [e', dotProduct, mul_comm] using congrArg (Int.cast : ℤ → R) (hw1 a hlt)
      · simpa [← e, e', hab, dotProduct, mul_comm] using
          congrArg (Int.cast : ℤ → R) (hw0 b a e.symm hlt (Ne.symm hab))
  · rw [ite_eq_right e, ite_eq_right fun e' => e (by rw [e'])]

/-- Every homomorphism on each primitive sublattice `Λ_i` (`i < k`) extends to `Λ` modulo `q`. -/
theorem Valid.exists_dual [Fintype ι] {F : SublatticeFamily n ι} (h : F.Valid k) (q : ℕ) :
    ∃ w : ι → Fin n → ZMod q,
      ∀ t b, F.lev b < k → (F.values k q *ᵥ (t ᵥ* F.res k w)) b = t b := by
  classical
  obtain ⟨w, hw⟩ := h.emb_mul_eq_one (ZMod q)
  refine ⟨fun a r => w a r, fun t b hb => ?_⟩
  have hmul := congrFun (congrArg (· *ᵥ t) hw) b
  simp only [← mulVec_mulVec, mulVec_transpose, one_mulVec] at hmul
  rw [← hmul]
  simp only [mulVec, dotProduct, Fintype.sum_sum_type]
  simp [emb, hb.ne, res, vecMul, dotProduct]

private theorem bijOn_add_fiber {F : SublatticeFamily n ι} {d : Fin k × Fin n → ZMod q}
    {t' : ι → ZMod q} (hd : d ∈ F.fiber k q t') (t : ι → ZMod q) :
    Set.BijOn (· + d) (F.fiber k q t) (F.fiber k q (t + t')) :=
  ⟨fun a ha b hb => by simp [mulVec_add, ha b hb, hd b hb], (add_left_injective d).injOn,
    fun a ha => ⟨a - d, fun b hb => by simp [mulVec_sub, ha b hb, hd b hb], sub_add_cancel _ _⟩⟩

private theorem fiber_congr {F : SublatticeFamily n ι} {t t' : ι → ZMod q}
    (h : ∀ b, F.lev b < k → t b = t' b) : F.fiber k q t = F.fiber k q t' :=
  Set.ext fun _ => forall₂_congr fun b hb => by rw [h b hb]

private theorem Valid.finite {F : SublatticeFamily n ι} (h : F.Valid k) : Finite ι := by
  classical
  obtain ⟨w, hw1, hw0⟩ := h.primitive
  have hfib (j : Fin (k + 1)) : Finite {a : ι // F.lev a = j.val} := by
    by_cases hjk : j.val = k
    · have : Subsingleton {a : ι // F.lev a = j.val} :=
        ⟨fun a b => Subtype.ext (h.top a.val b.val (a.property.trans hjk) (b.property.trans hjk))⟩
      infer_instance
    · have hlt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) hjk
      refine LinearIndependent.finite (R := ℚ) (f := fun a : {a : ι // F.lev a = j.val} =>
          (fun r => (F.u a.val r : ℚ))) (linearIndependent_iff'.2 fun s g hg a ha => ?_)
      have ha_lt : F.lev a.val < k := by rw [a.property]; exact hlt
      have hdot := congrArg (· ⬝ᵥ fun r => (w a.val r : ℚ)) hg
      rw [zero_dotProduct, sum_dotProduct, Finset.sum_eq_single a] at hdot
      · have h1 : (fun r => (w a.val r : ℚ)) ⬝ᵥ (fun r => (F.u a.val r : ℚ)) = 1 := by
          simpa [dotProduct] using congrArg (Int.cast : ℤ → ℚ) (hw1 a.val ha_lt)
        simpa [smul_dotProduct, dotProduct_comm, h1] using hdot
      · intro b _ hba
        have h0 : (fun r => (w a.val r : ℚ)) ⬝ᵥ (fun r => (F.u b.val r : ℚ)) = 0 := by
          simpa [dotProduct] using congrArg (Int.cast : ℤ → ℚ)
            (hw0 a.val b.val (a.property.trans b.property.symm) ha_lt
              (fun e => hba (Subtype.ext e.symm)))
        simp [dotProduct_comm, h0]
      · exact fun hna => absurd ha hna
  exact Finite.of_surjective (f := fun p : Σ j : Fin (k + 1), {a : ι // F.lev a = j.val} => p.2.val)
    fun a => ⟨⟨⟨F.lev a, Nat.lt_succ_of_le (h.lev_le a)⟩, ⟨a, rfl⟩⟩, rfl⟩

/-- For a valid sublattice family with `q ≠ 0`, every fiber `F.blocks k q y` is finite, nonempty,
and all fibers have the same cardinality (Paper 4, Section 3.1). -/
theorem Valid.ncard_blocks [NeZero q] {F : SublatticeFamily n ι} (h : F.Valid k) (y y' : ι → ℝ) :
    (F.blocks k q y).Nonempty ∧ (F.blocks k q y).Finite ∧
      (F.blocks k q y).ncard = (F.blocks k q y').ncard := by
  have := h.finite
  have := Fintype.ofFinite ι
  obtain ⟨w, hw⟩ := h.exists_dual q
  have hsame (t t' : ι → ZMod q) : (F.fiber k q t).ncard = (F.fiber k q t').ncard := by
    simpa only [add_sub_cancel] using (bijOn_add_fiber (hw (t' - t)) t).ncard_eq
  rw [blocks_eq_fiber, blocks_eq_fiber]
  exact ⟨⟨_, hw _⟩, Set.toFinite _, hsame _ _⟩

private theorem Valid.lastMeasure_of_eq [Fintype ι] [NeZero q]
    {F : SublatticeFamily n ι} (h : F.Valid k) {a : ι} (ha : F.lev a = k) (y : ι → ℝ) :
    F.lastMeasure k q y = .dirac (y a) := by
  have hone : Finset.univ.filter (F.lev · = k) = {a} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨by simpa using ha,
      fun b hb => h.top _ _ (by simpa using hb) ha⟩
  rw [lastMeasure, ite_eq_left ⟨a, ha⟩, hone, Finset.sum_singleton]

private theorem lastMeasure_of_ne [Fintype ι] [NeZero q]
    {F : SublatticeFamily n ι} (h : ∀ a, F.lev a ≠ k) (y : ι → ℝ) :
    F.lastMeasure k q y = AddCircle.haarAddCircle :=
  ite_eq_right (not_exists.2 h)

/-- `F.lastMeasure k q y` is a probability measure. -/
instance isProbabilityMeasure_lastMeasure [Fintype ι] [NeZero q]
    (F : SublatticeFamily n ι) (y : ι → ℝ) : IsProbabilityMeasure (F.lastMeasure k q y) := by
  unfold lastMeasure
  split_ifs <;> infer_instance

/-- `F.lastMeasure k q` is measurable as a function of coordinate values `y`. -/
theorem measurable_lastMeasure [Fintype ι] [NeZero q]
    (F : SublatticeFamily n ι) : Measurable (F.lastMeasure k q) := by
  unfold lastMeasure
  split_ifs
  · exact Measure.measurable_dirac.comp
      (AddCircle.measurable_mk'.comp
        (Finset.measurable_sum _ fun a _ => measurable_pi_apply a))
  · exact measurable_const

/-- `F.sampleGiven k q` is measurable as a function of coordinate values `y`. -/
theorem measurable_sampleGiven [Fintype ι] [NeZero q]
    (F : SublatticeFamily n ι) : Measurable (F.sampleGiven k q) := by
  refine Measure.measurable_measure.2 fun A hA => ?_
  simp only [sampleGiven, Measure.prod_apply hA, lintegral_fintype, blocks_eq_fiber]
  refine Finset.measurable_sum _ fun a _ => .mul
    ((Measure.measurable_coe (measurable_prodMk_left hA)).comp (measurable_lastMeasure F)) ?_
  exact (Measurable.of_discrete
      (f := fun z : ι → ℤ => uniformOn (F.fiber k q fun b => z b) {a})).comp
    (Measurable.of_eval fun b => measurable_round.comp (measurable_pi_apply b))

/-- For a valid sublattice family with `q ≠ 0`, `F.sampleGiven k q y` is a probability measure. -/
theorem Valid.isProbabilityMeasure_sampleGiven [Fintype ι] [NeZero q]
    {F : SublatticeFamily n ι} (h : F.Valid k) (y : ι → ℝ) :
    IsProbabilityMeasure (F.sampleGiven k q y) := by
  have : IsProbabilityMeasure (uniformOn (F.blocks k q y)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) (h.ncard_blocks y y).1
  unfold sampleGiven
  infer_instance

private def atTop (k q : ℕ) (F : SublatticeFamily n ι) (a : ι) : ZMod q :=
  if F.lev a = k then 1 else 0

private def periodMatrix [Fintype ι] (k : ℕ) (F : SublatticeFamily n ι)
    (Z : Matrix ι ι ℤ) (w : ι → Fin n → ZMod q) :=
  borderMatrix ((F.values k q)ᵀ *ᵥ Z.map (↑) *ᵥ F.atTop k q,
    1 + (F.values k q)ᵀ * Z.map (↑) * F.res k w)

private theorem periodMatrix_mem [Fintype ι] {F : SublatticeFamily n ι}
    {l i : ℕ} {Z : Matrix ι ι ℤ} {w : ι → Fin n → ZMod q}
    (hl : l < i) (hZ : ∀ a b, Z a b ≠ 0 → F.lev a = l ∧ F.lev b = i) :
    F.periodMatrix k Z w ∈ BlockUnitri k n q := by
  refine borderMatrix_mem (fun a b hle => ?_) _
  have hterm (d c) : F.values k q c a * (Z c d : ZMod q) * F.res k w d b = 0 := by
    by_cases hzero : Z c d = 0
    · simp [hzero]
    · have ⟨hca, hdb⟩ := hZ c d hzero
      simp only [res, of_apply]
      split_ifs <;> first | omega | simp
  simp [Matrix.mul_apply, Finset.sum_mul, hterm]

private theorem Valid.sampleGiven_add [Fintype ι] [NeZero q]
    {F : SublatticeFamily n ι} (hF : F.Valid k) {w : ι → Fin n → ZMod q}
    (hw : ∀ t b, F.lev b < k → (F.values k q *ᵥ (t ᵥ* F.res k w)) b = t b)
    (y : ι → ℝ) (z : ι → ℤ) :
    F.sampleGiven k q (y + fun a => (z a : ℝ)) =
      (F.sampleGiven k q y).map
        (Prod.map (· + (fun a => (z a : ZMod q)) ᵥ* F.res k w)
          (· + incl ((fun a => (z a : ZMod q)) ⬝ᵥ F.atTop k q))) := by
  rw [sampleGiven, sampleGiven, blocks_eq_fiber, blocks_eq_fiber,
    ← Measure.map_prod_map _ _ .of_discrete (measurable_add_const _),
    uniformOn_map_bijOn (bijOn_add_fiber (hw _) _)]
  congr 1
  · exact congrArg _ (fiber_congr fun b _ => by simp [Pi.add_apply, round_add_intCast])
  · by_cases htop : ∃ a, F.lev a = k
    · obtain ⟨a, ha⟩ := htop
      have hother (b) (hb : b ≠ a) : (z b : ZMod q) * F.atTop k q b = 0 := by
        rw [atTop, ite_eq_right fun e => hb (hF.top _ _ e ha), mul_zero]
      rw [dotProduct, Fintype.sum_eq_single a hother, atTop, ite_eq_left ha, mul_one, incl_intCast,
        hF.lastMeasure_of_eq ha, hF.lastMeasure_of_eq ha, Measure.map_dirac, Pi.add_apply,
        AddCircle.coe_add]
    · rw [lastMeasure_of_ne (not_exists.1 htop), lastMeasure_of_ne (not_exists.1 htop),
        map_add_right_eq_self]

private theorem actSample_periodMatrix [Fintype ι]
    {F : SublatticeFamily n ι} {Z : Matrix ι ι ℤ} {w : ι → Fin n → ZMod q}
    (hlow : ∀ a b, ¬F.lev a < k → Z a b = 0) {r : ι → ℤ} {ϱ : HybridSample k n q}
    (hϱ : ϱ.1 ∈ F.fiber k q fun a => r a) :
    actSample ϱ (F.periodMatrix k Z w) =
      Prod.map (· + (fun a => ((Zᵀ *ᵥ r) a : ZMod q)) ᵥ* F.res k w)
        (· + incl ((fun a => ((Zᵀ *ᵥ r) a : ZMod q)) ⬝ᵥ F.atTop k q)) ϱ := by
  have hvals : ϱ.1 ᵥ* (F.values k q)ᵀ ᵥ* Z.map (↑) = fun a => ((Zᵀ *ᵥ r) a : ZMod q) := by
    ext b
    simp only [vecMul, dotProduct, mulVec, transpose_apply, map_apply, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : F.lev c < k
    · simpa only [mulVec, dotProduct, mul_comm] using congrArg (· * (Z c b : ZMod q)) (hϱ c hc)
    · simp [hlow c b hc]
  simp only [actSample, periodMatrix, borderMatrix, toBlocks_fromBlocks₁₁, fromBlocks_apply₁₂,
    of_apply, vecMul_add, vecMul_one, ← vecMul_vecMul, dotProduct_mulVec, hvals, Prod.map]

end SublatticeFamily

private theorem round_mulVec {ι : Type*} [Fintype ι] {s : Set ι} {y : ι → ℝ}
    (hy : ∀ a ∉ s, (round (y a) : ℝ) = y a) {T : Matrix ι ι ℤ} {b : ι}
    (hT : ∀ c ∈ s, T b c = 0) :
    (T.map (↑) *ᵥ y) b = (T *ᵥ fun c => round (y c)) b := by
  simp only [mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ s
  · simp [hT c hc]
  · simp [hy c hc]

/-- Block-shear periodicity for hybrid sample distributions (algebraic/distributional core of
Paper 4, Lemma 3.3).

For a valid sublattice family `F`, levels `l < i`, and an integer block-shear matrix `Z` supported
on `(l, i)`, the matrix `T = 1 + Zᵀ` is unimodular, preserves integrality on non-top coordinates
`{a | F.lev a ≠ k}`, and admits a re-randomization matrix `E ∈ BlockUnitri k n q` whose action
matches pushing forward any integer-supported coordinate measure `ν` along `T`. -/
theorem bind_sampleGiven_map_actSample {k n q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {F : SublatticeFamily n ι} (hF : F.Valid k) {l i : ℕ} (hl : l < i)
    (Z : Matrix ι ι ℤ) (hZ : ∀ a b, Z a b ≠ 0 → F.lev a = l ∧ F.lev b = i)
    {T : Matrix ι ι ℝ} (eT : T = 1 + (Z.map (↑))ᵀ) :
    T.det = 1 ∧
    (∀ y : ι → ℝ, (∀ a, F.lev a ≠ k → (round (y a) : ℝ) = y a) ↔
      ∀ a, F.lev a ≠ k → (round ((T *ᵥ y) a) : ℝ) = (T *ᵥ y) a) ∧
    ∃ E ∈ BlockUnitri k n q, ∀ (ν ν' : Measure (ι → ℝ)),
      (∀ᵐ y ∂ν, ∀ a, F.lev a ≠ k → (round (y a) : ℝ) = y a) →
      ν.map (T *ᵥ ·) = ν' →
      (ν.bind (F.sampleGiven k q)).map (actSample · E) = ν'.bind (F.sampleGiven k q) := by
  have hlow (a b) (ha : ¬F.lev a < k) : Z a b = 0 := by_contra fun h => by
    obtain ⟨h1, h2⟩ := hZ a b h
    have := hF.lev_le b
    omega
  have hsq : Z * Z = 0 := ext fun a b => Finset.sum_eq_zero fun c _ =>
    by_contra fun h => hl.ne <|
      (hZ c b (right_ne_zero_of_mul h)).1.symm.trans (hZ a c (left_ne_zero_of_mul h)).2
  have hinv : (1 + ((-Z).map (↑))ᵀ) * T = 1 := by
    have hcast : Z.map (Int.castRingHom ℝ) * Z.map (Int.castRingHom ℝ) = 0 := by
      rw [← Matrix.map_mul, hsq, Matrix.map_zero _ (map_zero _)]
    simpa [eT, add_mul, mul_add, Matrix.map_neg, ← transpose_mul] using hcast
  have hdet : T.det = 1 :=
    blockTriangular_det_one (fun a => OrderDual.toDual (F.lev a))
      fun a b (hle : F.lev a ≤ F.lev b) => by
      have hZb : Z b a = 0 := by_contra fun h => by
        obtain ⟨h1, h2⟩ := hZ b a h
        omega
      simp [eT, hZb]
  have hact {X : Matrix ι ι ℤ} (hX : ∀ a b, ¬F.lev a < k → X a b = 0) {y : ι → ℝ}
      (hy : ∀ a, F.lev a ≠ k → (round (y a) : ℝ) = y a) :
      (1 + (X.map (↑))ᵀ) *ᵥ y = y + fun b => ((Xᵀ *ᵥ fun c => round (y c)) b : ℝ) :=
    funext fun b => by
      rw [add_mulVec, one_mulVec, Pi.add_apply, ← transpose_map,
        round_mulVec (s := {c | F.lev c = k}) hy (fun c hc => hX c b (Eq.not_lt hc)), Pi.add_apply]
  have hinto {X : Matrix ι ι ℤ} (hX : ∀ a b, ¬F.lev a < k → X a b = 0) {y : ι → ℝ}
      (hy : ∀ a, F.lev a ≠ k → (round (y a) : ℝ) = y a) (a) (ha : F.lev a ≠ k) :
      (round (((1 + (X.map (↑))ᵀ) *ᵥ y) a) : ℝ) = ((1 + (X.map (↑))ᵀ) *ᵥ y) a := by
    rw [hact hX hy, Pi.add_apply, round_add_intCast, Int.cast_add, hy a ha]
  obtain ⟨w, hw⟩ := hF.exists_dual q
  refine ⟨hdet, fun y => ⟨fun hy => eT ▸ hinto hlow hy, fun hy => by
      simpa only [mulVec_mulVec, hinv, one_mulVec] using
        hinto (X := -Z) (fun a b ha => neg_eq_zero.2 (hlow a b ha)) hy⟩,
    F.periodMatrix k Z w, SublatticeFamily.periodMatrix_mem hl hZ, fun ν ν' hν himg => ?_⟩
  have hmeasT : Measurable (T *ᵥ ·) :=
    Measurable.of_eval fun a => Finset.measurable_sum _ fun b _ =>
      measurable_const.mul (measurable_pi_apply b)
  have hmeasAct : Measurable (actSample · (F.periodMatrix k Z w)) :=
    measurable_actSample.comp (measurable_id.prodMk measurable_const)
  rw [← himg, Measure.bind_map hmeasT.aemeasurable F.measurable_sampleGiven.aemeasurable,
    Measure.map_bind F.measurable_sampleGiven.aemeasurable hmeasAct.aemeasurable]
  refine Measure.bind_congr_right (hν.mono fun y hy => ?_)
  dsimp only
  rw [eT, hact hlow hy, hF.sampleGiven_add hw]
  exact Measure.map_congr ((Measure.quasiMeasurePreserving_fst.ae
    (ae_mem_uniformOn (Set.toFinite (F.blocks k q y)))).mono fun _ hϱ =>
      SublatticeFamily.actSample_periodMatrix hlow (F.blocks_eq_fiber y ▸ hϱ))

end SublatticePeriodicity

/-! ### Concrete non-vacuity checks -/

section ConcreteExamples

private example :
    let E : Matrix ((Fin 1 × Fin 2) ⊕ Unit) ((Fin 1 × Fin 2) ⊕ Unit) (ZMod 5) :=
      Matrix.fromBlocks 1 (.of fun a _ => if a.2 = 0 then 2 else 3) 0 1
    E ∈ BlockUnitri 1 2 5 ∧ E.det = 1 := by
  have hmem : borderMatrix (k := 1) (n := 2) (q := 5)
      (fun a => if a.2 = 0 then 2 else 3, 1) ∈ BlockUnitri 1 2 5 :=
    borderMatrix_mem (fun _ _ _ => rfl) _
  exact ⟨hmem, blockUnitri_det hmem⟩

private example :
    roundModQ (q := 5) ((((3 : ℕ) : ℝ) : AddCircle (5 : ℝ)) + incl (4 : ZMod 5)) = 2 := by
  rw [roundModQ_add_incl, roundModQ_coe, round_natCast]
  decide

private example :
    let F : SublatticeFamily 2 (Fin 2) :=
      ⟨fun i => if i = 0 then 0 else 1, fun _ => 0, fun _ r => if r = 0 then 1 else 0⟩
    F.Valid 1 := by
  refine ⟨fun i => by fin_cases i <;> decide,
    fun a b ha hb => by fin_cases a <;> fin_cases b <;> simp_all,
    fun a b hab _ => by fin_cases a <;> fin_cases b <;> simp_all,
    ⟨fun _ r => if r = 0 then 1 else 0,
      fun a ha => by fin_cases a <;> simp_all [dotProduct],
      fun a b hab ha hne => by fin_cases a <;> fin_cases b <;> simp_all⟩⟩

end ConcreteExamples

end Cslib.Crypto.LWE.AdaptiveHybrids
