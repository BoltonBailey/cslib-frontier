/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.MidpointGrid
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import CslibFrontier.Foundations.MeasureTheory.ProbabilityMeasure.RandomImage
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Systems of laws on midpoint grids

In the proof of Lemma 6.4 of [OpenAI2026HamiltonianPermanent], one takes laws of
admissible midpoint grids compatible under fixing coordinates uniformly at random.
Here we construct such laws and minimize the sum of their geometrically weighted variances.

## Main definitions

* `MidpointGrid` is the space of admissible distance tables with all formal midpoints.
* `midpointSystems` imposes permutation symmetry and consistency under coordinate fixing.
* `MidpointGrid.variance` is the expected squared distance between independent uniform words.

## Main results

* `integral_eq_expect_fixBlock` computes a continuous observable by fixing a whole block.
* `PowerRealizable.exists_minimizing_midpointSystem` supplies a minimizer for which no
  simultaneous decrease of all variances can be strict at even one coordinate.

## References

* [OpenAI2026HamiltonianPermanent], proof of Lemma 6.4.
-/

public noncomputable section

open MeasureTheory MeasureTheory.ProbabilityMeasure Topology
open scoped NNReal BigOperators

namespace Cslib.CAT0.HadamardClass

variable {A : Type*} {M : HadamardClass} {d : A → A → ℝ} {a b : A}

/-- A realizable table on words and their midpoint terms with the prescribed linked lengths. -/
abbrev MidpointGrid (M : HadamardClass) (d : A → A → ℝ) (a b : A) (n : ℕ) :=
  ↥(M.midpointTermTables (M.midpointPowerTables d a b n))

local instance [Finite A] {n : ℕ} : CompactSpace (M.MidpointGrid d a b n) :=
  isCompact_iff_compactSpace.mp
    (isCompact_midpointTermTables M (isCompact_midpointPowerTables M d a b n))

namespace MidpointGrid

/-- Relabel the coordinates of a grid by a permutation. -/
@[expose] def permute {n : ℕ} (π : Equiv.Perm (Fin n)) :
    C(M.MidpointGrid d a b n, M.MidpointGrid d a b n) where
  toFun t :=
    let grid := t.property.2.1
    ⟨pullMidpointTable (fun x => .of (x ∘ π)) t.val,
      pullMidpointTable_mem t.property (fun x => .of (x ∘ π)) <|
        ⟨grid.1.comp (fun x => x ∘ π), fun x y hxy =>
          (grid.2 _ _ (fun i => hxy (π i))).trans <| congrArg Real.sqrt
            (Equiv.sum_comp π (fun i => midpointLinkLength d a b (x i) (y i) ^ 2))⟩⟩
  continuous_toFun := (continuous_pullMidpointTable _ |>.comp continuous_subtypeVal).subtype_mk _

/-- Fix the first coordinate at a given letter and retain the tail of the word. -/
@[expose] def fixFirst {n : ℕ} (s : Option A) :
    C(M.MidpointGrid d a b (n + 1), M.MidpointGrid d a b n) where
  toFun t :=
    let grid := t.property.2.1
    let slice (x : Fin n → Option A) : Fin (n + 1) → Option A := Fin.cons s x
    ⟨pullMidpointTable (fun x => .of (slice x)) t.val,
      pullMidpointTable_mem (L := M.midpointPowerTables d a b n) t.property
        (fun x => .of (slice x)) ⟨grid.1.comp slice, fun x y hxy => by
        have linked := grid.2
        have hs : MidpointLinked a b s s := MidpointLinked.refl s
        have he := linked (Fin.cons s x) (Fin.cons s y) (Fin.forall_fin_succ.mpr ⟨hs, hxy⟩)
        -- A constant word has zero distance to itself in any realized table.
        have hz : midpointLinkLength d a b s s = 0 := by
          have hc := linked (fun _ => s) (fun _ => s) (fun _ => hs)
          obtain ⟨Y, _, f, _, hf⟩ := grid.1
          have hl := (hf (fun _ => s) (fun _ => s)).trans hc
          rw [dist_self, powTable, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, eq_comm, Real.sqrt_eq_zero (by positivity)] at hl
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hl).resolve_left (by positivity))
        simpa [powTable, Fin.sum_univ_succ, hz] using he⟩⟩
  continuous_toFun := (continuous_pullMidpointTable _ |>.comp continuous_subtypeVal).subtype_mk _

/-- Restrict a grid to a slice at a whole block of specified letters, in order. -/
@[expose] def fixBlock (n : ℕ) :
    (j : ℕ) → (Fin j → Option A) → C(M.MidpointGrid d a b (n + j), M.MidpointGrid d a b n)
  | 0, _ => ContinuousMap.id _
  | j + 1, u => (fixBlock n j (Fin.tail u)).comp (fixFirst (u 0))

end MidpointGrid

namespace MidpointGrid

variable [Fintype A]

/-- Uniform weights on a nonempty finite set have total mass one. -/
theorem uniform_sum {I : Type*} [Fintype I] [Nonempty I] :
    (∑ _ : I, (Fintype.card I : ℝ≥0)⁻¹) = 1 := by
  simp [nsmul_eq_mul, Fintype.card_ne_zero]

/-- Average a grid law over all permutations of its coordinates. -/
private def symmetrize (n : ℕ) :
    C(ProbabilityMeasure (M.MidpointGrid d a b n), ProbabilityMeasure (M.MidpointGrid d a b n)) :=
  randomImage _ uniform_sum (fun π => permute π)

/-- Restrict a random grid to a slice by fixing its first coordinate uniformly. -/
def restrictFirst (n : ℕ) :
    C(ProbabilityMeasure (M.MidpointGrid d a b (n + 1)),
      ProbabilityMeasure (M.MidpointGrid d a b n)) :=
  randomImage _ uniform_sum fixFirst

/-- Event probabilities of a uniformly fixed slice are the average of the preimage probabilities. -/
theorem restrictFirst_apply (n : ℕ)
    (μ : ProbabilityMeasure (M.MidpointGrid d a b (n + 1)))
    {s : Set (M.MidpointGrid d a b n)} (hs : MeasurableSet s) :
    restrictFirst n μ s = ∑ z : Option A,
      (Fintype.card (Option A) : ℝ≥0)⁻¹ * μ (fixFirst z ⁻¹' s) :=
  randomImage_apply _ _ _ _ hs

/-- Invariance under all permutations of the coordinates. -/
@[expose] def Symmetric {n : ℕ} (μ : ProbabilityMeasure (M.MidpointGrid d a b n)) : Prop :=
  ∀ π : Equiv.Perm (Fin n), μ.map (permute π) = μ

omit [Fintype A] in
private theorem permute_permute {n : ℕ} (π σ : Equiv.Perm (Fin n))
    (t : M.MidpointGrid d a b n) : permute π (permute σ t) = permute (π * σ) t := by
  have e : (FreeMagma.map (fun x : Fin n → Option A => x ∘ σ)).comp
      (FreeMagma.map (fun x => x ∘ π)) = FreeMagma.map (fun x => x ∘ (π * σ)) :=
    FreeMagma.hom_ext rfl
  exact Subtype.ext (funext fun p => funext fun q => congrArg₂ t.val (DFunLike.congr_fun e p)
    (DFunLike.congr_fun e q))

/-- Uniformly permuting a grid makes its law permutation invariant. -/
private theorem symmetric_symmetrize (n : ℕ) (μ : ProbabilityMeasure (M.MidpointGrid d a b n)) :
    Symmetric (symmetrize n μ) := by
  intro π
  apply ProbabilityMeasure.eq_of_forall_apply_eq
  intro s hs
  rw [ProbabilityMeasure.map_apply _ (permute π).continuous.measurable.aemeasurable hs]
  unfold symmetrize
  rw [randomImage_apply _ _ _ _ ((permute π).continuous.measurable hs),
    randomImage_apply _ _ _ _ hs]
  have pre (σ : Equiv.Perm (Fin n)) : permute σ ⁻¹' (permute π ⁻¹' s) = permute (π * σ) ⁻¹' s := by
    ext t
    exact congrArg (· ∈ s) (permute_permute π σ t) |> eq_iff_iff.mp
  simp_rw [pre]
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun σ =>
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0)⁻¹ * μ (permute σ ⁻¹' s))

omit [Fintype A] in
private theorem permute_fixFirst {n : ℕ} (π : Equiv.Perm (Fin n))
    (s : Option A) (t : M.MidpointGrid d a b (n + 1)) :
    permute π (fixFirst s t) =
      fixFirst s (permute (Equiv.Perm.decomposeFin.symm (0, π)) t) := by
  let σ := Equiv.Perm.decomposeFin.symm (0, π)
  have e : (FreeMagma.map (Fin.cons s)).comp (FreeMagma.map (fun x : Fin n → Option A => x ∘ π)) =
      (FreeMagma.map (fun y => y ∘ σ)).comp (FreeMagma.map (Fin.cons s)) := by
    apply FreeMagma.hom_ext
    funext x
    change FreeMagma.of (Fin.cons s (x ∘ π)) = FreeMagma.of ((Fin.cons s x) ∘ σ)
    congr 1
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [σ]
  exact Subtype.ext (funext fun p => funext fun q => congrArg₂ t.val (DFunLike.congr_fun e p)
    (DFunLike.congr_fun e q))

/-- Uniform coordinate fixing preserves permutation invariance on the retained coordinates. -/
private theorem Symmetric.restrictFirst {n : ℕ}
    {μ : ProbabilityMeasure (M.MidpointGrid d a b (n + 1))} (hμ : Symmetric μ) :
    Symmetric (restrictFirst n μ) := by
  intro π
  apply ProbabilityMeasure.eq_of_forall_apply_eq
  intro s hs
  rw [ProbabilityMeasure.map_apply _ (permute π).continuous.measurable.aemeasurable hs]
  unfold HadamardClass.MidpointGrid.restrictFirst
  rw [randomImage_apply _ _ _ _ ((permute π).continuous.measurable hs),
    randomImage_apply _ _ _ _ hs]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  let σ := Equiv.Perm.decomposeFin.symm (0, π)
  have e : fixFirst u ⁻¹' (permute π ⁻¹' s) = permute σ ⁻¹' (fixFirst u ⁻¹' s) := by
    ext t
    exact eq_iff_iff.mp (congrArg (· ∈ s) (permute_fixFirst π u t))
  rw [e, ← ProbabilityMeasure.map_apply _ (permute σ).continuous.measurable.aemeasurable
    ((fixFirst u).continuous.measurable hs), hμ σ]

end MidpointGrid

/-- The systems of grid laws which are permutation invariant and consistent under
uniform coordinate fixing at every dimension. -/
@[expose] def midpointSystems [Fintype A] (M : HadamardClass) (d : A → A → ℝ) (a b : A) :
    Set (∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)) :=
  {μ | ∀ n, MidpointGrid.Symmetric (μ n) ∧ MidpointGrid.restrictFirst n (μ (n + 1)) = μ n}

open MidpointGrid in
/-- A property holding almost surely in a system holds after each fixed-letter restriction.
Every letter has positive mass in the uniform mixture defining consistency. -/
theorem ae_fixFirst_of_mem [Fintype A]
    {μ : ∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)} (hμ : μ ∈ M.midpointSystems d a b)
    {n : ℕ} {P : M.MidpointGrid d a b n → Prop} (hP : ∀ᵐ t ∂(μ n : Measure _), P t)
    (z : Option A) : ∀ᵐ t ∂(μ (n + 1) : Measure _), P (fixFirst z t) := by
  rw [← (hμ n).2] at hP
  unfold restrictFirst at hP
  rw [randomImage_toMeasure, ae_finsetSum_measure_iff] at hP
  have hz := hP z (Finset.mem_univ z)
  rw [Measure.ae_smul_measure_iff (by simp)] at hz
  exact ae_of_ae_map (fixFirst z).continuous.measurable.aemeasurable hz

open MidpointGrid in
/-- Every continuous observable on a consistent system can be evaluated one dimension
higher by choosing the fixed letter uniformly. -/
private theorem integral_eq_expect_fixFirst [Fintype A]
    {μ : ∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)} (hμ : μ ∈ M.midpointSystems d a b)
    (n : ℕ) (F : C(M.MidpointGrid d a b n, ℝ)) :
    ∫ t, F t ∂(μ n : Measure _) =
      𝔼 z : Option A, ∫ t, F (fixFirst z t) ∂(μ (n + 1) : Measure _) := by
  rw [← (hμ n).2]
  unfold restrictFirst
  rw [integral_randomImage]
  simp [Finset.expect, NNRat.smul_def, ← Finset.mul_sum, mul_add]

open MidpointGrid in
/-- Restricting a uniformly chosen block of any finite length gives the lower-dimensional
law on every continuous observable. -/
theorem integral_eq_expect_fixBlock [Fintype A]
    {μ : ∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)} (hμ : μ ∈ M.midpointSystems d a b)
    (n j : ℕ) (F : C(M.MidpointGrid d a b n, ℝ)) :
    ∫ t, F t ∂(μ n : Measure _) =
      𝔼 u : Fin j → Option A, ∫ t, F (fixBlock n j u t) ∂(μ (n + j) : Measure _) := by
  induction j with
  | zero => simp [fixBlock]
  | succ j ih =>
    rw [ih]
    let H (z : Option A) (u : Fin j → Option A) := ∫ t,
      F (fixBlock n j u (fixFirst z t)) ∂(μ (n + (j + 1)) : Measure _)
    calc
      _ = 𝔼 u, 𝔼 z, H z u := Finset.expect_congr rfl fun u _ =>
        integral_eq_expect_fixFirst hμ (n + j) (F.comp (fixBlock n j u))
      _ = 𝔼 z, 𝔼 u, H z u := Finset.expect_comm _ _ _
      _ = 𝔼 p : Option A × (Fin j → Option A), H p.1 p.2 :=
        (Finset.expect_product' Finset.univ Finset.univ H).symm
      _ = _ := Fintype.expect_equiv (Fin.consEquiv (fun _ => Option A)) _ _ fun p => by
        simp only [fixBlock, Fin.consEquiv_apply, Fin.tail_cons, Nat.add_eq, Fin.cons_zero,
          ContinuousMap.comp_apply, H]
        rfl

open MidpointGrid in
/-- Compatible permutation-invariant laws on the partially prescribed midpoint grids
form a nonempty compact set. Finite segments are obtained by permuting the top grid and
restricting downwards. Compactness of the laws then supplies all dimensions at once. -/
private theorem PowerRealizable.compact_midpointSystems [Fintype A] (h : M.PowerRealizable d)
    (a b : A) :
    IsCompact (M.midpointSystems d a b) ∧ (M.midpointSystems d a b).Nonempty := by
  classical
  let G := M.MidpointGrid d a b
  let L := fun n => ProbabilityMeasure (G n)
  let (n : ℕ) : T2Space (L n) := ProbabilityMeasure.t2Space (G n)
  let g (n : ℕ) : G n := (h.nonempty_midpointTermTables a b n).to_subtype.some
  let init (n : ℕ) : L n := (Measure.dirac (g n)).toProbabilityMeasure
  let C (N : ℕ) : Set (∀ n, L n) := {μ | ∀ i < N, Symmetric (μ i) ∧
    restrictFirst i (μ (i + 1)) = μ i}
  have closed (N : ℕ) : IsClosed (C N) := by
    simp only [C, MidpointGrid.Symmetric, Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      (isClosed_iInter fun π => isClosed_eq
        ((ProbabilityMeasure.continuous_map (permute π).continuous).comp (continuous_apply i))
        (continuous_apply i)).inter (isClosed_eq
          ((restrictFirst i).continuous.comp (continuous_apply (i + 1))) (continuous_apply i))
  have segment (N : ℕ) (ν : L N) (hν : Symmetric ν) : ∃ μ ∈ C N, μ N = ν := by
    induction N with
    | zero => exact ⟨Function.update init 0 ν, by simp [C], Function.update_self ..⟩
    | succ N ih =>
      obtain ⟨μ, hμ, htop⟩ := ih (restrictFirst N ν) (hν.restrictFirst)
      refine ⟨Function.update μ (N + 1) ν, ?_, Function.update_self ..⟩
      intro i hi
      by_cases e : i = N
      · subst i
        simpa [Function.update_of_ne (show N ≠ N + 1 by omega), htop] using
          And.intro (hν.restrictFirst) (rfl : restrictFirst N ν = _)
      · simpa [Function.update_of_ne (show i ≠ N + 1 by omega),
          Function.update_of_ne (show i + 1 ≠ N + 1 by omega)] using hμ i (by omega)
  have mono : Antitone C := fun _ _ hNM _ hμ i hi => hμ i (lt_of_lt_of_le hi hNM)
  have eqn : M.midpointSystems d a b = ⋂ N, C N := by
    ext μ
    exact ⟨fun hμ => Set.mem_iInter.mpr fun _ i _ => hμ i,
      fun hμ i => Set.mem_iInter.mp hμ (i + 1) i (Nat.lt_succ_self _)⟩
  rw [eqn]
  exact ⟨(isClosed_iInter closed).isCompact,
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C mono.directed_ge
      (fun N => (segment N (symmetrize N (init N)) (symmetric_symmetrize N (init N))).elim
        fun μ hμ => ⟨μ, hμ.1⟩) (fun N => (closed N).isCompact) closed⟩

namespace MidpointGrid

variable [Fintype A]

/-- Mean squared distance of two independent uniform words in a grid. -/
@[expose] def pairVariance (n : ℕ) : C(M.MidpointGrid d a b n, ℝ) where
  toFun t := 𝔼 x, 𝔼 y, t.val (.of x) (.of y) ^ 2
  continuous_toFun := by
    simp only [Finset.expect, NNRat.smul_def]
    apply continuous_const.mul
    apply continuous_finsetSum
    intro x _
    apply continuous_const.mul
    apply continuous_finsetSum
    intro y _
    apply Continuous.pow
    apply (continuous_apply (FreeMagma.of y)).comp
    exact (continuous_apply (FreeMagma.of x)).comp continuous_subtypeVal

/-- The expected pair variance in the law of an admissible grid. -/
@[expose] def variance {n : ℕ} (μ : ProbabilityMeasure (M.MidpointGrid d a b n)) : ℝ :=
  ∫ t : M.MidpointGrid d a b n, pairVariance n t ∂(μ : Measure _)

private theorem variance_bounds (d : A → A → ℝ) (a b : A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (μ : ProbabilityMeasure (M.MidpointGrid d a b n)),
        0 ≤ variance μ ∧ variance μ ≤ n * C := by
  classical
  let B := ∑ z : Option A, midpointLinkLength d a b z (some a) ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨4 * B, by positivity, fun n μ => ?_⟩
  have bound (t : M.MidpointGrid d a b n) (x y : Fin n → Option A) :
      t.val (.of x) (.of y) ^ 2 ≤ n * (4 * B) := by
    let o : Fin n → Option A := fun _ => some a
    obtain ⟨Y, _, f, _, hf⟩ := t.property.1
    have anchor (w : Fin n → Option A) : dist (f (.of w)) (f (.of o)) ^ 2 ≤ n * B := by
      have linked (i : Fin n) : MidpointLinked a b (w i) (o i) := by
        cases w i with
        | none => exact Or.inl rfl
        | some _ => trivial
      have he := t.property.2.1.2 w o linked
      dsimp only at he
      rw [hf, he, powTable, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simpa only [o, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B] using
        Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
        Finset.single_le_sum (f := fun z : Option A => midpointLinkLength d a b z (some a) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (w i)))
    rw [← hf]
    have htri := dist_triangle (f (.of x)) (f (.of o)) (f (.of y))
    rw [dist_comm (f (.of o))] at htri
    have hs := pow_le_pow_left₀ dist_nonneg htri 2
    nlinarith [anchor x, anchor y, sq_nonneg (dist (f (.of x)) (f (.of o)) -
      dist (f (.of y)) (f (.of o)))]
  have hn (t : M.MidpointGrid d a b n) : 0 ≤ pairVariance n t :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hu (t : M.MidpointGrid d a b n) : pairVariance n t ≤ n * (4 * B) :=
    Finset.expect_le Finset.univ_nonempty fun x _ =>
      Finset.expect_le Finset.univ_nonempty fun y _ => bound t x y
  refine ⟨integral_nonneg hn, ?_⟩
  simpa [variance] using integral_mono
    ((pairVariance n).continuous.integrable_of_hasCompactSupport (μ := (μ : Measure _))
      (HasCompactSupport.of_compactSpace _)) (integrable_const _) hu

end MidpointGrid

open MidpointGrid in
/-- A consistent law minimizes the paper's geometrically weighted sum of variances.
Every consistent law with coordinatewise smaller or equal variances has exactly the
same variance in each dimension. -/
theorem PowerRealizable.exists_minimizing_midpointSystem [Fintype A] (h : M.PowerRealizable d)
    (a b : A) :
    ∃ μ ∈ M.midpointSystems d a b,
      IsMinOn (fun ν => ∑' n : ℕ, (1 / 2 : ℝ) ^ n * variance (ν n))
        (M.midpointSystems d a b) μ ∧
      ∀ ν ∈ M.midpointSystems d a b, (∀ n, variance (ν n) ≤ variance (μ n)) →
        ∀ n, variance (ν n) = variance (μ n) := by
  let G := M.MidpointGrid d a b
  let F (n : ℕ) (μ : ∀ i, ProbabilityMeasure (G i)) := (1 / 2 : ℝ) ^ n * variance (μ n)
  obtain ⟨C, _, hb⟩ := MidpointGrid.variance_bounds (M := M) d a b
  have hsum : Summable (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n * C) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ))
      (by norm_num)).mul_right C
  have hbnd (n μ) : ‖F n μ‖ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ n * C := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hb n (μ n)).1)]
    calc
      _ ≤ (1 / 2 : ℝ) ^ n * (n * C) := mul_le_mul_of_nonneg_left (hb n (μ n)).2 (by positivity)
      _ = _ := by ring
  have cont (n : ℕ) : Continuous (F n) := continuous_const.mul
    ((ProbabilityMeasure.continuous_integral_of_compactSpace (pairVariance n :
      C(G n, ℝ))).comp (continuous_apply n))
  have summableF (μ) : Summable (fun n => F n μ) :=
    hsum.of_norm_bounded (fun n => hbnd n μ)
  obtain ⟨hc, hne⟩ := h.compact_midpointSystems a b
  obtain ⟨μ, hμ, hmin⟩ := hc.exists_isMinOn hne (continuous_tsum cont hsum hbnd).continuousOn
  refine ⟨μ, hμ, hmin, fun ν hν hle n => (hle n).antisymm ?_⟩
  by_contra! hlt
  have lt := (summableF ν).tsum_lt_tsum (g := fun k => F k μ)
    (fun k => mul_le_mul_of_nonneg_left (hle k) (by positivity))
    (mul_lt_mul_of_pos_left hlt (by positivity) : F n ν < F n μ) (summableF μ)
  exact lt.not_ge (isMinOn_iff.mp hmin ν hν)

end Cslib.CAT0.HadamardClass
