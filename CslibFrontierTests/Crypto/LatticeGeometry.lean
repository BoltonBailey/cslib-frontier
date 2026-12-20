/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Crypto.Computational.Lattice.MinimaFiltration
import CslibFrontier.Crypto.Computational.Lattice.ShortestVector

/-!
# Tests for successive minima and shortest-vector problems

Witnesses on the standard lattice `ℤ²` in `Fin 2 → ℝ` with the supremum norm: its first minimum
and first successive minimum are `1`, so the attainment, Minkowski and `GapSVP` statements have
satisfiable hypotheses. Its rank is `2`, and the standard basis `![e₀, e₁]` solves `SIVP_1`. A
single nonzero vector is a `3/4`-reduced family, so the reduced-basis `SVP` bound applies with
factor `(√2)⁰ = 1`.

The standard basis also approximates the filtration by minima of `ℤ²` within `1`, so it solves
`SIVP_1`, `SMP_1`, `SVP_1` and `SAP_1` through `MinimaFiltration.IsSolution`; it does not within
`1/2`, and the lattice basis `![e₀, 5 e₀ + e₁]` does not within `1`. On `ℤ ⊂ ℝ` the
smoothing-filtration results apply at the smoothing parameter of `ℤ`.
-/

namespace CslibFrontierTests.Crypto.LatticeGeometry

open ZLattice Cslib.ForMathlib.ZLattice Cslib.Crypto

/-- The standard lattice `ℤ²` in `ℝ²` with the supremum norm. -/
private noncomputable abbrev stdLattice : Submodule ℤ (Fin 2 → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))

private theorem single_mem : (Pi.single 0 1 : Fin 2 → ℝ) ∈ stdLattice :=
  Submodule.subset_span ⟨0, by simp⟩

private theorem single_ne_zero : (Pi.single 0 1 : Fin 2 → ℝ) ≠ 0 := by
  simp

private theorem norm_single : ‖(Pi.single 0 1 : Fin 2 → ℝ)‖ = 1 := by
  rw [Pi.norm_single, norm_one]

private theorem stdLattice_ne_bot : stdLattice ≠ ⊥ :=
  (Submodule.ne_bot_iff _).2 ⟨_, single_mem, single_ne_zero⟩

/-- Nonzero vectors of `ℤ²` have supremum norm at least `1`. -/
private theorem one_le_norm {v : Fin 2 → ℝ} (hv : v ∈ stdLattice) (hv0 : v ≠ 0) : 1 ≤ ‖v‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
  obtain ⟨k, hk⟩ := ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ v).1 hv i
  simp only [Pi.basisFun_repr, algebraMap_int_eq, eq_intCast] at hk
  have hk0 : k ≠ 0 := by rintro rfl; simp_all
  calc (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    _ = ‖v i‖ := by rw [hk, Real.norm_eq_abs]
    _ ≤ ‖v‖ := norm_le_pi_norm v i

/-- The first minimum of `ℤ²` is `1`. -/
theorem minimum_stdLattice : minimum stdLattice = 1 :=
  le_antisymm (norm_single ▸ minimum_le_norm single_mem single_ne_zero)
    ((le_minimum_iff stdLattice_ne_bot).2 fun _ => one_le_norm)

example : successiveMinimum stdLattice 1 = 1 := by
  rw [successiveMinimum_one stdLattice stdLattice_ne_bot, minimum_stdLattice]

example : minimum stdLattice ≤ successiveMinimum stdLattice 2 :=
  minimum_le_successiveMinimum stdLattice stdLattice_ne_bot (by norm_num) (by simp)

example : 0 < minimum stdLattice := minimum_pos stdLattice_ne_bot

/-- Minkowski's bound in the supremum norm forces `det(ℤ²)^{1/2} ≥ 1`. -/
example : 1 ≤ covolume stdLattice ^ ((2 : ℝ)⁻¹) := by
  simpa [minimum_stdLattice] using minimum_le_covolume_rpow stdLattice

/-! ### Shortest-vector problems -/

theorem isSolution_single : SVP.IsSolution 1 stdLattice (Pi.single 0 1) :=
  ⟨single_mem, single_ne_zero, by rw [norm_single, minimum_stdLattice, one_mul]⟩

example : ∃ v, SVP.IsSolution 1 stdLattice v := SVP.exists_isSolution_one stdLattice_ne_bot

example {γ : ℝ} {v : Fin 2 → ℝ} (hv : SVP.IsSolution γ stdLattice v) : 1 ≤ γ := hv.one_le

/-- `(ℤ², 1)` is a YES instance and `(ℤ², 1/3)` a NO instance of `GapSVP_2`. -/
example : GapSVP.IsYes stdLattice 1 ∧ GapSVP.IsNo 2 stdLattice (1 / 3) := by
  simp only [GapSVP.IsYes, GapSVP.IsNo, minimum_stdLattice]
  norm_num

/-- The reduction accepts the YES instance and rejects the NO instance, using the `SVP_2`
solution `e₀`. -/
example : GapSVP.decideOfSVP 2 1 (Pi.single 0 1 : Fin 2 → ℝ) = true ∧
    GapSVP.decideOfSVP 2 (1 / 3) (Pi.single 0 1 : Fin 2 → ℝ) = false := by
  have hv := isSolution_single.mono (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨(GapSVP.isCorrect_decideOfSVP (by norm_num) hv 1).1 ?_,
    (GapSVP.isCorrect_decideOfSVP (by norm_num) hv (1 / 3)).2 ?_⟩
  · simp [GapSVP.IsYes, minimum_stdLattice]
  · simp only [GapSVP.IsNo, minimum_stdLattice]; norm_num

example : ¬ (GapSVP.IsYes stdLattice 1 ∧ GapSVP.IsNo 1 stdLattice 1) :=
  GapSVP.not_isYes_and_isNo le_rfl stdLattice 1

/-- `ℤ²` has rank `2`. -/
private theorem finrank_stdLattice : Module.finrank ℤ stdLattice = 2 := by
  rw [ZLattice.rank ℝ stdLattice, Module.finrank_fin_fun]

/-- The two standard basis vectors `![e₀, e₁]`, indexed by `Fin (finrank ℤ ℤ²)`, solve `SIVP_1`
on `ℤ²`. -/
example : SIVP.IsSolution 1 stdLattice
    ((![Pi.single 0 1, Pi.single 1 1] : Fin 2 → Fin 2 → ℝ) ∘ Fin.cast finrank_stdLattice) := by
  have he : (![Pi.single 0 1, Pi.single 1 1] : Fin 2 → Fin 2 → ℝ) =
      ⇑(Pi.basisFun ℝ (Fin 2)) := by
    funext i
    fin_cases i <;> simp
  have hmin : 1 ≤ successiveMinimum stdLattice (Module.finrank ℤ stdLattice) := by
    rw [finrank_stdLattice]
    calc (1 : ℝ) = minimum stdLattice := minimum_stdLattice.symm
      _ ≤ _ := minimum_le_successiveMinimum stdLattice stdLattice_ne_bot (by norm_num) (by simp)
  rw [he]
  refine ⟨(Pi.basisFun ℝ (Fin 2)).linearIndependent.comp _ (Fin.cast_injective _),
    fun _ => Submodule.subset_span ⟨_, rfl⟩, fun i => ?_⟩
  rw [one_mul]
  refine le_trans ?_ hmin
  simp [Pi.norm_single]

/-- A shortest vector of a full-rank lattice in the Euclidean plane solves `HSVP_{√2}`. -/
example {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology L] [IsZLattice ℝ L]
    {v : EuclideanSpace ℝ (Fin 2)} (hv : SVP.IsSolution 1 L v) :
    HSVP.IsSolution (Real.sqrt 2) L v := by
  simpa using hv.hsvp zero_le_one

/-! ### Reduced families -/

/-- A single vector is a `3/4`-reduced family: both conditions quantify over pairs of distinct
indices of `Fin 1`. -/
theorem isReduced_single (v : EuclideanSpace ℝ (Fin 2)) :
    Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4) ![v] :=
  ⟨fun i j hji => absurd hji (by omega), fun i j hij => absurd hij (by omega)⟩

/-- The reduced-family bound with `n = 0`: a nonzero vector is a shortest vector of its integer
span. -/
example {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    SVP.IsSolution 1 (Submodule.span ℤ (Set.range ![v])) v := by
  simpa using SVP.isSolution_of_isReduced (isReduced_single v) (by simpa using hv)

/-! ### Minima filtration -/

/-- The standard basis `![e₀, e₁]` of `ℤ²`, indexed by `Fin (finrank ℤ ℤ²)`. -/
private noncomputable abbrev stdBasis : Fin (Module.finrank ℤ stdLattice) → Fin 2 → ℝ :=
  ⇑(Pi.basisFun ℝ (Fin 2)) ∘ Fin.cast finrank_stdLattice

private theorem norm_stdBasis (i : Fin (Module.finrank ℤ stdLattice)) : ‖stdBasis i‖ = 1 := by
  simp [stdBasis, Pi.norm_single]

/-- The standard basis approximates the filtration by minima of `ℤ²` within `1`: every nonzero
lattice vector has norm at least `1`, the norm of both basis vectors. -/
theorem minimaFiltration_stdBasis : MinimaFiltration.IsSolution 1 stdLattice stdBasis := by
  refine ⟨(Pi.basisFun ℝ (Fin 2)).linearIndependent.comp _ (Fin.cast_injective _),
    fun _ ↦ Submodule.subset_span ⟨_, rfl⟩, fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  have hrange : Set.range stdBasis = Set.range (Pi.basisFun ℝ (Fin 2)) :=
    (finCongr finrank_stdLattice).surjective.range_comp _
  have htop : spanOfShort stdBasis (1 * ‖x‖) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin 2)).span_eq, ← hrange, spanOfShort]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨i, by rw [Set.mem_ofPred_eq, norm_stdBasis, one_mul]; exact one_le_norm hx hx0, rfl⟩
  rw [htop]
  exact Submodule.mem_top

example : SIVP.IsSolution 1 stdLattice stdBasis := minimaFiltration_stdBasis.sivp

example : SMP.IsSolution 1 stdLattice (stdBasis ∘ Equiv.refl _) :=
  minimaFiltration_stdBasis.smp (Equiv.refl _) fun i j _ ↦ by
    simp only [Equiv.refl_apply, norm_stdBasis, le_refl]

example (k : Fin (Module.finrank ℤ stdLattice)) : SVP.IsSolution 1 stdLattice (stdBasis k) :=
  minimaFiltration_stdBasis.svp k fun j ↦ by rw [norm_stdBasis, norm_stdBasis]

example : spanRank stdLattice = 2 := by
  rw [spanRank, IsZLattice.span_top, finrank_top, Module.finrank_fin_fun]

/-- Avoiding the line `ℝ e₀`, some standard basis vector solves `SAP_1`. -/
example : ∃ k, SAP.IsSolution 1 stdLattice (Submodule.span ℝ {Pi.single 0 1}) (stdBasis k) := by
  refine minimaFiltration_stdBasis.exists_sap fun h ↦ ?_
  have h1 : (Pi.single 1 1 : Fin 2 → ℝ) ∈ stdLattice := Submodule.subset_span ⟨1, by simp⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h h1)
  simpa using congrFun hc 1

/-- Within `1/2` the standard basis fails: no basis vector is short enough to span `e₀`. -/
example : ¬ MinimaFiltration.IsSolution (1 / 2) stdLattice stdBasis := fun h ↦ by
  have hbot : spanOfShort stdBasis (1 / 2 * ‖(Pi.single 0 1 : Fin 2 → ℝ)‖) = ⊥ := by
    rw [spanOfShort, Submodule.span_eq_bot]
    rintro _ ⟨i, hi, rfl⟩
    rw [Set.mem_ofPred_eq, norm_stdBasis, norm_single] at hi
    norm_num at hi
  have := h.mem_spanOfShort _ single_mem
  rw [hbot, Submodule.mem_bot] at this
  exact single_ne_zero this

/-- The lattice basis `![e₀, 5 e₀ + e₁]` of `ℤ²`, indexed by `Fin (finrank ℤ ℤ²)`. -/
private noncomputable abbrev skewBasis : Fin (Module.finrank ℤ stdLattice) → Fin 2 → ℝ :=
  ![Pi.single 0 1, 5 • Pi.single 0 1 + Pi.single 1 1] ∘ Fin.cast finrank_stdLattice

/-- The basis `![e₀, 5 e₀ + e₁]` of `ℤ²` does not approximate its filtration by minima within `1`:
`e₁` has norm `1`, but `e₀` is the only basis vector of norm at most `1`. -/
example : ¬ MinimaFiltration.IsSolution 1 stdLattice skewBasis := fun h ↦ by
  have he₁ : (Pi.single 1 1 : Fin 2 → ℝ) ∈ stdLattice := Submodule.subset_span ⟨1, by simp⟩
  have hnorm : ‖(Pi.single 1 1 : Fin 2 → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
  have hle : spanOfShort skewBasis (1 * ‖(Pi.single 1 1 : Fin 2 → ℝ)‖) ≤
      Submodule.span ℝ {Pi.single 0 1} := by
    rw [spanOfShort, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [Set.mem_ofPred_eq, hnorm, one_mul] at hi
    obtain ⟨i, hi'⟩ := i
    rw [finrank_stdLattice] at hi'
    interval_cases i
    · exact Submodule.mem_span_singleton_self _
    · exfalso
      have h0 := norm_le_pi_norm (skewBasis ⟨1, by rw [finrank_stdLattice]; norm_num⟩) 0
      simp only [skewBasis, Function.comp_apply] at hi h0
      simp at hi h0
      linarith
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle (h.mem_spanOfShort _ he₁))
  simpa using congrFun hc 1

/-! ### Smoothing filtration on `ℤ ⊂ ℝ` -/

section Smoothing

variable {ε : ℝ} (hε : 0 < ε)
include hε

example : (1 : ℝ) ∈ smoothTerm ε intLatticeReal (smoothingParameter intLatticeReal ε) :=
  mem_smoothTerm hε ((mem_intLatticeReal_iff 1).2 ⟨1, by simp⟩) (by simp)

example : smoothTerm ε intLatticeReal (smoothingParameter intLatticeReal ε) = intLatticeReal :=
  smoothTerm_eq_self intLatticeReal hε le_rfl

example : smoothingMinimum ε intLatticeReal 0 ≤
    smoothingParameter intLatticeReal ε * successiveMinimum intLatticeReal 0 :=
  smoothingMinimum_le intLatticeReal hε (Nat.zero_le _)

example : smoothingMinimum ε intLatticeReal 1 ≤
    smoothingParameter intLatticeReal ε * successiveMinimum intLatticeReal 1 :=
  smoothingMinimum_le intLatticeReal hε (by simp)

example : smoothingMinimum ε intLatticeReal 1 ≤ smoothingParameter intLatticeReal ε := by
  simpa using smoothingMinimum_le_smoothingParameter intLatticeReal hε

end Smoothing

end CslibFrontierTests.Crypto.LatticeGeometry
