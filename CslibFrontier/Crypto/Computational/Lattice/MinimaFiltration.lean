/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingFiltration

/-!
# Minima filtration, smoothing filtration, `SMP` and `SAP`

Lattice search problems from Section 1 and Definition 3.8 of the second paper of
`anthropics/formal-math/lattices` (*Approximate search SVP reduces to SIS and SIVP and, quantumly,
to LWE and GapSVP*), stated on a `ℤ`-submodule `L` of a real normed space like the problems of
`CslibFrontier/Crypto/Computational/Lattice/ShortestVector.lean`:

* `SMP_γ`, the successive minima problem: `n = rank L` linearly independent vectors of `L` with
  `‖v i‖ ≤ γ · λ_{i+1}(L)` (`Cslib.Crypto.SMP.IsSolution`);
* `SAP_γ`, the subspace avoiding problem: a vector of `L` outside a real subspace `S` that is
  shortest up to the factor `γ` among the vectors of `L` outside `S`
  (`Cslib.Crypto.SAP.IsSolution`);
* approximating the filtration by minima within `γ` (Definition 1.2): `n` linearly independent
  vectors of `L` such that every `x ∈ L` is a real combination of those of norm at most `γ · ‖x‖`
  (`Cslib.Crypto.MinimaFiltration.IsSolution`);
* approximating the smoothing filtration within `γ` (Definition 3.8): `n` linearly independent
  vectors of `L` such that for every `s > 0` the filtration term `L_(s)`
  (`Cslib.ForMathlib.ZLattice.smoothTerm`) lies in the real span of those of norm at most `γ · s`
  (`Cslib.Crypto.SmoothingFiltration.IsSolution`).

As the paper notes after Definition 1.2, a minima-filtration solution solves the other problems:
a shortest vector outside a subspace solves `SAP_γ` (`Cslib.Crypto.MinimaFiltration.IsSolution.sap`,
`Cslib.Crypto.MinimaFiltration.IsSolution.exists_sap`) and a shortest vector overall solves `SVP_γ`
(`Cslib.Crypto.MinimaFiltration.IsSolution.svp`) in any real normed space; on a full-rank lattice,
at least `i` of its vectors have norm at most `γ · λ_i(L)`
(`Cslib.Crypto.MinimaFiltration.IsSolution.le_card_filter`), so all of them solve `SIVP_γ` and
sorted by norm they solve `SMP_γ`. A smoothing-filtration solution within `γ` is a minima-filtration
solution within `γ · η_ε(ℤ)` (`Cslib.Crypto.SmoothingFiltration.IsSolution.minimaFiltration`),
because every `x ∈ L` lies in `L_(s)` for `s = η_ε(ℤ) · ‖x‖`
(`Cslib.ForMathlib.ZLattice.mem_smoothTerm`).

These are predicates on a single lattice, with no encoding and no running-time bound.

## Main definitions

* `Cslib.Crypto.spanOfShort`: the real span of the members of a family of norm at most `r`.
* `Cslib.Crypto.SMP.IsSolution`, `Cslib.Crypto.SAP.IsSolution`: solutions of `SMP_γ` and `SAP_γ`.
* `Cslib.Crypto.MinimaFiltration.IsSolution`: approximations of the filtration by minima.
* `Cslib.Crypto.SmoothingFiltration.IsSolution`: approximations of the smoothing filtration.

## Main results

* `Cslib.Crypto.MinimaFiltration.IsSolution.le_card_filter`: at least `i` of the vectors have norm
  at most `γ · λ_i(L)`.
* `Cslib.Crypto.MinimaFiltration.IsSolution.sivp`, `Cslib.Crypto.MinimaFiltration.IsSolution.smp`,
  `Cslib.Crypto.MinimaFiltration.IsSolution.svp`, `Cslib.Crypto.MinimaFiltration.IsSolution.sap`,
  `Cslib.Crypto.MinimaFiltration.IsSolution.exists_sap`: minima-filtration solutions solve
  `SIVP_γ`, `SMP_γ`, `SVP_γ` and `SAP_γ`.
* `Cslib.Crypto.SmoothingFiltration.IsSolution.minimaFiltration`: smoothing filtration within `γ`
  implies minima filtration within `γ · η_ε(ℤ)`.

## References

* The second paper of the `anthropics/formal-math/lattices` collection, *Approximate search SVP
  reduces to SIS and SIVP and, quantumly, to LWE and GapSVP* (Sections 1 and 3), and its Lean
  statements
  [P02.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/P02.lean)
  (Apache-2.0); the statements here are restated on this library's lattice API, and the proofs are
  new.
* [D. Micciancio and S. Goldwasser, *Complexity of Lattice Problems: A Cryptographic
  Perspective*][MicciancioGoldwasser2002]
-/

public section

open Cslib.ForMathlib.ZLattice

namespace Cslib.Crypto

open ZLattice Module

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real span of the members of the family `v` of norm at most `r`. -/
@[expose] def spanOfShort {ι : Type*} (v : ι → E) (r : ℝ) : Submodule ℝ E :=
  Submodule.span ℝ (v '' {i | ‖v i‖ ≤ r})

theorem spanOfShort_mono {ι : Type*} (v : ι → E) {r r' : ℝ} (h : r ≤ r') :
    spanOfShort v r ≤ spanOfShort v r' :=
  Submodule.span_mono (Set.image_mono fun _ hi ↦ le_trans hi h)

/-- `v` solves the successive minima problem `SMP_γ` on `L`: its `n = rank L` vectors are linearly
independent vectors of `L` with `‖v i‖ ≤ γ · λ_{i+1}(L)`. -/
structure SMP.IsSolution (γ : ℝ) (L : Submodule ℤ E) (v : Fin (finrank ℤ L) → E) : Prop where
  /-- The vectors are linearly independent over `ℝ`. -/
  linearIndependent : LinearIndependent ℝ v
  /-- Every vector lies in `L`. -/
  mem : ∀ i, v i ∈ L
  /-- The `i`-th vector is within the factor `γ` of the `(i + 1)`-th successive minimum. -/
  norm_le : ∀ i : Fin (finrank ℤ L), ‖v i‖ ≤ γ * successiveMinimum L ((i : ℕ) + 1)

/-- `v` solves the subspace avoiding problem `SAP_γ` on `(L, S)`: it is a vector of `L` outside the
real subspace `S`, and `‖v‖ ≤ γ · ‖y‖` for every vector `y` of `L` outside `S`. -/
structure SAP.IsSolution (γ : ℝ) (L : Submodule ℤ E) (S : Submodule ℝ E) (v : E) : Prop where
  /-- The solution is a vector of `L`. -/
  mem : v ∈ L
  /-- The solution lies outside `S`. -/
  not_mem : v ∉ S
  /-- The solution is shortest outside `S` up to the factor `γ`. -/
  norm_le : ∀ y ∈ L, y ∉ S → ‖v‖ ≤ γ * ‖y‖

/-- `v` approximates the filtration by minima of `L` within `γ`: its `n = rank L` vectors are
linearly independent vectors of `L`, and every `x ∈ L` is a real combination of those of norm at
most `γ · ‖x‖`. -/
structure MinimaFiltration.IsSolution (γ : ℝ) (L : Submodule ℤ E)
    (v : Fin (finrank ℤ L) → E) : Prop where
  /-- The vectors are linearly independent over `ℝ`. -/
  linearIndependent : LinearIndependent ℝ v
  /-- Every vector lies in `L`. -/
  mem : ∀ i, v i ∈ L
  /-- Every lattice vector `x` lies in the span of the vectors of norm at most `γ · ‖x‖`. -/
  mem_spanOfShort : ∀ x ∈ L, x ∈ spanOfShort v (γ * ‖x‖)

namespace MinimaFiltration.IsSolution

variable {γ : ℝ} {L : Submodule ℤ E} {v : Fin (finrank ℤ L) → E}

/-- Enlarging the factor `γ` preserves minima-filtration solutions. -/
theorem mono (hv : MinimaFiltration.IsSolution γ L v) {γ' : ℝ} (hγ : γ ≤ γ') :
    MinimaFiltration.IsSolution γ' L v :=
  ⟨hv.linearIndependent, hv.mem, fun x hx ↦ spanOfShort_mono v
    (mul_le_mul_of_nonneg_right hγ (norm_nonneg x)) (hv.mem_spanOfShort x hx)⟩

/-- Every lattice vector `y` outside a subspace `S` is matched by a vector of `v` outside `S` of
norm at most `γ · ‖y‖`. -/
private theorem exists_not_mem_norm_le (hv : MinimaFiltration.IsSolution γ L v)
    {S : Submodule ℝ E} {y : E} (hy : y ∈ L) (hyS : y ∉ S) :
    ∃ j, v j ∉ S ∧ ‖v j‖ ≤ γ * ‖y‖ := by
  by_contra! h
  refine hyS (Submodule.span_le.2 ?_ (hv.mem_spanOfShort y hy))
  rintro _ ⟨j, hj, rfl⟩
  by_contra hjS
  exact (h j hjS).not_ge hj

/-- A vector of `v` outside `S` that is shortest among the vectors of `v` outside `S` solves
`SAP_γ` on `(L, S)`. -/
theorem sap (hv : MinimaFiltration.IsSolution γ L v) {S : Submodule ℝ E} {k : Fin (finrank ℤ L)}
    (hk : v k ∉ S) (hmin : ∀ j, v j ∉ S → ‖v k‖ ≤ ‖v j‖) : SAP.IsSolution γ L S (v k) := by
  refine ⟨hv.mem k, hk, fun y hy hyS ↦ ?_⟩
  obtain ⟨j, hjS, hj⟩ := hv.exists_not_mem_norm_le hy hyS
  exact (hmin j hjS).trans hj

/-- If `L` does not lie in `S`, some vector of `v` solves `SAP_γ` on `(L, S)`. -/
theorem exists_sap (hv : MinimaFiltration.IsSolution γ L v) {S : Submodule ℝ E}
    (hS : ¬ (L : Set E) ⊆ S) : ∃ k, SAP.IsSolution γ L S (v k) := by
  classical
  obtain ⟨y, hy, hyS⟩ := Set.not_subset.1 hS
  obtain ⟨j, hjS, -⟩ := hv.exists_not_mem_norm_le hy hyS
  obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter fun j ↦ v j ∉ S).exists_min_image (‖v ·‖)
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hjS⟩⟩
  exact ⟨k, hv.sap (Finset.mem_filter.1 hk).2
    fun j hj ↦ hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)⟩

/-- A shortest vector of a minima-filtration solution solves `SVP_γ`. -/
theorem svp (hv : MinimaFiltration.IsSolution γ L v) (k : Fin (finrank ℤ L))
    (hk : ∀ j, ‖v k‖ ≤ ‖v j‖) : SVP.IsSolution γ L (v k) := by
  have hk0 : v k ≠ 0 := hv.linearIndependent.ne_zero k
  have hsap := hv.sap (S := ⊥) (by simpa using hk0) fun j _ ↦ hk j
  have h1 : 1 ≤ γ := by
    have hself := hsap.norm_le (v k) (hv.mem k) (by simpa using hk0)
    nlinarith [norm_pos_iff.2 hk0]
  have hγ : 0 < γ := zero_lt_one.trans_le h1
  have hL : L ≠ ⊥ := (Submodule.ne_bot_iff L).2 ⟨v k, hv.mem k, hk0⟩
  refine ⟨hv.mem k, hk0, ?_⟩
  rw [← div_le_iff₀' hγ]
  exact (ZLattice.le_minimum_iff hL).2 fun y hy hy0 ↦
    (div_le_iff₀' hγ).2 (hsap.norm_le y hy (by simpa using hy0))

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]

/-- At least `i` of the vectors of a minima-filtration solution have norm at most `γ · λ_i(L)`:
the lattice vectors of norm at most `λ_i(L)` span `i` dimensions, and they lie in the span of the
vectors of `v` of norm at most `γ · λ_i(L)`. -/
theorem le_card_filter (hv : MinimaFiltration.IsSolution γ L v) {i : ℕ}
    (hi : i ≤ finrank ℝ E) :
    i ≤ (Finset.univ.filter fun j ↦ ‖v j‖ ≤ γ * successiveMinimum L i).card := by
  classical
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact Nat.zero_le _
  obtain ⟨u, hu, huL, hun⟩ := exists_linearIndependent_norm_le_successiveMinimum L hi
  have hu0 : u ⟨0, hi0⟩ ≠ 0 := hu.ne_zero ⟨0, hi0⟩
  obtain ⟨_, -, hj0⟩ := hv.exists_not_mem_norm_le (S := ⊥) (huL ⟨0, hi0⟩) (by simpa using hu0)
  have hγ : 0 ≤ γ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hj0) (norm_pos_iff.2 hu0)
  set T := Finset.univ.filter fun j ↦ ‖v j‖ ≤ γ * successiveMinimum L i
  have hspan : Submodule.span ℝ (Set.range u) ≤
      Submodule.span ℝ (Set.range fun j : T ↦ v j) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine Submodule.span_mono ?_ (spanOfShort_mono v (mul_le_mul_of_nonneg_left (hun k) hγ)
      (hv.mem_spanOfShort _ (huL k)))
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩, rfl⟩
  calc i = finrank ℝ (Submodule.span ℝ (Set.range u)) := by
        rw [finrank_span_eq_card hu, Fintype.card_fin]
    _ ≤ finrank ℝ (Submodule.span ℝ (Set.range fun j : T ↦ v j)) := Submodule.finrank_mono hspan
    _ = T.card := (finrank_span_eq_card (b := fun j : T ↦ v j)
        (hv.linearIndependent.comp _ Subtype.val_injective)).trans (Fintype.card_coe T)

/-- All vectors of a minima-filtration solution solve `SIVP_γ`. -/
theorem sivp (hv : MinimaFiltration.IsSolution γ L v) :
    SIVP.IsSolution γ L v := by
  classical
  refine ⟨hv.linearIndependent, hv.mem, fun k ↦ ?_⟩
  have h := hv.le_card_filter (ZLattice.rank ℝ L).le
  have hall : (Finset.univ.filter fun j ↦
      ‖v j‖ ≤ γ * successiveMinimum L (finrank ℤ L)) = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using h))
  have hk := Finset.mem_univ k
  rw [← hall] at hk
  exact (Finset.mem_filter.1 hk).2

/-- Sorted by norm, the vectors of a minima-filtration solution solve `SMP_γ`. -/
theorem smp (hv : MinimaFiltration.IsSolution γ L v)
    (σ : Equiv.Perm (Fin (finrank ℤ L))) (hσ : Monotone fun i ↦ ‖v (σ i)‖) :
    SMP.IsSolution γ L (v ∘ σ) := by
  classical
  refine ⟨hv.linearIndependent.comp σ σ.injective, fun i ↦ hv.mem (σ i), fun i ↦ ?_⟩
  by_contra! hlt
  have hi : (i : ℕ) + 1 ≤ finrank ℝ E := ZLattice.rank ℝ L ▸ i.isLt
  have hcard : (Finset.univ.filter fun j ↦
      ‖v j‖ ≤ γ * successiveMinimum L ((i : ℕ) + 1)).card ≤ i := by
    refine (Finset.card_le_card_of_injOn σ.symm (fun j hj ↦ ?_) σ.symm.injective.injOn).trans
      (Fin.card_Iio i).le
    rw [Finset.coe_filter, Set.mem_ofPred_eq] at hj
    rw [Finset.coe_Iio, Set.mem_Iio]
    by_contra! hij
    have := hσ hij
    simp only [Equiv.apply_symm_apply] at this
    exact (hlt.trans_le this).not_ge hj.2
  have := hv.le_card_filter hi
  omega

end MinimaFiltration.IsSolution

end Normed

section Smoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `v` approximates the smoothing filtration of `L` within `γ` (relative to `ε`): its
`n = rank L` vectors are linearly independent vectors of `L`, and for every `s > 0` the filtration
term `L_(s)` lies in the span of the vectors of norm at most `γ · s`. -/
structure SmoothingFiltration.IsSolution (ε γ : ℝ) (L : Submodule ℤ E)
    (v : Fin (finrank ℤ L) → E) : Prop where
  /-- The vectors are linearly independent over `ℝ`. -/
  linearIndependent : LinearIndependent ℝ v
  /-- Every vector lies in `L`. -/
  mem : ∀ i, v i ∈ L
  /-- Every term `L_(s)` lies in the span of the vectors of norm at most `γ · s`. -/
  mem_spanOfShort : ∀ s > 0, ∀ x ∈ smoothTerm ε L s, x ∈ spanOfShort v (γ * s)

/-- Approximating the smoothing filtration within `γ` approximates the filtration by minima within
`γ · η_ε(ℤ)`. -/
theorem SmoothingFiltration.IsSolution.minimaFiltration {ε γ : ℝ}
    {L : Submodule ℤ E} {v : Fin (finrank ℤ L) → E} (hv : SmoothingFiltration.IsSolution ε γ L v)
    (hε : 0 < ε) : MinimaFiltration.IsSolution (γ * smoothingParameter intLatticeReal ε) L v := by
  refine ⟨hv.linearIndependent, hv.mem, fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  have hpos : 0 < smoothingParameter intLatticeReal ε * ‖x‖ :=
    mul_pos (smoothingParameter_pos intLatticeReal hε) (norm_pos_iff.2 hx0)
  have h := hv.mem_spanOfShort _ hpos x (mem_smoothTerm hε hx le_rfl)
  rwa [← mul_assoc] at h

end Smoothing

end Cslib.Crypto
