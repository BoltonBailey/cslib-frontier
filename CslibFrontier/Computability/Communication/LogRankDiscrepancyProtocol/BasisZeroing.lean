/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.LogRankUpperBound
public import CslibFrontier.Computability.Communication.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Density Submatrix Compiler and Basis-Zeroing Reductions

This module establishes the field-agnostic linear-algebraic reductions used across the log-rank
and discrepancy protocol bridges:

1. **Real-density submatrix Nisan–Wigderson protocol bound**
   (`ecomplexityFun_le_of_submatrix_real_density`): lifts any real-valued antitone submatrix
   monochromatic density bound `μ` over an arbitrary field `K` to `SubmatrixMonoDensity` and
   compiles it via `ecomplexityFun_le_of_submatrixMonoDensity`.
2. **Exact basis-zeroing lemma** (`exists_zero_rectangle_of_rank_mul_nnz_le`): for any finite
   matrix `M : Matrix X Y K` satisfying `4 * M.rank * nnz(M) ≤ |X| * |Y|`, discarding heavy rows
   and deleting the nonzero supports of a row basis produces a zero rectangle `A × B` with
   `|X| ≤ 2 * #A` and `|Y| ≤ 2 * #B`.
3. **Almost-monochromatic-to-monochromatic reductions**
   (`exists_monochromatic_of_almost_monochromatic`,
   `exists_monochromatic_subrectangle_of_almost_monochromatic`): applies basis-zeroing to `f != b`
   to convert any `1 / (4 * (r + 1))`-almost-monochromatic Boolean matrix or submatrix into a
   monochromatic rectangle of density at least `1 / 4`.

## Implementation notes

* All sparsity and density thresholds are stated division-free in `ℕ` (`4 * r * nnz ≤ |X| * |Y|`)
  to avoid zero-division edge cases when `M.rank = 0` or `Y` is empty.
* `exists_monochromatic_of_almost_monochromatic` handles both target colors uniformly via the
  indicator `fun x y => f x y != b`, whose rank exceeds `(communicationMatrix K f).rank` by at
  most `1` (`rank_communicationMatrix_not_le`).
* `exists_monochromatic_subrectangle_of_almost_monochromatic` packages the subtype restriction and
  `Finset.image Subtype.val` lifting shared by the minority-contraction and Gavinsky–Lovett
  compilers.

## Main results

* `Cslib.Communication.ecomplexityFun_le_of_submatrix_real_density`
* `Cslib.Communication.exists_zero_rectangle_of_rank_mul_nnz_le`
* `Cslib.Communication.rank_communicationMatrix_not_le`
* `Cslib.Communication.exists_monochromatic_of_almost_monochromatic`
* `Cslib.Communication.exists_monochromatic_subrectangle_of_almost_monochromatic`

## References

* [N. Nisan and A. Wigderson, *On Rank vs. Communication Complexity*][NisanWigderson1995]
* [D. Gavinsky and S. Lovett, *En Route to the Log-Rank Conjecture: New Reductions and Equivalent
  Formulations*][GavinskyLovett2014]
-/

public section

namespace Cslib.Communication

open Finset
open scoped Matrix

/-! ### Real-density submatrix Nisan–Wigderson protocol bound -/

section SubmatrixNisanWigderson

variable (K : Type*) [Field K] {X Y : Type*}

/-- **Real-density Nisan–Wigderson submatrix protocol bound** over any field `K`: if every nonempty
submatrix `S × T` of `f` of `K`-rank `r'` admits a monochromatic rectangle `A × B ⊆ S × T` with
`μ r' * (#S * #T) ≤ #A * #B` (for an antitone positive density bound `μ : ℕ → ℝ`), then
`D(f) ≤ 2 * ⌈log₂ r⌉ * (⌈log₂ ⌈(μ r)⁻¹⌉₊⌉ + ⌈log₂ r⌉ + 2) + 2`. -/
theorem ecomplexityFun_le_of_submatrix_real_density
    [Finite X] [Finite Y] (f : X → Y → Bool)
    (μ : ℕ → ℝ) (hμ_pos : ∀ r, 0 < μ r) (hμ_anti : Antitone μ)
    (hmono : ∀ (S : Finset X) (T : Finset Y), S.Nonempty → T.Nonempty →
      ∃ (A : Finset X) (B : Finset Y) (b : Bool),
        A ⊆ S ∧ B ⊆ T ∧ (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
        μ (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank *
          ((#S * #T : ℕ) : ℝ) ≤ ((#A * #B : ℕ) : ℝ)) :
    Protocol.ecomplexityFun f ≤
      ((2 * Nat.clog 2 (communicationMatrix K f).rank *
        (Nat.clog 2 ⌈(μ (communicationMatrix K f).rank)⁻¹⌉₊ +
          Nat.clog 2 (communicationMatrix K f).rank + 2) + 2 : ℕ) : ℕ∞) := by
  let Φ : ℕ → ℕ := fun r => Nat.clog 2 ⌈(μ r)⁻¹⌉₊
  have hΦ : Monotone Φ := fun _ r₂ hr =>
    Nat.clog_mono_right 2 (Nat.ceil_mono (inv_anti₀ (hμ_pos r₂) (hμ_anti hr)))
  refine ecomplexityFun_le_of_submatrixMonoDensity K f Φ hΦ fun S T hS hT => ?_
  obtain ⟨A, B, b, hAS, hBT, hconst, hdens⟩ := hmono S T hS hT
  refine ⟨A, B, b, hAS, hBT, hconst, ?_⟩
  set r := (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank
  have hreal : ((#S * #T : ℕ) : ℝ) ≤ ((#A * #B * 2 ^ Φ r : ℕ) : ℝ) := by
    have h1 : ((#S * #T : ℕ) : ℝ) ≤ ((#A * #B : ℕ) : ℝ) * (μ r)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right hdens (inv_nonneg.mpr (hμ_pos r).le)
      rwa [mul_comm (μ r), mul_assoc, mul_inv_cancel₀ (hμ_pos r).ne', mul_one] at hmul
    have h2 : (μ r)⁻¹ ≤ ((2 ^ Φ r : ℕ) : ℝ) := by
      calc
        (μ r)⁻¹ ≤ (⌈(μ r)⁻¹⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ ((2 ^ Φ r : ℕ) : ℝ) := by exact_mod_cast Nat.le_pow_clog one_lt_two _
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    simpa only [Nat.cast_mul] using h3
  exact_mod_cast hreal

end SubmatrixNisanWigderson

/-! ### Basis-zeroing lemma and almost-monochromatic reduction -/

section BasisZeroing

/-- Cardinality of a subtype-product filter matches the corresponding `Finset.product` filter. -/
theorem card_subtype_prod_filter_eq {X Y : Type*}
    (A : Finset X) (B : Finset Y) (P : X → Y → Prop) [DecidableRel P] :
    #{q : A × B | P q.1.val q.2.val} = #((A ×ˢ B).filter fun q => P q.1 q.2) := by
  classical
  refine Finset.card_bij (fun q _ => (q.1.val, q.2.val)) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨q.1.property, q.2.property⟩, hq⟩
  · intro q₁ _ q₂ _ h
    rcases q₁ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    rcases q₂ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    cases h
    rfl
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hmem, hP⟩
    rcases Finset.mem_product.mp hmem with ⟨hx, hy⟩
    refine ⟨(⟨q.1, hx⟩, ⟨q.2, hy⟩), ?_, rfl⟩
    simp [hP]

/-- **Basis-zeroing lemma** over any field `K`: if `M : Matrix X Y K` has at most
`|X| * |Y| / (4 * M.rank)` nonzero entries (expressed division-free as
`4 * M.rank * nnz ≤ |X| * |Y|`), then `M` contains a zero rectangle `A × B` with
`|X| ≤ 2 * #A` and `|Y| ≤ 2 * #B` (hence density at least `1 / 4`). -/
theorem exists_zero_rectangle_of_rank_mul_nnz_le {X Y K : Type*}
    [Fintype X] [Fintype Y] [Field K] [DecidableEq K]
    (M : Matrix X Y K)
    (hsparse : 4 * M.rank * #{q : X × Y | M q.1 q.2 ≠ 0} ≤ Fintype.card X * Fintype.card Y) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, M x y = 0) ∧
      Fintype.card X ≤ 2 * #A ∧ Fintype.card Y ≤ 2 * #B := by
  classical
  set r := M.rank
  by_cases hr0 : r = 0
  · have hM0 : M = 0 := Matrix.rank_eq_zero_iff.mp hr0
    refine ⟨Finset.univ, Finset.univ, fun _ _ _ _ => by simp [hM0], ?_, ?_⟩
    · simp only [Finset.card_univ]
      omega
    · simp only [Finset.card_univ]
      omega
  by_cases hY0 : Fintype.card Y = 0
  · have : IsEmpty Y := Fintype.card_eq_zero_iff.mp hY0
    refine ⟨Finset.univ, ∅, fun _ _ y _ => (IsEmpty.false y).elim, ?_, ?_⟩
    · simp only [Finset.card_univ]
      omega
    · omega
  -- Phase 1: Retain rows with at most `|Y| / (2 * r)` nonzeros; Markov keeps at least `|X| / 2`.
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  let rowNnz : X → ℕ := fun x => #{y : Y | M x y ≠ 0}
  have hsum_nnz : ∑ x : X, rowNnz x = #{q : X × Y | M q.1 q.2 ≠ 0} := by
    simp only [rowNnz, Finset.card_filter, Fintype.sum_prod_type]
  let A : Finset X := Finset.univ.filter fun x : X => 2 * r * rowNnz x ≤ Fintype.card Y
  have hA_card : Fintype.card X ≤ 2 * #A := by
    let Ac : Finset X := Finset.univ \ A
    have hsplit : #Ac + #A = Fintype.card X := by
      simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    by_cases hAc : Ac.Nonempty
    · have hlt_sum : ∑ _x ∈ Ac, Fintype.card Y < ∑ x ∈ Ac, 2 * r * rowNnz x :=
        Finset.sum_lt_sum_of_nonempty hAc fun x hx => by
          have hnot : x ∉ A := (Finset.mem_sdiff.mp hx).2
          simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hnot
      have hAc_bound : #Ac * Fintype.card Y < 2 * r * #{q : X × Y | M q.1 q.2 ≠ 0} := by
        calc
          #Ac * Fintype.card Y = ∑ _x ∈ Ac, Fintype.card Y := by simp
          _ < ∑ x ∈ Ac, 2 * r * rowNnz x := hlt_sum
          _ ≤ ∑ x : X, 2 * r * rowNnz x :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = 2 * r * ∑ x : X, rowNnz x := (Finset.mul_sum _ _ _).symm
          _ = 2 * r * #{q : X × Y | M q.1 q.2 ≠ 0} := by rw [hsum_nnz]
      have h2lt : 2 * #Ac * Fintype.card Y < Fintype.card X * Fintype.card Y := by
        calc
          2 * #Ac * Fintype.card Y = 2 * (#Ac * Fintype.card Y) := by ring
          _ < 2 * (2 * r * #{q : X × Y | M q.1 q.2 ≠ 0}) :=
              Nat.mul_lt_mul_of_pos_left hAc_bound zero_lt_two
          _ = 4 * r * #{q : X × Y | M q.1 q.2 ≠ 0} := by ring
          _ ≤ Fintype.card X * Fintype.card Y := hsparse
      have h2Ac : 2 * #Ac < Fintype.card X := Nat.lt_of_mul_lt_mul_right h2lt
      omega
    · have hAc0 : #Ac = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hAc)
      omega
  -- Phase 2: Choose a spanning subset `S ⊆ A` of at most `r` rows for the row space of `M|_A`.
  let M_A : Matrix A Y K := M.submatrix Subtype.val id
  have hMA_rank : M_Aᵀ.rank ≤ r := by
    rw [Matrix.rank_transpose]
    exact Matrix.rank_submatrix_le_of_finite_width _ _ _
  obtain ⟨basis, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (Set.range M_Aᵀ.col)
  have hbfin : basis.Finite := (Set.finite_range _).subset hb_sub
  let : Fintype basis := hbfin.fintype
  have hb_card : Fintype.card basis ≤ r := by
    have hfinrank : Fintype.card basis = M_Aᵀ.rank := by
      rw [← Matrix.finrank_span_range_col, ← hb_span,
        finrank_span_set_eq_card hb_li, Set.toFinset_card]
    omega
  choose rep hrep using fun v : basis => hb_sub v.property
  let S : Finset A := Finset.univ.image rep
  have hS_card : #S ≤ r := Finset.card_image_le.trans (by simpa using hb_card)
  -- Phase 3: Delete columns where any basis row in `S` is nonzero; all rows in `A` vanish on `B`.
  let B : Finset Y := Finset.univ.filter fun y : Y => ∀ s ∈ S, M s.val y = 0
  have hB_card : Fintype.card Y ≤ 2 * #B := by
    let Bc : Finset Y := Finset.univ \ B
    have hsplit : #Bc + #B = Fintype.card Y := by
      simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    have hBc_sub : Bc ⊆ S.biUnion fun s => Finset.univ.filter fun y : Y => M s.val y ≠ 0 := by
      intro y hy
      have hnot : ¬ ∀ s ∈ S, M s.val y = 0 := by
        have hny : y ∉ B := (Finset.mem_sdiff.mp hy).2
        simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using hny
      push Not at hnot
      obtain ⟨s, hsS, hne⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩⟩
    have hBc_le : #Bc ≤ ∑ s ∈ S, rowNnz s.val :=
      (Finset.card_le_card hBc_sub).trans Finset.card_biUnion_le
    have hmul : 2 * r * #Bc ≤ r * Fintype.card Y := by
      calc
        2 * r * #Bc ≤ 2 * r * ∑ s ∈ S, rowNnz s.val := Nat.mul_le_mul_left _ hBc_le
        _ = ∑ s ∈ S, 2 * r * rowNnz s.val := Finset.mul_sum _ _ _
        _ ≤ ∑ _s ∈ S, Fintype.card Y :=
            Finset.sum_le_sum fun s _ => (Finset.mem_filter.mp s.property).2
        _ = #S * Fintype.card Y := by simp
        _ ≤ r * Fintype.card Y := Nat.mul_le_mul_right _ hS_card
    have h2Bc : 2 * #Bc ≤ Fintype.card Y :=
      Nat.le_of_mul_le_mul_left (by linarith : r * (2 * #Bc) ≤ r * Fintype.card Y) hr1
    omega
  refine ⟨A, B, fun x hx y hy => ?_, hA_card, hB_card⟩
  let φ : (Y → K) →ₗ[K] K := LinearMap.proj y
  have hker : basis ⊆ LinearMap.ker φ := by
    intro v hv
    have hv_eq : v = M_Aᵀ.col (rep ⟨v, hv⟩) := (hrep ⟨v, hv⟩).symm
    rw [SetLike.mem_coe, LinearMap.mem_ker, hv_eq]
    exact (Finset.mem_filter.mp hy).2 (rep ⟨v, hv⟩)
      (Finset.mem_image_of_mem rep (Finset.mem_univ _))
  have hx_mem : M_Aᵀ.col (⟨x, hx⟩ : A) ∈ LinearMap.ker φ :=
    Submodule.span_le.mpr hker
      (hb_span ▸ Submodule.subset_span (Set.mem_range_self (⟨x, hx⟩ : A)))
  simpa only [LinearMap.mem_ker, φ, LinearMap.proj_apply, Matrix.col_apply,
    Matrix.transpose_apply, M_A, Matrix.submatrix_apply, id_eq] using hx_mem

variable (K : Type*) [Field K] {X Y : Type*}

/-- Negating a Boolean function increases the `K`-rank of its communication matrix by at most
`1`. -/
theorem rank_communicationMatrix_not_le [Finite X] [Finite Y] (f : X → Y → Bool) :
    (communicationMatrix K fun x y => !f x y).rank ≤ (communicationMatrix K f).rank + 1 := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hsub : communicationMatrix K (fun x y => !f x y) =
      (Matrix.of fun (_ : X) (_ : Y) => (1 : K)) - communicationMatrix K f := by
    ext x y
    simp only [communicationMatrix_apply, Matrix.sub_apply, Matrix.of_apply]
    cases f x y <;> simp
  rw [hsub]
  have hone : (Matrix.of fun (_ : X) (_ : Y) => (1 : K)).rank ≤ 1 := by
    simpa [Matrix.vecMulVec] using
      Matrix.rank_vecMulVec_le (fun _ : X => (1 : K)) (fun _ : Y => (1 : K))
  exact (Matrix.rank_sub_le _ _).trans (by omega)

/-- **Almost-monochromatic to monochromatic reduction** over any field `K`: if a Boolean function
`f : X → Y → Bool` disagrees with a color `b` on at most `|X| * |Y| / (4 * (r + 1))` entries where
`r = rank_K (communicationMatrix K f)`, then `f` contains a `b`-monochromatic rectangle `A × B`
with `|X| ≤ 2 * #A` and `|Y| ≤ 2 * #B`. -/
theorem exists_monochromatic_of_almost_monochromatic
    [Fintype X] [Fintype Y] (f : X → Y → Bool) (b : Bool)
    (herr : 4 * ((communicationMatrix K f).rank + 1) * #{q : X × Y | f q.1 q.2 ≠ b} ≤
      Fintype.card X * Fintype.card Y) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
      Fintype.card X ≤ 2 * #A ∧ Fintype.card Y ≤ 2 * #B := by
  classical
  set M := communicationMatrix K fun x y => f x y != b
  have hzero_iff : ∀ x y, M x y = 0 ↔ f x y = b := fun x y => by
    simp only [M, communicationMatrix_apply]
    cases f x y <;> cases b <;> simp
  have hrank_le : M.rank ≤ (communicationMatrix K f).rank + 1 := by
    cases b with
    | false =>
      have hM : M = communicationMatrix K f := by
        ext x y
        simp [M]
      rw [hM]
      exact Nat.le_succ _
    | true =>
      have hM : M = communicationMatrix K fun x y => !f x y := by
        ext x y
        simp [M]
      rw [hM]
      exact rank_communicationMatrix_not_le K f
  have hnnz : #{q : X × Y | M q.1 q.2 ≠ 0} = #{q : X × Y | f q.1 q.2 ≠ b} := by
    refine congrArg Finset.card (Finset.ext fun q => ?_)
    simp [hzero_iff]
  have hsparse :
      4 * M.rank * #{q : X × Y | M q.1 q.2 ≠ 0} ≤ Fintype.card X * Fintype.card Y := by
    rw [hnnz]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hrank_le)).trans herr
  obtain ⟨A, B, hzero, hA, hB⟩ := exists_zero_rectangle_of_rank_mul_nnz_le M hsparse
  exact ⟨A, B, fun x hx y hy => (hzero_iff x y).mp (hzero x hx y hy), hA, hB⟩

/-- Subrectangle form of `exists_monochromatic_of_almost_monochromatic`: if `f` disagrees with `b`
on at most `#S * #T / (4 * (r + 1))` entries of `S × T`, where `r` is the `K`-rank of `f|_{S × T}`,
then `S × T` contains a `b`-monochromatic subrectangle `A × B ⊆ S × T` with `#S ≤ 2 * #A` and
`#T ≤ 2 * #B`. -/
theorem exists_monochromatic_subrectangle_of_almost_monochromatic
    (f : X → Y → Bool) (S : Finset X) (T : Finset Y) (b : Bool)
    (herr : 4 * ((communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank + 1) *
      #((S ×ˢ T).filter fun q => f q.1 q.2 ≠ b) ≤ #S * #T) :
    ∃ (A : Finset X) (B : Finset Y),
      A ⊆ S ∧ B ⊆ T ∧ (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
      #S ≤ 2 * #A ∧ #T ≤ 2 * #B := by
  classical
  let g : S → T → Bool := fun x y => f x.val y.val
  have herr_g : 4 * ((communicationMatrix K g).rank + 1) * #{q : S × T | g q.1 q.2 ≠ b} ≤
      Fintype.card S * Fintype.card T := by
    rw [card_subtype_prod_filter_eq S T (fun x y => f x y ≠ b), Fintype.card_coe, Fintype.card_coe]
    exact herr
  obtain ⟨A', B', hmono', hA'c, hB'c⟩ := exists_monochromatic_of_almost_monochromatic K g b herr_g
  rw [Fintype.card_coe] at hA'c hB'c
  refine ⟨A'.image Subtype.val, B'.image Subtype.val,
    Finset.image_subset_iff.mpr fun x _ => x.property,
    Finset.image_subset_iff.mpr fun y _ => y.property, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact hmono' x' hx' y' hy'
  · rwa [Finset.card_image_of_injective _ Subtype.val_injective]
  · rwa [Finset.card_image_of_injective _ Subtype.val_injective]

end BasisZeroing

end Cslib.Communication
