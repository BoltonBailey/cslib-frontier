/-
Copyright (c) 2026 Samuel Schlesinger, Anthropic, PBC, Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate (Mathlib, set-multilinear polynomials)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finsupp.Weight

/-!
# Set-multilinear polynomials

The variables `σ` of a polynomial are split into `d` blocks by a map `blk : σ → Fin d`. A choice of
one variable from each block in a set `S` of blocks (`MvPolynomial.BlockChoice`) determines the
monomial `MvPolynomial.blockMonomial` that multiplies the chosen variables. Distinct choices give
distinct monomials (`MvPolynomial.blockMonomial_injective`), so the choices on `S` enumerate the
set-multilinear monomials on `S`, and there are `∏ i ∈ S, |block i|` of them
(`MvPolynomial.card_blockChoice`). A polynomial is *set-multilinear* on `S`
(`MvPolynomial.IsSetMultilinear`) when every monomial in its support has this form: it takes
exactly one variable, with exponent one, from each block in `S`, and no variable from any other
block.

Set-multilinear polynomials are closed under sums and scaling on a fixed set of blocks, and under
products over disjoint sets of blocks. A coefficient of such a product on a monomial that splits
along the blocks is the product of the coefficients of the two parts
(`MvPolynomial.coeff_mul_blockMonomial`); this is what makes the coefficient matrix of a product a
Kronecker product.

When the variables are pairs `(i, j) : Fin d × ι` and the block of a variable is its first
component, a choice of one variable from every block of `S` (`MvPolynomial.BlockChoice`) is a
family `y : Fin d → ι` restricted to `S` (`MvPolynomial.BlockChoice.ofProd`), and its monomial is
the product of the variables `(i, y i)` with `i ∈ S`.

The variables `σ` of a polynomial are split into blocks by a map `blk : σ → ι`. A polynomial is
*set-partitioned* (`MvPolynomial.IsSetPartitioned`) if each of its monomials has at most one
variable of each block, to the first power. A set-multilinear polynomial is set-partitioned
(`MvPolynomial.IsSetMultilinear.isSetPartitioned`). Unlike set-multilinear polynomials,
set-partitioned polynomials are closed under shifts `f ↦ f (X + a)`
(`MvPolynomial.IsSetPartitioned.shift`), because every monomial of a shift divides a monomial of
the polynomial (`MvPolynomial.exists_le_of_mem_support_shift`). When every block is a single
variable, set-partitioned means multilinear (`MvPolynomial.isSetPartitioned_id_iff`).

## Main definitions

* `MvPolynomial.BlockChoice`, `MvPolynomial.blockMonomial`: choices of one variable per block and
  their monomials.
* `MvPolynomial.IsSetMultilinear`: set-multilinear polynomials on a set of blocks.
* `MvPolynomial.BlockChoice.ofProd`: the choice of the variables `(i, y i)`.
* `MvPolynomial.IsSetPartitioned`: every monomial has at most one variable of each block, to the
  first power.

## Main results

* `MvPolynomial.blockMonomial_injective`, `MvPolynomial.card_blockChoice`: the choices on `S`
  are in bijection with the set-multilinear monomials on `S`, which they count.
* `MvPolynomial.IsSetMultilinear.add`, `.smul`, `.mul`, `.sum`, `.prod`, `.one`,
  `MvPolynomial.isSetMultilinear_C`, `MvPolynomial.isSetMultilinear_X`: closure properties.
* `MvPolynomial.coeff_mul_blockMonomial`: coefficients of a product of set-multilinear polynomials
  on disjoint blocks.
* `MvPolynomial.IsSetMultilinear.degreeOf_le_one`, `MvPolynomial.IsSetMultilinear.totalDegree_le`:
  set-multilinear polynomials are multilinear, of degree at most the number of blocks.
* `MvPolynomial.BlockChoice.ofProd_injective`: on all blocks, the choice determines the family.
* `MvPolynomial.blockMonomial_ofProd`, `MvPolynomial.prod_X_eq_monomial_blockMonomial_ofProd`: the
  monomial of the choice of a family.
* `MvPolynomial.coeff_mul_blockMonomial_ofProd`: the coefficient of a product of set-multilinear
  polynomials on a set of blocks and on its complement, at the monomial of a family.
* `MvPolynomial.exists_le_of_mem_support_shift`: a monomial of `f (X + a)` divides a monomial
  of `f`.
* `MvPolynomial.IsSetPartitioned.shift`: shifts of set-partitioned polynomials are
  set-partitioned.
* `MvPolynomial.IsSetPartitioned.totalDegree_le`: the degree is at most the number of blocks.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021], §1, p. 2 (set-multilinear polynomials) and §2.1, p. 6
  (the sets `M^P_w`, `M^N_w` of set-multilinear monomials). The encoding by block maps and choices
  is original.
* [A. Shpilka, *Polynomial-size hitting sets for multilinear any-order read-once algebraic
  branching programs and for set-multilinear depth-3 circuits with constant-size variable
  sets*][Shpilka2026], §2, where a polynomial that "respects" a partition is called
  set-partitioned (unrefereed preprint)
-/

@[expose] public section

namespace MvPolynomial

variable {σ K : Type*} {d : ℕ}

/-- A choice of one variable from each block in `S`. -/
abbrev BlockChoice (blk : σ → Fin d) (S : Finset (Fin d)) : Type _ :=
  (i : S) → {x : σ // blk x = i}

/-- Restrict a choice on `S` to a subset `T` of its blocks. -/
def BlockChoice.restrict {blk : σ → Fin d} {S T : Finset (Fin d)} (hTS : T ⊆ S)
    (x : BlockChoice blk S) : BlockChoice blk T :=
  Finset.restrict₂ (π := fun i => {x : σ // blk x = i}) hTS x

/-- The exponent vector of the product of the variables chosen by `x`. -/
noncomputable def blockMonomial (blk : σ → Fin d) (S : Finset (Fin d)) (x : BlockChoice blk S) :
    σ →₀ ℕ :=
  ∑ i, Finsupp.single (x i : σ) 1

/-- The monomial of a choice has exponent `1` at the chosen variable of each block in `S`, and `0`
elsewhere. -/
theorem blockMonomial_apply [DecidableEq σ] (blk : σ → Fin d) (S : Finset (Fin d))
    (x : BlockChoice blk S) (v : σ) :
    blockMonomial blk S x v = if h : blk v ∈ S then if (x ⟨blk v, h⟩ : σ) = v then 1 else 0
      else 0 := by
  rw [blockMonomial, sum_apply]
  simp_rw [Finsupp.single_apply, @eq_comm _ v]
  have key (i : S) (hiv : (x i : σ) = v) : (i : Fin d) = blk v :=
    (x i).property.symm.trans (congrArg blk hiv)
  by_cases h : blk v ∈ S
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨blk v, h⟩
      (fun i _ hi => ite_eq_right fun hiv => hi (Subtype.ext (key i hiv)))
      (fun h' => absurd (Finset.mem_univ _) h')]
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun hiv => h (key i hiv ▸ i.property)

/-- A variable outside the blocks of `S` does not occur in the monomial of a choice on `S`. -/
theorem blockMonomial_apply_of_notMem (blk : σ → Fin d) {S : Finset (Fin d)}
    (x : BlockChoice blk S) {v : σ} (hv : blk v ∉ S) : blockMonomial blk S x v = 0 := by
  classical
  rw [blockMonomial_apply, dite_eq_right hv]

/-- At a variable of block `i`, the monomial of a choice has exponent `1` if the variable is the
one chosen in block `i`, and `0` otherwise. -/
theorem blockMonomial_apply_of_eq [DecidableEq σ] {blk : σ → Fin d} {S : Finset (Fin d)}
    (x : BlockChoice blk S) {i : S} {v : σ} (hv : blk v = i) :
    blockMonomial blk S x v = if (x i : σ) = v then 1 else 0 := by
  rcases i with ⟨_, hi⟩
  subst hv
  rw [blockMonomial_apply, dite_eq_left hi]

/-- Distinct choices give distinct monomials, so the choices on `S` are in bijection with the
set-multilinear monomials on `S`, the set `M^P_w` or `M^N_w` of [LimayeSrinivasanTavenas2021, §2.1]
for `S` the positive or negative blocks; `card_blockChoice` therefore counts these monomials. -/
theorem blockMonomial_injective (blk : σ → Fin d) (S : Finset (Fin d)) :
    Function.Injective (blockMonomial blk S) := by
  classical
  intro x y hxy
  ext i
  by_contra hne
  simpa [blockMonomial_apply_of_eq _ (x i).property, Ne.symm hne] using
    DFunLike.congr_fun hxy (x i : σ)

/-- Restricting a choice to a subset of the blocks restricts its monomial to those blocks. -/
theorem blockMonomial_restrict_apply (blk : σ → Fin d) {S T : Finset (Fin d)} (hTS : T ⊆ S)
    (x : BlockChoice blk S) (v : σ) :
    blockMonomial blk T (BlockChoice.restrict hTS x) v =
      if blk v ∈ T then blockMonomial blk S x v else 0 := by
  classical
  by_cases hT : blk v ∈ T
  · simp [blockMonomial_apply, hT, hTS hT, BlockChoice.restrict, Finset.restrict₂_def]
  · simp [hT, blockMonomial_apply_of_notMem]

/-- Restricting a choice on `A` to the blocks of `A ∩ S` restricts its monomial to the blocks
of `S`. -/
theorem blockMonomial_inter_apply (blk : σ → Fin d) {A : Finset (Fin d)} (S : Finset (Fin d))
    (x : BlockChoice blk A) (v : σ) :
    blockMonomial blk (A ∩ S) (BlockChoice.restrict Finset.inter_subset_left x) v =
      if blk v ∈ S then blockMonomial blk A x v else 0 := by
  rw [blockMonomial_restrict_apply]
  by_cases hA : blk v ∈ A <;> simp [hA, blockMonomial_apply_of_notMem]

/-- There are `∏ i ∈ S, |block i|` choices of one variable per block of `S`. -/
theorem card_blockChoice [Fintype σ] (blk : σ → Fin d) (S : Finset (Fin d)) :
    Fintype.card (BlockChoice blk S) = ∏ i ∈ S, Fintype.card {x : σ // blk x = i} := by
  rw [Fintype.card_pi]
  exact Finset.prod_coe_sort S fun i => Fintype.card {x : σ // blk x = i}

/-- The choices on `A` split into choices on `A ∩ S` and `A ∩ T` when `S` and `T` are disjoint and
cover `A`. -/
theorem card_blockChoice_inter_mul [Fintype σ] (blk : σ → Fin d) {A S T : Finset (Fin d)}
    (hST : Disjoint S T) (hA : A ⊆ S ∪ T) :
    Fintype.card (BlockChoice blk A) =
      Fintype.card (BlockChoice blk (A ∩ S)) * Fintype.card (BlockChoice blk (A ∩ T)) := by
  rw [card_blockChoice, card_blockChoice, card_blockChoice,
    ← Finset.prod_union (hST.mono Finset.inter_subset_right Finset.inter_subset_right),
    ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA]

variable [CommSemiring K]

/-- A polynomial is **set-multilinear** on the set `S` of blocks if every monomial in its support
is the product of one variable from each block in `S`: it has exactly one variable, with exponent
one, from each block in `S`, and no variable from any other block. -/
def IsSetMultilinear (blk : σ → Fin d) (S : Finset (Fin d)) (f : MvPolynomial σ K) : Prop :=
  ∀ m ∈ f.support, ∃ x : BlockChoice blk S, blockMonomial blk S x = m

namespace IsSetMultilinear

variable {blk : σ → Fin d} {S T : Finset (Fin d)} {f g : MvPolynomial σ K}

/-- A monomial in the support of a set-multilinear polynomial on `S` has no variable outside the
blocks of `S`. -/
theorem apply_eq_zero (hf : IsSetMultilinear blk S f) {m : σ →₀ ℕ} (hm : m ∈ f.support)
    {v : σ} (hv : blk v ∉ S) : m v = 0 := by
  obtain ⟨x, rfl⟩ := hf m hm
  exact blockMonomial_apply_of_notMem blk x hv

/-- The zero polynomial is set-multilinear on every set of blocks. -/
theorem zero : IsSetMultilinear blk S (0 : MvPolynomial σ K) := by
  simp [IsSetMultilinear]

/-- A sum of set-multilinear polynomials on `S` is set-multilinear on `S`. -/
theorem add (hf : IsSetMultilinear blk S f) (hg : IsSetMultilinear blk S g) :
    IsSetMultilinear blk S (f + g) := by
  classical exact fun m hm => (Finset.mem_union.mp (support_add hm)).elim (hf m) (hg m)

/-- A scalar multiple of a set-multilinear polynomial on `S` is set-multilinear on `S`. -/
theorem smul (c : K) (hf : IsSetMultilinear blk S f) : IsSetMultilinear blk S (c • f) :=
  fun m hm => hf m (support_smul hm)

/-- A product of set-multilinear polynomials on disjoint sets of blocks is set-multilinear on their
union. -/
theorem mul (hf : IsSetMultilinear blk S f) (hg : IsSetMultilinear blk T g)
    (hST : Disjoint S T) : IsSetMultilinear blk (S ∪ T) (f * g) := by
  classical
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul f g hm)
  obtain ⟨x, rfl⟩ := hf m₁ hm₁
  obtain ⟨y, rfl⟩ := hg m₂ hm₂
  refine ⟨fun i => if h : (i : Fin d) ∈ S then x ⟨i, h⟩ else
    y ⟨i, (Finset.mem_union.mp i.property).resolve_left h⟩, Finsupp.ext fun v => ?_⟩
  rw [add_apply, blockMonomial_apply, blockMonomial_apply, blockMonomial_apply]
  by_cases hS : blk v ∈ S
  · simp [hS, Finset.disjoint_left.mp hST hS]
  · by_cases hT : blk v ∈ T <;> simp [hS, hT]

end IsSetMultilinear

/-- A constant is set-multilinear on the empty set of blocks. -/
theorem isSetMultilinear_C (blk : σ → Fin d) (c : K) : IsSetMultilinear blk ∅ (C c) := by
  intro m hm
  rw [C_apply] at hm
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hm)
  exact ⟨fun i => absurd i.property (Finset.notMem_empty _), Finset.sum_of_isEmpty _⟩

/-- A variable is set-multilinear on its own block. -/
theorem isSetMultilinear_X (blk : σ → Fin d) (v : σ) :
    IsSetMultilinear blk {blk v} (X v : MvPolynomial σ K) := by
  intro m hm
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hm)
  exact ⟨fun i => ⟨v, (Finset.mem_singleton.mp i.property).symm⟩, by simp [blockMonomial]⟩

/-- The constant `1` is set-multilinear on the empty set of blocks. -/
theorem IsSetMultilinear.one (blk : σ → Fin d) :
    IsSetMultilinear blk ∅ (1 : MvPolynomial σ K) :=
  C_1 (R := K) (σ := σ) ▸ isSetMultilinear_C blk 1

/-- A finite sum of set-multilinear polynomials on `S` is set-multilinear on `S`. -/
theorem IsSetMultilinear.sum {blk : σ → Fin d} {S : Finset (Fin d)} {ι : Type*} (s : Finset ι)
    {f : ι → MvPolynomial σ K} (hf : ∀ i ∈ s, IsSetMultilinear blk S (f i)) :
    IsSetMultilinear blk S (∑ i ∈ s, f i) := by
  classical
  intro m hm
  obtain ⟨i, hi, hmi⟩ := Finset.mem_biUnion.mp (support_sum hm)
  exact hf i hi m hmi

/-- A finite product of set-multilinear polynomials on pairwise disjoint sets of blocks is
set-multilinear on their union. -/
theorem IsSetMultilinear.prod {blk : σ → Fin d} {ι : Type*} (s : Finset ι)
    {f : ι → MvPolynomial σ K} {T : ι → Finset (Fin d)} (hT : (s : Set ι).PairwiseDisjoint T)
    (hf : ∀ i ∈ s, IsSetMultilinear blk (T i) (f i)) :
    IsSetMultilinear blk (s.biUnion T) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using .one blk
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (hT.subset (Finset.coe_subset.2 (Finset.subset_insert a s)))
        fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((Finset.disjoint_biUnion_right _ _ _).2 fun i hi => hT
        (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) fun h => ha (h ▸ hi))


/-- A set-multilinear polynomial is multilinear: it has degree at most one in every variable. -/
theorem IsSetMultilinear.degreeOf_le_one {blk : σ → Fin d} {S : Finset (Fin d)}
    {f : MvPolynomial σ K} (hf : IsSetMultilinear blk S f) (v : σ) : f.degreeOf v ≤ 1 := by
  classical
  refine (degreeOf_le_iff).2 fun m hm => ?_
  obtain ⟨x, rfl⟩ := hf m hm
  rw [blockMonomial_apply]
  split_ifs <;> omega

/-- A set-multilinear polynomial on `S` has total degree at most the number of blocks of `S`. -/
theorem IsSetMultilinear.totalDegree_le {blk : σ → Fin d} {S : Finset (Fin d)}
    {f : MvPolynomial σ K} (hf : IsSetMultilinear blk S f) : f.totalDegree ≤ S.card := by
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨x, rfl⟩ := hf m hm
  change Finsupp.degree (blockMonomial blk S x) ≤ S.card
  simp [blockMonomial]

/-- **The product of set-multilinear polynomials on disjoint blocks**: a coefficient of `f * g`
on a monomial that splits along the blocks is the product of the coefficients of its two parts. -/
theorem coeff_mul_blockMonomial {blk : σ → Fin d} {A B S T : Finset (Fin d)}
    {f g : MvPolynomial σ K} (hf : IsSetMultilinear blk S f) (hg : IsSetMultilinear blk T g)
    (hST : Disjoint S T) (hA : A ⊆ S ∪ T) (hB : B ⊆ S ∪ T) (r : BlockChoice blk A)
    (c : BlockChoice blk B) :
    (f * g).coeff (blockMonomial blk A r + blockMonomial blk B c) =
      f.coeff (blockMonomial blk (A ∩ S) (BlockChoice.restrict Finset.inter_subset_left r) +
          blockMonomial blk (B ∩ S) (BlockChoice.restrict Finset.inter_subset_left c)) *
        g.coeff (blockMonomial blk (A ∩ T) (BlockChoice.restrict Finset.inter_subset_left r) +
          blockMonomial blk (B ∩ T) (BlockChoice.restrict Finset.inter_subset_left c)) := by
  classical
  set m := blockMonomial blk A r + blockMonomial blk B c
  let part (U : Finset (Fin d)) : σ →₀ ℕ :=
    blockMonomial blk (A ∩ U) (BlockChoice.restrict Finset.inter_subset_left r) +
      blockMonomial blk (B ∩ U) (BlockChoice.restrict Finset.inter_subset_left c)
  have hpart (U : Finset (Fin d)) (v : σ) : part U v = if blk v ∈ U then m v else 0 := by
    simp only [part, m, add_apply, blockMonomial_inter_apply]
    split_ifs <;> simp
  -- `m` lives on the blocks of `S ∪ T`, so it is the sum of its two parts.
  have hm : part S + part T = m := Finsupp.ext fun v => by
    rw [add_apply, hpart, hpart]
    split_ifs with hS hT hT
    · exact absurd hT (Finset.disjoint_left.mp hST hS)
    · exact add_zero _
    · exact zero_add _
    · have hv : blk v ∉ S ∪ T := by simp [hS, hT]
      simp [m, blockMonomial_apply_of_notMem _ _ fun h => hv (hA h),
        blockMonomial_apply_of_notMem _ _ fun h => hv (hB h)]
  rw [coeff_mul, Finset.sum_eq_single (part S, part T) ?_ (absurd (Finset.mem_antidiagonal.mpr hm))]
  rintro ⟨p₁, p₂⟩ hp hne
  rw [Finset.mem_antidiagonal] at hp
  by_contra h
  have h₁ : p₁ ∈ f.support := mem_support_iff.mpr (left_ne_zero_of_mul h)
  have h₂ : p₂ ∈ g.support := mem_support_iff.mpr (right_ne_zero_of_mul h)
  refine hne (Prod.ext ?_ ?_) <;> ext v <;> simp only [hpart, ← hp, add_apply]
  · split_ifs with hS
    · simp [hg.apply_eq_zero h₂ (Finset.disjoint_left.mp hST hS)]
    · exact hf.apply_eq_zero h₁ hS
  · split_ifs with hT
    · simp [hf.apply_eq_zero h₁ (Finset.disjoint_right.mp hST hT)]
    · exact hg.apply_eq_zero h₂ hT


end MvPolynomial

namespace MvPolynomial

variable {K ι : Type*} {d : ℕ}

/-- For variables `Fin d × ι` in blocks by their first components, a family `y` chooses the
variable `(i, y i)` of the block `i`. -/
def BlockChoice.ofProd (S : Finset (Fin d)) (y : Fin d → ι) :
    BlockChoice (Prod.fst : Fin d × ι → Fin d) S :=
  fun i => ⟨(i, y i), rfl⟩

/-- On all blocks, the choice of a family determines the family. -/
theorem BlockChoice.ofProd_injective :
    Function.Injective (BlockChoice.ofProd (ι := ι) (Finset.univ : Finset (Fin d))) :=
  fun _ _ h => funext fun i =>
    congrArg (fun c => (c ⟨i, Finset.mem_univ i⟩ : Fin d × ι).2) h

/-- The monomial of the choice of a family has the variables `(i, y i)` with `i ∈ S`. -/
theorem blockMonomial_ofProd (S : Finset (Fin d)) (y : Fin d → ι) :
    blockMonomial Prod.fst S (BlockChoice.ofProd S y) = ∑ i ∈ S, Finsupp.single (i, y i) 1 :=
  Finset.sum_coe_sort S fun i => Finsupp.single (i, y i) 1

/-- The product of the variables `(i, y i)` with `i ∈ S` is the monomial of the choice of `y`. -/
theorem prod_X_eq_monomial_blockMonomial_ofProd [CommSemiring K] (S : Finset (Fin d))
    (y : Fin d → ι) :
    ∏ i ∈ S, (X (i, y i) : MvPolynomial (Fin d × ι) K) =
      monomial (blockMonomial Prod.fst S (BlockChoice.ofProd S y)) 1 := by
  rw [blockMonomial_ofProd, monomial_sum_one]
  rfl

/-- Restricting the choice of a family to fewer blocks gives the choice of the family there. -/
private theorem BlockChoice.restrict_ofProd {S T : Finset (Fin d)} (hTS : T ⊆ S) (y : Fin d → ι) :
    BlockChoice.restrict hTS (BlockChoice.ofProd S y) = BlockChoice.ofProd T y :=
  rfl

/-- The coefficient of the product of a set-multilinear polynomial on `S` and one on the
complement of `S`, at the monomial of a family `y` on all blocks, is the product of their
coefficients at the monomials of `y` on `S` and on the complement. -/
theorem coeff_mul_blockMonomial_ofProd [CommSemiring K] {S : Finset (Fin d)}
    {f g : MvPolynomial (Fin d × ι) K} (hf : IsSetMultilinear Prod.fst S f)
    (hg : IsSetMultilinear Prod.fst Sᶜ g) (y : Fin d → ι) :
    (f * g).coeff (blockMonomial Prod.fst Finset.univ (BlockChoice.ofProd Finset.univ y)) =
      f.coeff (blockMonomial Prod.fst S (BlockChoice.ofProd S y)) *
        g.coeff (blockMonomial Prod.fst Sᶜ (BlockChoice.ofProd Sᶜ y)) := by
  simpa only [BlockChoice.restrict_ofProd, blockMonomial_ofProd, Finset.inter_self,
    Finset.inter_comm Sᶜ S, Finset.inter_compl, Finset.sum_empty, add_zero, zero_add,
    Finset.sum_add_sum_compl] using coeff_mul_blockMonomial hf hg disjoint_compl_right
      Finset.subset_union_left Finset.subset_union_right (BlockChoice.ofProd S y)
      (BlockChoice.ofProd Sᶜ y)

end MvPolynomial

namespace MvPolynomial

variable {σ ι R A : Type*} [CommSemiring R]

/-- A monomial of `f (X + a)` divides a monomial of `f`. -/
theorem exists_le_of_mem_support_shift [CommSemiring A] [Algebra R A] (a : σ → A)
    {f : MvPolynomial σ R} {m : σ →₀ ℕ} (hm : m ∈ (shift a f).support) :
    ∃ m' ∈ f.support, m ≤ m' := by
  classical
  rw [f.as_sum, map_sum] at hm
  obtain ⟨m', hm', hmm'⟩ := Finset.mem_biUnion.1 (support_sum hm)
  exact ⟨m', hm', fun j => (monomial_le_degreeOf j hmm').trans
    ((degreeOf_shift_le a _ j).trans (degreeOf_le_iff.2 fun d hd => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hd)]))⟩

/-- Every monomial of `f` has at most one variable of each block of `blk`, to the first
power. -/
def IsSetPartitioned (blk : σ → ι) (f : MvPolynomial σ R) : Prop :=
  ∀ m ∈ f.support, (∀ v, m v ≤ 1) ∧ Set.InjOn blk (m.support : Set σ)

/-- A set-multilinear polynomial is set-partitioned. -/
theorem IsSetMultilinear.isSetPartitioned {d : ℕ} {blk : σ → Fin d} {S : Finset (Fin d)}
    {f : MvPolynomial σ R} (hf : IsSetMultilinear blk S f) : IsSetPartitioned blk f := by
  classical
  intro m hm
  obtain ⟨x, rfl⟩ := hf m hm
  have h1 (v : σ) (hv : blockMonomial blk S x v ≠ 0) : ∃ h : blk v ∈ S, (x ⟨blk v, h⟩ : σ) = v := by
    rw [blockMonomial_apply] at hv
    by_contra! hcon
    split_ifs at hv with h hx
    exacts [hcon h hx, hv rfl, hv rfl]
  refine ⟨fun v => ?_, fun u hu v hv huv => ?_⟩
  · rw [blockMonomial_apply]
    split_ifs <;> simp
  obtain ⟨_, hxu⟩ := h1 u (Finsupp.mem_support_iff.1 hu)
  obtain ⟨_, hxv⟩ := h1 v (Finsupp.mem_support_iff.1 hv)
  exact hxu.symm.trans ((congrArg (fun i : S => (x i : σ)) (Subtype.ext huv)).trans hxv)

namespace IsSetPartitioned

variable {blk : σ → ι} {f : MvPolynomial σ R}

/-- A shift of a set-partitioned polynomial is set-partitioned. -/
protected theorem shift [CommSemiring A] [Algebra R A] (hf : IsSetPartitioned blk f)
    (a : σ → A) : IsSetPartitioned blk (shift a f) := fun m hm => by
  obtain ⟨m', hm', hle⟩ := exists_le_of_mem_support_shift a hm
  exact ⟨fun v => (hle v).trans ((hf m' hm').1 v),
    (hf m' hm').2.mono (Finset.coe_subset.2 (Finsupp.support_mono hle))⟩

/-- A set-partitioned polynomial has degree at most the number of blocks. -/
theorem totalDegree_le [Fintype ι] (hf : IsSetPartitioned blk f) :
    f.totalDegree ≤ Fintype.card ι := by
  classical
  refine Finset.sup_le fun m hm => ?_
  calc (m.sum fun _ e => e) ≤ ∑ _v ∈ m.support, 1 := Finset.sum_le_sum fun v _ => (hf m hm).1 v
    _ = (m.support.image blk).card := by
      rw [Finset.card_image_of_injOn (hf m hm).2, Finset.card_eq_sum_ones]
    _ ≤ Fintype.card ι := Finset.card_le_univ _

end IsSetPartitioned

/-- When every block is one variable, set-partitioned means multilinear. -/
theorem isSetPartitioned_id_iff {f : MvPolynomial σ R} :
    IsSetPartitioned id f ↔ ∀ i, f.degreeOf i ≤ 1 :=
  ⟨fun h i => degreeOf_le_iff.2 fun m hm => (h m hm).1 i,
    fun h _ hm => ⟨fun v => (monomial_le_degreeOf v hm).trans (h v), Set.injOn_id _⟩⟩

end MvPolynomial
