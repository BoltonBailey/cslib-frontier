/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/Digraph/MatrixTree.lean`)

public import CslibFrontier.Foundations.Combinatorics.Digraph.Arborescence
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The directed matrix-tree theorem

Let `A : Matrix V V R` be a matrix over a commutative ring, read as the arc weights of a complete
weighted digraph on a finite vertex type `V`, and let `r : V`. The *reduced Laplacian* is the
submatrix of the out-degree Laplacian `Matrix.laplacian A = diagonal (fun u => ∑ v, A u v) - A` on
the rows and columns of the vertices other than `r`. Its determinant is the sum, over the spanning
in-arborescences `T` rooted at `r`, of the product of the weights `A v w` of the arcs `v → w` of
`T` (`Cslib.ForMathlib.Digraph.det_laplacian_submatrix_eq_finsum_isInArborescence`). This is
Tutte's directed matrix-tree theorem [Tutte1948]. A spanning in-arborescence rooted at `r` is a
digraph on all of `V` in which `r` has no outgoing arc, every other vertex has exactly one outgoing
arc, and every vertex reaches `r` along arcs (`Digraph.IsInArborescence`, defined with its
parent-function description in `CslibFrontier.Foundations.Combinatorics.Digraph.Arborescence`). Its
arcs point towards the root.

For a digraph `G` with adjacency matrix `Cslib.ForMathlib.Digraph.adjMatrix R G`, the reduced
Laplacian is the out-degree matrix minus the adjacency matrix with the row and column of `r`
deleted, and its determinant is the number of spanning in-arborescences `T ≤ G` rooted at `r`
(`Cslib.ForMathlib.Digraph.det_laplacian_adjMatrix_submatrix_eq_natCard_isInArborescence`).
Out-arborescences, whose arcs point away from the root, are counted by applying these results to
the transposed weight matrix `Aᵀ`, which reverses every arc. The diagonal of `A` (loops) never
contributes.

The proof expands the determinant multilinearly along its rows. Row `v` of the reduced Laplacian
is `∑ u, A v u • (e_v - e_u)`, where `e_r` is read as `0`. The determinant is therefore the sum,
over the *parent functions* `f` assigning to each vertex `v ≠ r` a vertex `f v`, of
`∏ v, A v (f v)` times the determinant of the matrix with rows `e_v - e_{f v}`. That determinant
is `1` when iterating `f` from every vertex reaches `r`: ordered by the number of steps to `r`, the
matrix is triangular with unit diagonal. Otherwise `f` has a cycle avoiding `r`, and the
indicator vector of the vertices that never reach `r` lies in its kernel, so it is `0`. The parent
functions that reach `r` correspond to the in-arborescences rooted at `r`, by `T.Adj v w ↔ w = f v`.

## Main definitions

* `Cslib.ForMathlib.Digraph.adjMatrix`: the adjacency matrix of a digraph.

## Main results

* `Cslib.ForMathlib.Digraph.det_laplacian_submatrix_eq_finsum_isInArborescence`: **the directed
  matrix-tree theorem**, weighted form.
* `Cslib.ForMathlib.Digraph.det_laplacian_submatrix_eq_finsum_reachable`: the same, as a sum over
  parent functions.
* `Cslib.ForMathlib.Digraph.det_laplacian_adjMatrix_submatrix_eq_natCard_isInArborescence`: the
  directed matrix-tree theorem, counting form.
* `Cslib.ForMathlib.Digraph.finsum_isInArborescence_eq_of_balanced`,
  `Cslib.ForMathlib.Digraph.natCard_isInArborescence_eq_of_balanced`: root independence of the
  arborescence weight sum and count on balanced digraphs.

## References

* [W. T. Tutte, *The dissection of equilateral triangles into equilateral triangles*][Tutte1948]
  (Theorem 3.6, according to [Stanley2013], Chapter 10 notes; the primary source was not
  inspected)
* [R. P. Stanley, *Topics in Algebraic Combinatorics*][Stanley2013], Theorem 10.4 (the directed
  matrix-tree theorem for digraphs with parallel arcs and loops)
-/

public section

open Matrix

namespace Cslib.ForMathlib.Digraph

open _root_.Digraph

variable {V : Type*}

variable (R : Type*) [Zero R] [One R] in
/-- The **adjacency matrix** of a digraph: the entry `(v, w)` is `1` if `v → w` is an arc and `0`
otherwise. -/
def adjMatrix (G : Digraph V) [DecidableRel G.Adj] : Matrix V V R :=
  Matrix.of fun v w => if G.Adj v w then 1 else 0

/-- The entries of the adjacency matrix. -/
@[simp]
theorem adjMatrix_apply {R : Type*} [Zero R] [One R] (G : Digraph V) [DecidableRel G.Adj]
    (v w : V) : adjMatrix R G v w = if G.Adj v w then 1 else 0 := by
  rw [adjMatrix, Matrix.of_apply]

/-! ### Parent functions -/

section Parent

variable {r : V}

/-- A parent function, extended by `r ↦ r`. -/
private def withRoot [DecidableEq V] (f : {v // v ≠ r} → V) (v : V) : V :=
  if h : v = r then r else f ⟨v, h⟩

private theorem withRoot_of_ne [DecidableEq V] (f : {v // v ≠ r} → V) {v : V} (h : v ≠ r) :
    withRoot f v = f ⟨v, h⟩ := by
  simp [withRoot, h]

/-- Iterating the parent function reaches `r` from every vertex. -/
private def Acyclic [DecidableEq V] (f : {v // v ≠ r} → V) : Prop :=
  ∀ v, ∃ n, (withRoot f)^[n] v = r

/-- The digraph of a parent function: the arcs `v → f v` for `v ≠ r`. -/
private def toDigraph (f : {v // v ≠ r} → V) : Digraph V where
  Adj v w := ∃ h : v ≠ r, f ⟨v, h⟩ = w

private theorem toDigraph_injective : Function.Injective (toDigraph (r := r)) := by
  intro f g hfg
  funext ⟨v, hv⟩
  have : (toDigraph g).Adj v (f ⟨v, hv⟩) := hfg ▸ ⟨hv, rfl⟩
  obtain ⟨_, h⟩ := this
  exact h.symm

/-- The arcs of the digraph of a parent function are the pairs `(v, f v)`. -/
private theorem setOf_adj_toDigraph (f : {v // v ≠ r} → V) :
    {p : V × V | (toDigraph f).Adj p.1 p.2} =
      Set.range fun v : {v // v ≠ r} => ((v : V), f v) := by
  ext ⟨v, w⟩
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨⟨v, hv⟩, Prod.ext rfl h⟩
  · rintro ⟨⟨u, hu⟩, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hu, rfl⟩

variable [DecidableEq V]

/-- `toDigraph f` is the digraph of the total parent function `withRoot f`. -/
private theorem toDigraph_eq_parentDigraph (f : {v // v ≠ r} → V) :
    toDigraph f = parentDigraph r (withRoot f) := by
  ext v w
  constructor
  · rintro ⟨hv, rfl⟩
    exact ⟨hv, withRoot_of_ne f hv⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨hv, (withRoot_of_ne f hv).symm⟩

private theorem exists_iterate_of_reflTransGen (f : {v // v ≠ r} → V) {v : V}
    (h : Relation.ReflTransGen (toDigraph f).Adj v r) : ∃ n, (withRoot f)^[n] v = r :=
  exists_iterate_eq_of_reflTransGen_parentDigraph (toDigraph_eq_parentDigraph f ▸ h)

private theorem isInArborescence_toDigraph {f : {v // v ≠ r} → V} (hf : Acyclic f) :
    (toDigraph f).IsInArborescence r := by
  rw [toDigraph_eq_parentDigraph]
  exact isInArborescence_parentDigraph_iff.mpr hf

private theorem exists_toDigraph_eq {T : Digraph V} (hT : T.IsInArborescence r) :
    ∃ f : {v // v ≠ r} → V, Acyclic f ∧ toDigraph f = T := by
  obtain ⟨p, hpr, rfl⟩ := hT.exists_parentDigraph_eq
  have hwp : withRoot (fun v : {v // v ≠ r} => p v) = p :=
    funext fun v => by by_cases hv : v = r <;> simp [withRoot, hv, hpr]
  exact ⟨fun v => p v, by rwa [Acyclic, hwp, ← isInArborescence_parentDigraph_iff],
    by rw [toDigraph_eq_parentDigraph, hwp]⟩

/-- Parent functions that reach `r` are equivalent to in-arborescences rooted at `r`. -/
private noncomputable def parentEquiv :
    {f : {v // v ≠ r} → V // Acyclic f} ≃ {T : Digraph V // T.IsInArborescence r} :=
  Equiv.ofBijective (fun f => ⟨toDigraph f.val, isInArborescence_toDigraph f.property⟩)
    ⟨fun _ _ h => Subtype.ext (toDigraph_injective (congrArg Subtype.val h)),
      fun T => by
        obtain ⟨f, hf, hfT⟩ := exists_toDigraph_eq T.property
        exact ⟨⟨f, hf⟩, Subtype.ext hfT⟩⟩

end Parent

/-! ### The determinant expansion -/

section Det

variable [Fintype V] [DecidableEq V] {R : Type*} [CommRing R] {r : V}

/-- The matrix with rows `e_v - e_{f v}`, where `e_r` is read as `0`. -/
private def parentMatrix (f : {v // v ≠ r} → V) : Matrix {v // v ≠ r} {v // v ≠ r} R :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if f i = (j : V) then 1 else 0)

private theorem det_parentMatrix_of_not_acyclic {f : {v // v ≠ r} → V} (hf : ¬ Acyclic f) :
    (parentMatrix f : Matrix _ _ R).det = 0 := by
  classical
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, ∀ n, (withRoot f)^[n] v₀ ≠ r := by
    by_contra! h
    exact hf h
  let C (v : V) : Prop := ∀ n, (withRoot f)^[n] v ≠ r
  have hC (i : {v // v ≠ r}) : C i ↔ C (f i) :=
    ⟨fun h n => by simpa [Function.iterate_succ_apply, withRoot_of_ne f i.property] using h (n + 1),
      fun h n => Nat.casesOn n i.property fun n => by
        simpa [Function.iterate_succ_apply, withRoot_of_ne f i.property] using h n⟩
  let c (j : {v // v ≠ r}) : R := if C j then 1 else 0
  have hker (i : {v // v ≠ r}) : ∑ j, c j • (parentMatrix f : Matrix _ _ R) i j = 0 := by
    simp only [smul_eq_mul, mul_comm (c _), parentMatrix, Matrix.of_apply, sub_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hfi : f i = r
    · rw [Finset.sum_eq_zero fun j _ =>
          ite_eq_right_iff.mpr fun h => absurd (h.symm.trans hfi) j.property, sub_zero]
      exact ite_eq_right fun h => (hC i).1 h 0 hfi
    · rw [Finset.sum_eq_single ⟨f i, hfi⟩
        (fun j _ hj => ite_eq_right_iff.mpr fun h => absurd (Subtype.ext h.symm) hj) (by simp)]
      simp [c, hC i]
  have hcol := det_updateCol_sum (parentMatrix f : Matrix _ _ R) ⟨v₀, hv₀ 0⟩ c
  rw [show (fun k => ∑ i, c i • (parentMatrix f : Matrix _ _ R) k i) = 0 from funext hker,
    show c ⟨v₀, hv₀ 0⟩ = 1 from ite_eq_left hv₀, one_smul] at hcol
  exact hcol.symm.trans (det_eq_zero_of_column_eq_zero ⟨v₀, hv₀ 0⟩ fun _ => by simp)

private theorem det_parentMatrix_of_acyclic {f : {v // v ≠ r} → V} (hf : Acyclic f) :
    (parentMatrix f : Matrix _ _ R).det = 1 := by
  classical
  let d (v : V) : ℕ := Nat.find (hf v)
  have hd (i : {v // v ≠ r}) : d (f i) < d i := by
    have h1 : (withRoot f)^[d i] i = r := Nat.find_spec (hf i)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero fun h0 : d i = 0 =>
      i.property (by rwa [h0, Function.iterate_zero_apply] at h1)
    rw [hm, Function.iterate_succ_apply, withRoot_of_ne f i.property] at h1
    exact hm ▸ Nat.lt_succ_of_le (Nat.find_min' (hf (f i)) h1)
  rw [← det_transpose]
  refine (det_eq_prod_diag_of_weight (parentMatrix f : Matrix _ _ R)ᵀ (fun i => d i)
    fun i j hij h => ?_).trans (Finset.prod_eq_one fun i _ => ?_)
  · simp only [transpose_apply, parentMatrix, Matrix.of_apply, Ne.symm hij, ↓reduceIte,
      zero_sub, ne_eq, neg_eq_zero, ite_eq_right_iff, Classical.not_imp] at h
    exact h.1 ▸ hd j
  · have hne : f i ≠ i := fun h => (hd i).ne (congrArg d h)
    simp [parentMatrix, hne]

open Classical in
/-- The determinant of the parent matrix is `1` for an acyclic parent function and `0`
otherwise. -/
private theorem det_parentMatrix (f : {v // v ≠ r} → V) :
    (parentMatrix f : Matrix _ _ R).det = if Acyclic f then 1 else 0 := by
  split_ifs with hf
  · exact det_parentMatrix_of_acyclic hf
  · exact det_parentMatrix_of_not_acyclic hf

/-- The determinant of the reduced Laplacian expands over parent functions. -/
private theorem det_laplacian_submatrix_eq_sum (A : Matrix V V R) (r : V) :
    (A.laplacian.submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val).det =
      ∑ f : {v // v ≠ r} → V, (∏ i : {v // v ≠ r}, A i (f i)) *
        (parentMatrix f : Matrix _ _ R).det := by
  classical
  have hrow : (A.laplacian.submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val) =
      fun i : {v // v ≠ r} => ∑ u : V, A i u • fun j : {v // v ≠ r} =>
        (if i = j then (1 : R) else 0) - (if u = (j : V) then 1 else 0) := by
    funext i j
    rw [submatrix_apply, laplacian_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hij : i = j
    · subst hij
      simp
    · have : (i : V) ≠ j := fun h => hij (Subtype.ext h)
      simp [hij, this]
  rw [hrow]
  refine ((detRowAlternating : ({v // v ≠ r} → R) [⋀^{v // v ≠ r}]→ₗ[R] R).toMultilinearMap.map_sum
    (fun (i : {v // v ≠ r}) (u : V) => A i u • fun j : {v // v ≠ r} =>
      (if i = j then (1 : R) else 0) - (if u = (j : V) then 1 else 0))).trans
    (Finset.sum_congr rfl fun f _ => ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

/-- **The directed matrix-tree theorem** [Tutte1948]. For a matrix `A` of arc weights over a
commutative ring and a vertex `r`, the determinant of the reduced Laplacian, the submatrix of
`Matrix.laplacian A` on the vertices other than `r`, is the sum, over the spanning
in-arborescences `T` rooted at `r` (arcs directed towards `r`), of the product of the weights
`A v w` of the arcs `v → w` of `T`. The Laplacian is the out-degree one,
`diagonal (fun v => ∑ w, A v w) - A`. Applied to `Aᵀ`, the same statement sums over the
out-arborescences of `A` rooted at `r`. -/
theorem det_laplacian_submatrix_eq_finsum_isInArborescence (A : Matrix V V R) (r : V) :
    (A.laplacian.submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val).det =
      ∑ᶠ (T : Digraph V) (_ : T.IsInArborescence r),
        ∏ᶠ (p : V × V) (_ : T.Adj p.1 p.2), A p.1 p.2 := by
  classical
  rw [det_laplacian_submatrix_eq_sum]
  simp only [det_parentMatrix, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := Acyclic) _ (fun f => by simp),
    ← finsum_subtype_eq_finsum_cond, ← finsum_comp_equiv parentEquiv, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun f _ => ?_
  change _ = ∏ᶠ (p : V × V) (_ : p ∈ {p : V × V | (toDigraph f.val).Adj p.1 p.2}), A p.1 p.2
  rw [setOf_adj_toDigraph, finprod_mem_range (fun a b h => Subtype.ext (congrArg Prod.fst h)),
    finprod_eq_prod_of_fintype]

/-- **The directed matrix-tree theorem**, parent-function form. The determinant of the reduced
Laplacian is the sum, over the *parent functions* `f` assigning to each vertex `v ≠ r` a vertex
`f v` such that following `f` leads from every vertex to `r`, of `∏ v, A v (f v)`. -/
theorem det_laplacian_submatrix_eq_finsum_reachable (A : Matrix V V R) (r : V) :
    (A.laplacian.submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val).det =
      ∑ᶠ (f : {v // v ≠ r} → V)
        (_ : ∀ v, Relation.ReflTransGen (fun v w => ∃ h : v ≠ r, f ⟨v, h⟩ = w) v r),
        ∏ i : {v // v ≠ r}, A i (f i) := by
  classical
  rw [det_laplacian_submatrix_eq_sum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [finsum_eq_if, det_parentMatrix, mul_ite, mul_one, mul_zero]
  exact if_congr ⟨fun h v => (isInArborescence_toDigraph h).reachable v,
    fun h v => exists_iterate_of_reflTransGen f (h v)⟩ rfl rfl

omit [Fintype V] [DecidableEq V] in
open Classical in
/-- The product of the weights `adjMatrix R G` over the arcs of `T` is `1` if `T ≤ G` and `0`
otherwise. -/
private theorem finprod_adjMatrix [Finite V] (G T : Digraph V) [DecidableRel G.Adj] :
    ∏ᶠ (p : V × V) (_ : T.Adj p.1 p.2), adjMatrix R G p.1 p.2 = if T ≤ G then 1 else 0 := by
  have : Fintype V := Fintype.ofFinite V
  split_ifs with hTG
  · exact finprod_mem_eq_one_of_forall_eq_one (s := {p : V × V | T.Adj p.1 p.2})
      fun p hp => by simp [hTG hp]
  · obtain ⟨v, w, hT, hG⟩ : ∃ v w, T.Adj v w ∧ ¬ G.Adj v w := by
      by_contra! h
      exact hTG h
    exact (finprod_mem_eq_toFinset_prod _ {p : V × V | T.Adj p.1 p.2}).trans
      (Finset.prod_eq_zero (i := (v, w)) (by simpa using hT) (by simp [hG]))

/-- **The directed matrix-tree theorem**, counting form [Tutte1948]. For a finite digraph `G` and
a vertex `r`, the determinant of the reduced Laplacian of `G`, the out-degree matrix minus the
adjacency matrix with the row and column of `r` deleted, is the number of spanning
in-arborescences `T ≤ G` rooted at `r` (arcs directed towards `r`). Loops of `G` do not
contribute. -/
theorem det_laplacian_adjMatrix_submatrix_eq_natCard_isInArborescence (R : Type*) [CommRing R]
    (G : Digraph V) [DecidableRel G.Adj] (r : V) :
    ((adjMatrix R G).laplacian.submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val).det =
      Nat.card {T : Digraph V // T ≤ G ∧ T.IsInArborescence r} := by
  classical
  rw [det_laplacian_submatrix_eq_finsum_isInArborescence]
  simp only [finprod_adjMatrix, finsum_eq_if]
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [← ite_and, Finset.sum_boole]
  congr 2
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

omit [DecidableEq V] in
/-- For a balanced weight matrix (`∑ w, A v w = ∑ u, A u v`), the weighted sum of spanning
in-arborescences rooted at `u` equals that rooted at `v`. -/
theorem finsum_isInArborescence_eq_of_balanced (A : Matrix V V R)
    (hbal : ∀ v, ∑ w, A v w = ∑ u, A u v) (u v : V) :
    (∑ᶠ (T : Digraph V) (_ : T.IsInArborescence u),
        ∏ᶠ (p : V × V) (_ : T.Adj p.1 p.2), A p.1 p.2) =
      ∑ᶠ (T : Digraph V) (_ : T.IsInArborescence v),
        ∏ᶠ (p : V × V) (_ : T.Adj p.1 p.2), A p.1 p.2 := by
  classical
  rw [← det_laplacian_submatrix_eq_finsum_isInArborescence A u,
    ← det_laplacian_submatrix_eq_finsum_isInArborescence A v]
  exact Matrix.det_laplacian_submatrix_eq A hbal u v

omit [DecidableEq V] in
/-- For a finite balanced digraph (`∀ v, outdeg v = indeg v`), the number of spanning
in-arborescences rooted at `u` equals that rooted at `v` ([Stanley2013], Corollary 10.3 for
simple digraphs, without assuming connectivity). -/
theorem natCard_isInArborescence_eq_of_balanced (G : Digraph V) [DecidableRel G.Adj]
    (hbal : ∀ v, (Finset.univ.filter fun w => G.Adj v w).card =
      (Finset.univ.filter fun u => G.Adj u v).card) (u v : V) :
    Nat.card {T : Digraph V // T ≤ G ∧ T.IsInArborescence u} =
      Nat.card {T : Digraph V // T ≤ G ∧ T.IsInArborescence v} := by
  classical
  apply Nat.cast_injective (R := ℤ)
  rw [← det_laplacian_adjMatrix_submatrix_eq_natCard_isInArborescence ℤ G u,
    ← det_laplacian_adjMatrix_submatrix_eq_natCard_isInArborescence ℤ G v]
  refine Matrix.det_laplacian_submatrix_eq (adjMatrix ℤ G) (fun x => ?_) u v
  simp only [adjMatrix_apply, Finset.sum_boole, Nat.cast_inj]
  simpa only [Finset.filter_univ_mem] using hbal x

end Det

end Cslib.ForMathlib.Digraph
