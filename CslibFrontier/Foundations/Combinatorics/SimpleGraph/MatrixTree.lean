/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/MatrixTree.lean`)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.OrientedIncidence
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Kirchhoff's matrix-tree theorem

For a finite simple graph `G` and a vertex `r`, the determinant of the reduced Laplacian, the
submatrix of `G.lapMatrix ℤ` on the rows and columns of the vertices other than `r`, is the number
of spanning trees of `G` (`Cslib.ForMathlib.SimpleGraph.det_lapMatrix_submatrix_eq_natCard_isTree`);
this is Kirchhoff's theorem [Kirchhoff1847] in its modern determinant form. A spanning tree is a
subgraph `T ≤ G` on all of `V` with `T.IsTree`. The same holds over any commutative ring
(`Cslib.ForMathlib.SimpleGraph.det_lapMatrix_submatrix_eq_natCard_isTree'`).

Both are the case of all weights `1` of the **weighted matrix-tree theorem**
(`Cslib.ForMathlib.SimpleGraph.det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree`). For
edge weights `w : Sym2 V → R` in a commutative ring, the reduced Laplacian of the weighted
adjacency matrix `Cslib.ForMathlib.SimpleGraph.weightedAdjMatrix G w` has determinant
`∑ T, ∏ e ∈ T.edgeSet, w e`, the sum over the spanning trees `T ≤ G`.

The proof is the standard one by the Cauchy–Binet formula. Write `N'` for the oriented incidence
matrix `Cslib.ForMathlib.SimpleGraph.orientedIncMatrix G` with the row of `r` deleted. Then the
reduced weighted Laplacian is `N' * diagonal w * N'ᵀ`
(`Cslib.ForMathlib.SimpleGraph.orientedIncMatrix_map_mul_diagonal_mul_transpose`), and its
determinant is the sum over the sets `S` of `|V| - 1` edges of `det (N'_S) ^ 2 * ∏ e ∈ S, w e`, by
`Matrix.det_mul_eq_sum_powersetCard_of_equiv`. For any family `g` of edges indexed by the vertices
other than `r` (an edge `g v` need not be incident to `v`):

* if the edges chosen by `g` do not connect a vertex `w` to `r`, the indicator vector of the
  vertices reachable from `w` is a nonzero left kernel vector of `N'_g`, so `det N'_g = 0`
  (`Cslib.ForMathlib.SimpleGraph.det_orientedIncMatrix_submatrix_eq_zero`);
* if they form a connected spanning subgraph, give each vertex `v ≠ r` the chosen edge joining it
  to a neighbour closer to `r`. This bijection makes `N'_g`, up to a permutation of columns,
  triangular for the distance to `r` with diagonal entries `±1`, so `det N'_g ^ 2 = 1`
  (`Cslib.ForMathlib.SimpleGraph.det_orientedIncMatrix_submatrix_sq_eq_one`).

A connected spanning subgraph with `|V| - 1` edges is a spanning tree, and conversely.

As a corollary, the complete graph on `n ≥ 1` vertices has `n ^ (n - 2)` spanning trees
(**Cayley's formula** [Cayley1889],
`Cslib.ForMathlib.SimpleGraph.natCard_isTree_eq_card_pow`): its reduced Laplacian is `n • 1` minus
the all-ones matrix of size `n - 1`, whose determinant is `n ^ (n - 1) * (1 - (n - 1) / n)` by the
matrix determinant lemma.

The directed analogue, Tutte's matrix-tree theorem for arborescences, is in
`CslibFrontier.Foundations.Combinatorics.Digraph.MatrixTree`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.lapMatrix_submatrix_eq_mul_transpose`: the reduced Laplacian is
  `N' * N'ᵀ`.
* `Cslib.ForMathlib.SimpleGraph.det_orientedIncMatrix_submatrix_eq_zero`,
  `Cslib.ForMathlib.SimpleGraph.det_orientedIncMatrix_submatrix_sq_eq_one`,
  `Cslib.ForMathlib.SimpleGraph.det_orientedIncMatrix_submatrix_sq`: the squared minors of `N'` on
  `|V| - 1` columns are `1` on connected spanning subgraphs and `0` otherwise.
* `Cslib.ForMathlib.SimpleGraph.det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree`:
  **the weighted matrix-tree theorem**.
* `Cslib.ForMathlib.SimpleGraph.det_lapMatrix_submatrix_eq_natCard_isTree`: **Kirchhoff's
  matrix-tree theorem**.
* `Cslib.ForMathlib.SimpleGraph.det_lapMatrix_submatrix_eq_natCard_isTree'`: the same over a
  commutative ring.
* `Cslib.ForMathlib.SimpleGraph.natCard_isTree_eq_card_pow`: **Cayley's formula**, there are
  `n ^ (n - 2)` trees on a type with `n ≥ 1` elements.

## References

* [G. Kirchhoff, *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der
  linearen Vertheilung galvanischer Ströme geführt wird*][Kirchhoff1847]
* [A. Cayley, *A theorem on trees*][Cayley1889]
* [C. Godsil, G. Royle, *Algebraic Graph Theory*][GodsilRoyle2001], §13.2, Theorem 13.2.1, proved
  there by deletion and contraction (locator from secondary sources, unverified)
-/

public section

open Matrix Set.powersetCard SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Adjacency in the spanning subgraph whose edges are the values of a family `g` of edges. -/
theorem fromEdgeSet_range_adj {ι : Type*} (g : ι → G.edgeSet) {a b : V} :
    (fromEdgeSet (Set.range fun k => (g k : Sym2 V))).Adj a b ↔
      ∃ k, (g k : Sym2 V) = s(a, b) := by
  rw [fromEdgeSet_adj]
  exact ⟨fun ⟨⟨k, hk⟩, _⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨⟨k, hk⟩, fun h =>
    G.not_isDiag_of_mem_edgeSet (hk ▸ (g k).property) (h ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩⟩

variable [Fintype V] [DecidableEq V]

/-- If the edges of a family `g` indexed by the vertices other than `r` do not connect `w` to `r`,
then the minor of the oriented incidence matrix on the rows `v ≠ r` and the columns `g` vanishes. -/
theorem det_orientedIncMatrix_submatrix_eq_zero {r w : V} (g : {v // v ≠ r} → G.edgeSet)
    (hw : ¬ (fromEdgeSet (Set.range fun k => (g k : Sym2 V))).Reachable r w) :
    ((orientedIncMatrix G).submatrix Subtype.val g).det = 0 := by
  classical
  set H := fromEdgeSet (Set.range fun k => (g k : Sym2 V))
  rw [← exists_vecMul_eq_zero_iff]
  refine ⟨fun v => if H.Reachable w v then 1 else 0,
    fun h => by simpa using congrFun h ⟨w, fun h => hw (h ▸ .refl _)⟩, funext fun k => ?_⟩
  have hadj : H.Adj (g k : Sym2 V).out.1 (g k : Sym2 V).out.2 :=
    (fromEdgeSet_range_adj g).2 ⟨k, (Sym2.mk_fst_out_snd_out _).symm⟩
  have hiff : H.Reachable w (g k : Sym2 V).out.1 ↔ H.Reachable w (g k : Sym2 V).out.2 :=
    ⟨(·.trans hadj.reachable), (·.trans hadj.symm.reachable)⟩
  have hs := Fintype.sum_eq_add_sum_subtype_ne
    (fun v => (if H.Reachable w v then (1 : ℤ) else 0) * orientedIncMatrix G v (g k)) r
  rw [sum_mul_orientedIncMatrix] at hs
  simpa [vecMul, dotProduct, show ¬ H.Reachable w r from fun h => hw h.symm, hiff] using hs.symm

/-- If the edges of a family `g` indexed by the vertices other than `r` form a connected spanning
subgraph, then the square of the minor of the oriented incidence matrix on the rows `v ≠ r` and
the columns `g` is `1`. -/
theorem det_orientedIncMatrix_submatrix_sq_eq_one {r : V} (g : {v // v ≠ r} → G.edgeSet)
    (hc : (fromEdgeSet (Set.range fun k => (g k : Sym2 V))).Connected) :
    ((orientedIncMatrix G).submatrix Subtype.val g).det ^ 2 = 1 := by
  classical
  set H := fromEdgeSet (Set.range fun k => (g k : Sym2 V))
  have hpar (x : V) (hx : x ≠ r) : ∃ u, H.Adj x u ∧ H.dist u r + 1 = H.dist x r := by
    obtain ⟨_ | @⟨_, u, _, h, q⟩, hp⟩ := hc.exists_walk_length_eq_dist x r
    · exact absurd rfl hx
    · obtain ⟨q', hq'⟩ := hc.exists_walk_length_eq_dist u r
      exact ⟨u, h, le_antisymm (hp ▸ Nat.succ_le_succ (dist_le q)) (hq' ▸ dist_le (.cons h q'))⟩
  choose par hparadj hpardist using fun v : {v // v ≠ r} => hpar v v.property
  choose p hp using fun v : {v // v ≠ r} => (fromEdgeSet_range_adj g).1 (hparadj v)
  have hpinj : Function.Injective p := fun v w hvw =>
    (Sym2.eq_iff.1 ((hp v).symm.trans (hvw ▸ hp w))).elim (fun h => Subtype.ext h.1)
      fun _ => by grind [hpardist v, hpardist w]
  let π : Equiv.Perm {v // v ≠ r} := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpinj)
  have hmem (v : {v // v ≠ r}) (u : V) : u ∈ (g (π v) : Sym2 V) ↔ u = v ∨ u = par v :=
    hp v ▸ Sym2.mem_iff
  have hsq : ((orientedIncMatrix G).submatrix Subtype.val g).det ^ 2 =
      ((orientedIncMatrix G).submatrix Subtype.val (g ∘ π)).det ^ 2 := by
    have hdet := det_permute' π ((orientedIncMatrix G).submatrix Subtype.val g)
    rw [submatrix_submatrix, Function.comp_id, Int.cast_id] at hdet
    rw [hdet, mul_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, one_mul]
  rw [hsq, det_eq_prod_diag_of_weight ((orientedIncMatrix G).submatrix Subtype.val (g ∘ π))
      (fun u => H.dist (u : V) r) fun u v huv hne =>
        ((hmem v u).1 (by_contra fun hu => hne (orientedIncMatrix_eq_zero_of_notMem hu))).elim
          (fun h => absurd (Subtype.ext h) huv) fun h => by grind [hpardist v],
    ← Finset.prod_pow]
  exact Finset.prod_eq_one fun v _ => by
    simp [sq, orientedIncMatrix_mul_self, (hmem v v).2 (.inl rfl)]

/-- The square of the minor of the oriented incidence matrix on the rows `v ≠ r` and the columns
`g` is `1` if the edges chosen by `g` form a connected spanning subgraph, and `0` otherwise. -/
theorem det_orientedIncMatrix_submatrix_sq {r : V} (g : {v // v ≠ r} → G.edgeSet) :
    ((orientedIncMatrix G).submatrix Subtype.val g).det ^ 2 =
      if (fromEdgeSet (Set.range fun k => (g k : Sym2 V))).Connected then 1 else 0 :=
  if hc : _ then (ite_eq_left hc).symm ▸ det_orientedIncMatrix_submatrix_sq_eq_one g hc else
    let ⟨w, hw⟩ := not_forall.1 fun h => hc ((connected_iff_exists_forall_reachable _).2 ⟨r, h⟩)
    by simp [hc, det_orientedIncMatrix_submatrix_eq_zero g hw]

variable [DecidableRel G.Adj]

/-- The reduced Laplacian on the vertices other than `r` is `N' * N'ᵀ`, where `N'` is the oriented
incidence matrix with the row of `r` deleted. -/
theorem lapMatrix_submatrix_eq_mul_transpose (r : V) :
    (G.lapMatrix ℤ).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val =
      (orientedIncMatrix G).submatrix (Subtype.val : {v // v ≠ r} → V) id *
        ((orientedIncMatrix G).submatrix (Subtype.val : {v // v ≠ r} → V) id)ᵀ := by
  rw [← orientedIncMatrix_mul_transpose, submatrix_mul _ _ _ _ _ Function.bijective_id]
  rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The edge set of the spanning subgraph on a set of edges of `G` is that set. -/
private theorem edgeSet_fromEdgeSet_image (s : Set G.edgeSet) :
    (fromEdgeSet (Subtype.val '' s)).edgeSet = Subtype.val '' s := by
  rw [edgeSet_fromEdgeSet]
  exact sdiff_eq_left.2 <|
    Set.disjoint_left.2 fun _ ⟨y, _, hy⟩ => G.not_isDiag_of_mem_edgeSet (hy ▸ y.property)

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- On a vertex type with `m + 1` elements, the sets of `m` edges of `G` that form a connected
spanning subgraph correspond to the spanning trees of `G`. -/
private theorem bijective_spanningTree {m : ℕ} (hm : Fintype.card V = m + 1) :
    ∃ h : ∀ s : {s : Set.powersetCard G.edgeSet m //
        (fromEdgeSet (Subtype.val '' (s : Set G.edgeSet))).Connected},
        fromEdgeSet (Subtype.val '' (s.val : Set G.edgeSet)) ≤ G ∧
          (fromEdgeSet (Subtype.val '' (s.val : Set G.edgeSet))).IsTree,
      Function.Bijective fun s => (⟨_, h s⟩ : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}) := by
  classical
  have hcard (s : Set G.edgeSet) : Nat.card (fromEdgeSet (Subtype.val '' s)).edgeSet = s.ncard := by
    rw [edgeSet_fromEdgeSet_image, Nat.card_coe_set_eq,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  refine ⟨fun s => ⟨edgeSet_subset_edgeSet.1 <| (edgeSet_fromEdgeSet_image _).trans_subset
        (Set.image_subset_iff.2 fun y _ => y.property),
      isTree_iff_connected_and_card.2 ⟨s.property, by
        rw [hcard, ncard_eq, Nat.card_eq_fintype_card, hm]⟩⟩,
    fun s t hst => Subtype.ext <| Subtype.ext <| SetLike.coe_injective <|
      Set.image_injective.mpr Subtype.val_injective <|
        show Subtype.val '' (s.val : Set G.edgeSet) = Subtype.val '' (t.val : Set G.edgeSet) by
          simpa only [edgeSet_fromEdgeSet_image] using congrArg (fun x => x.val.edgeSet) hst,
    fun ⟨T, hle, htree⟩ => ?_⟩
  let S : Finset G.edgeSet := (Subtype.val ⁻¹' T.edgeSet).toFinset
  have hT : fromEdgeSet (Subtype.val '' (S : Set G.edgeSet)) = T := edgeSet_inj.1 <| by
    rw [edgeSet_fromEdgeSet_image, Set.coe_toFinset, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 (edgeSet_subset_edgeSet.2 hle)]
  exact ⟨⟨⟨S, Nat.add_right_cancel <| by
    rw [← hm, ← Nat.card_eq_fintype_card, ← (isTree_iff_connected_and_card.1 htree).2,
      ← hT, hcard, Set.ncard_coe_finset]⟩, hT.symm ▸ htree.connected⟩, Subtype.ext hT⟩

/-- **The weighted matrix-tree theorem** [Kirchhoff1847]. For edge weights `w : Sym2 V → R` in a
commutative ring and every vertex `r` of a finite simple graph `G`, the determinant of the reduced
weighted Laplacian, the submatrix of `(weightedAdjMatrix G w).laplacian` on the vertices other
than `r`, is the sum over the spanning trees `T ≤ G` of the product of the weights of the edges
of `T`. -/
theorem det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree {R : Type*} [CommRing R]
    (w : Sym2 V → R) (r : V) :
    ((weightedAdjMatrix G w).laplacian.submatrix (Subtype.val : {v // v ≠ r} → V)
        Subtype.val).det =
      ∑ᶠ (T : SimpleGraph V) (_ : T ≤ G ∧ T.IsTree), ∏ᶠ e ∈ T.edgeSet, w e := by
  classical
  set m := Fintype.card {v // v ≠ r}
  let e : {v // v ≠ r} ≃ Fin m := Fintype.equivFin _
  let _ : LinearOrder G.edgeSet :=
    LinearOrder.lift' (Fintype.equivFin G.edgeSet) (Fintype.equivFin G.edgeSet).injective
  have hcardV : Fintype.card V = m + 1 :=
    (Fintype.card_congr (Equiv.optionSubtypeNe r)).symm.trans Fintype.card_option
  set N : Matrix {v // v ≠ r} G.edgeSet R :=
    ((orientedIncMatrix G).map (Int.cast : ℤ → R)).submatrix Subtype.val id
  obtain ⟨_, hbij⟩ := bijective_spanningTree (G := G) hcardV
  rw [← orientedIncMatrix_map_mul_diagonal_mul_transpose,
    submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_mul _ _ _ _ _ Function.bijective_id]
  change ((N * diagonal fun x : G.edgeSet => w x) * Nᵀ).det = _
  rw [det_mul_eq_sum_powersetCard_of_equiv e]
  calc ∑ s : Set.powersetCard G.edgeSet m, _
      = ∑ s : Set.powersetCard G.edgeSet m,
          if (fromEdgeSet (Subtype.val '' (s : Set G.edgeSet))).Connected then
            ∏ᶠ x ∈ (fromEdgeSet (Subtype.val '' (s : Set G.edgeSet))).edgeSet, w x
          else 0 := Finset.sum_congr rfl fun s _ => by
        set g := ofFinEmbEquiv.symm s ∘ e
        have hinj : Function.Injective fun k => ((g k : G.edgeSet) : Sym2 V) :=
          Subtype.val_injective.comp ((ofFinEmbEquiv.symm s).injective.comp e.injective)
        have hr : Set.range (fun k => ((g k : G.edgeSet) : Sym2 V)) =
            Subtype.val '' (s : Set G.edgeSet) :=
          (Set.range_comp Subtype.val g).trans <| congrArg (Subtype.val '' ·) <|
            (EquivLike.range_comp _ _).trans (Set.ext (mem_range_ofFinEmbEquiv_symm_iff_mem s))
        rw [← transpose_submatrix, det_transpose,
          show (N * diagonal fun x : G.edgeSet => w x).submatrix id g =
              N.submatrix id g * diagonal fun k => w (g k) from
            Matrix.ext fun _ _ => by simp [mul_diagonal],
          det_mul, det_diagonal,
          show (N.submatrix id g).det = (((orientedIncMatrix G).submatrix Subtype.val g).det : R)
            from (Int.cast_det _).symm,
          mul_right_comm, ← sq, ← Int.cast_pow, det_orientedIncMatrix_submatrix_sq]
        simp only [hr]
        split_ifs
        · rw [Int.cast_one, one_mul, edgeSet_fromEdgeSet_image, ← hr, finprod_mem_range hinj,
            finprod_eq_prod_of_fintype]
        · simp
    _ = _ := by
        rw [← Finset.sum_filter, Finset.sum_subtype (p := fun s : Set.powersetCard G.edgeSet m =>
            (fromEdgeSet (Subtype.val '' (s : Set G.edgeSet))).Connected) _ (fun _ => by simp),
          ← finsum_subtype_eq_finsum_cond, ← finsum_comp_equiv (Equiv.ofBijective _ hbij),
          finsum_eq_sum_of_fintype]
        rfl

/-- **Kirchhoff's matrix-tree theorem over a commutative ring**: the determinant of the reduced
Laplacian `G.lapMatrix R` on the vertices other than `r` is the number of spanning trees of `G`,
cast to `R`. This is the case of all weights `1` of
`Cslib.ForMathlib.SimpleGraph.det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree`. -/
theorem det_lapMatrix_submatrix_eq_natCard_isTree' (R : Type*) [CommRing R] (r : V) :
    ((G.lapMatrix R).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val).det =
      Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := by
  classical
  rw [lapMatrix_eq_laplacian_weightedAdjMatrix,
    det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree]
  simp only [finprod_one]
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  simp [Nat.card_eq_fintype_card]

/-- **Kirchhoff's matrix-tree theorem** [Kirchhoff1847], in its modern determinant form
([GodsilRoyle2001], §13.2, Theorem 13.2.1; locator from secondary sources, unverified). For
every vertex `r` of a finite simple graph `G`, the determinant of the reduced Laplacian, the
submatrix of `G.lapMatrix ℤ` on the vertices other than `r`, is the number of spanning trees
`T ≤ G` of `G`. -/
theorem det_lapMatrix_submatrix_eq_natCard_isTree (r : V) :
    ((G.lapMatrix ℤ).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val).det =
      Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree} :=
  det_lapMatrix_submatrix_eq_natCard_isTree' ℤ r

/-- The Laplacian over a commutative ring is the image of the integer Laplacian. -/
theorem lapMatrix_eq_map_intCast (R : Type*) [CommRing R] :
    G.lapMatrix R = (G.lapMatrix ℤ).map (Int.castRingHom R) := by
  ext u w
  by_cases huw : u = w <;> by_cases hadj : G.Adj u w <;>
    simp [lapMatrix, degMatrix, adjMatrix_apply, huw, hadj]

omit [DecidableEq V] in
/-- **Cayley's formula**: there are `n ^ (n - 2)` trees on a type with `n ≥ 1` elements, that is,
the complete graph on `n` labelled vertices has `n ^ (n - 2)` spanning trees [Cayley1889]. The
proof applies the matrix-tree theorem
`Cslib.ForMathlib.SimpleGraph.det_lapMatrix_submatrix_eq_natCard_isTree'` to `⊤` over `ℚ`. -/
theorem natCard_isTree_eq_card_pow [Nonempty V] :
    Nat.card {T : SimpleGraph V // T.IsTree} = Fintype.card V ^ (Fintype.card V - 2) := by
  classical
  obtain ⟨r⟩ := ‹Nonempty V›
  set n := Fintype.card V with hn
  have hm : Fintype.card {v // v ≠ r} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp :
    {T : SimpleGraph V // T.IsTree} ≃ {T : SimpleGraph V // T ≤ ⊤ ∧ T.IsTree})]
  apply Nat.cast_injective (R := ℚ)
  rw [← det_lapMatrix_submatrix_eq_natCard_isTree' (G := (⊤ : SimpleGraph V)) ℚ r]
  have h1 : 1 ≤ n := Fintype.card_pos
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set u : {v // v ≠ r} → ℚ := fun _ => 1
  have hsub : (lapMatrix ℚ (⊤ : SimpleGraph V)).submatrix (Subtype.val : {v // v ≠ r} → V)
      Subtype.val = (n : ℚ) • (1 + replicateCol Unit (-(n : ℚ)⁻¹ • u) * replicateRow Unit u) := by
    rw [← vecMulVec_eq]
    ext i j
    by_cases hij : i = j <;>
      simp [lapMatrix, degMatrix, ← completeGraph_eq_top, u, vecMulVec_apply, ← hn,
        Nat.cast_sub h1, mul_add, hn', sub_eq_add_neg, Subtype.val_injective.ne_iff, hij]
  rw [hsub, det_smul, det_one_add_replicateCol_mul_replicateRow, hm]
  simp only [u, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, hm, nsmul_eq_mul]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · rw [show n = 1 by omega]
    norm_num
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h2
    rw [hk]
    push_cast
    field_simp
    ring

end Cslib.ForMathlib.SimpleGraph
