/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/LinearAlgebra/Matrix/Vertex.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-!
# Vertices of polyhedra given by inequality systems

For a matrix `A : Matrix κ ι K` and a vector `b : κ → K` over a linearly ordered field, consider
the polyhedron `{x | A *ᵥ x ≤ b}`. The rows that hold with equality at `x` are its *tight rows*
(`Matrix.tightRows`), and `x` is a *vertex* (`Matrix.IsVertex`) if it is feasible and the
normals of its tight rows span the dual space, that is, only `v = 0` satisfies `(A *ᵥ v) k = 0` on
every tight row `k`. This is the algebraic description of a vertex (a basic feasible solution): a
feasible point is the unique point of a `0`-dimensional face exactly when its tight rows have
full rank ([Schrijver1986], Section 8.5; [Ziegler1995], Lecture 2).

The system is *nondegenerate* (`Matrix.IsNondegenerateSystem`) if no feasible point has more than
`card ι` tight rows; then every vertex has exactly `card ι` tight rows. A bounded nondegenerate
polyhedron is simple, and its graph has a purely combinatorial description, which is what the
Lemke–Howson algorithm walks on. Under nondegeneracy and the boundedness hypothesis
`∀ v, A *ᵥ v ≤ 0 → v = 0` (the recession cone is trivial):

* every feasible point with at least `card ι` tight rows is a vertex
  (`Matrix.isVertex_of_card_tightRows`);
* *pivoting*: for each tight row `l` of a vertex `x` there is exactly one other vertex
  `Matrix.pivotVertex A b x l` at which all tight rows of `x` except `l` stay tight
  (`Matrix.IsVertex.pivotVertex_spec`, `Matrix.IsVertex.eq_pivotVertex`); it is the other end
  of the edge obtained by relaxing row `l`, found by the minimum ratio test;
* two vertices are adjacent (`Matrix.VertexAdj`: they share `card ι - 1` tight rows) iff one is
  obtained from the other by a pivot (`Matrix.vertexAdj_iff_exists_pivotVertex`), and distinct
  dropped rows give distinct neighbours (`Matrix.IsVertex.pivotVertex_injOn`). So a vertex has
  exactly `card ι` neighbours.

Vertices are determined by their tight rows (`Matrix.IsVertex.eq_of_tightRows_subset`), so a
polyhedron has finitely many vertices (`Matrix.setOf_isVertex_finite`).

## Main definitions

* `Matrix.tightRows`: the rows of `A *ᵥ x ≤ b` that are tight at `x`.
* `Matrix.IsVertex`: `x` is a vertex of `{x | A *ᵥ x ≤ b}`.
* `Matrix.IsNondegenerateSystem`: no feasible point has more than `card ι` tight rows.
* `Matrix.pivotVertex`: the vertex reached from `x` by dropping the tight row `l`.
* `Matrix.VertexAdj`: adjacency of vertices of a nondegenerate system.

## Main results

* `Matrix.IsVertex.card_le_card_tightRows`: a vertex has at least `card ι` tight rows.
* `Matrix.IsVertex.eq_of_tightRows_subset`, `Matrix.setOf_isVertex_finite`.
* `Matrix.isVertex_iff_card_tightRows`: for a bounded nondegenerate system, the vertices are the
  feasible points with exactly `card ι` tight rows.
* `Cslib.ForMathlib.Matrix.isVertex_of_midpoint_extreme`: a feasible point that is not the
  midpoint of two distinct feasible points is a vertex.
* `Cslib.ForMathlib.Matrix.exists_isVertex_of_mulVec_eq_zero`: every nonempty line-free polyhedron
  (`ker A = 0`) admits a vertex.
* `Matrix.IsVertex.exists_pivot`, `Matrix.IsVertex.eq_of_erase_subset`: existence and uniqueness
  of the pivot.
* `Matrix.vertexAdj_iff_exists_pivotVertex`, `Matrix.IsVertex.pivotVertex_injOn`.

## References

* [Schrijver1986], Sections 8.5 and 11.2
* [Ziegler1995], Lecture 2 and Section 3.2
-/

public section

open Finset

namespace Matrix

variable {K : Type*} [Field K] [LinearOrder K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The rows of the system `A *ᵥ x ≤ b` that are tight (hold with equality) at `x`. -/
def tightRows (A : Matrix κ ι K) (b : κ → K) (x : ι → K) : Finset κ :=
  {k | (A *ᵥ x) k = b k}

/-- `x` is a *vertex* (basic feasible solution) of the polyhedron `{x | A *ᵥ x ≤ b}`: it is
feasible, and the only vector orthogonal to the normals of all its tight rows is `0`. -/
def IsVertex (A : Matrix κ ι K) (b : κ → K) (x : ι → K) : Prop :=
  A *ᵥ x ≤ b ∧ ∀ v : ι → K, (∀ k ∈ tightRows A b x, (A *ᵥ v) k = 0) → v = 0

/-- The system `A *ᵥ x ≤ b` is *nondegenerate* if no feasible point has more than `card ι` tight
rows. -/
def IsNondegenerateSystem (A : Matrix κ ι K) (b : κ → K) : Prop :=
  ∀ x, A *ᵥ x ≤ b → #(tightRows A b x) ≤ Fintype.card ι

/-- Two vertices of `A *ᵥ x ≤ b` are *adjacent* if they are distinct and share at least
`card ι - 1` tight rows. For a bounded nondegenerate system adjacent pairs correspond to the edges
of the polyhedron ([Schrijver1986], Section 8.5); that geometric statement is not formalized here.
What is proved is the pivot characterization `Matrix.vertexAdj_iff_exists_pivotVertex`. -/
def VertexAdj [DecidableEq κ] (A : Matrix κ ι K) (b : κ → K) (x y : ι → K) : Prop :=
  IsVertex A b x ∧ IsVertex A b y ∧ x ≠ y ∧
    Fintype.card ι ≤ #(tightRows A b x ∩ tightRows A b y) + 1

variable {A : Matrix κ ι K} {b : κ → K} {x y : ι → K}

@[simp]
theorem mem_tightRows {k : κ} : k ∈ tightRows A b x ↔ (A *ᵥ x) k = b k := by
  simp [tightRows]

theorem isVertex_iff :
    IsVertex A b x ↔ A *ᵥ x ≤ b ∧ ∀ v : ι → K, (∀ k ∈ tightRows A b x, (A *ᵥ v) k = 0) → v = 0 :=
  Iff.rfl

theorem isNondegenerateSystem_iff :
    IsNondegenerateSystem A b ↔ ∀ x, A *ᵥ x ≤ b → #(tightRows A b x) ≤ Fintype.card ι :=
  Iff.rfl

/-- A vertex is feasible. -/
theorem IsVertex.mulVec_le (h : IsVertex A b x) : A *ᵥ x ≤ b := h.1

theorem vertexAdj_iff [DecidableEq κ] :
    VertexAdj A b x y ↔ IsVertex A b x ∧ IsVertex A b y ∧ x ≠ y ∧
    Fintype.card ι ≤ #(tightRows A b x ∩ tightRows A b y) + 1 :=
  Iff.rfl

theorem VertexAdj.symm [DecidableEq κ] (h : VertexAdj A b x y) : VertexAdj A b y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, inter_comm (tightRows A b x) _ ▸ h.2.2.2⟩

theorem VertexAdj.ne [DecidableEq κ] (h : VertexAdj A b x y) : x ≠ y := h.2.2.1


/-- The linear map `v ↦ A *ᵥ v` followed by restriction to the rows in `s`. -/
private def restrictRows (A : Matrix κ ι K) (s : Finset κ) : (ι → K) →ₗ[K] (s → K) :=
  (LinearMap.funLeft K K ((↑) : s → κ)).comp (Matrix.mulVecLin A)

private theorem restrictRows_injective (h : IsVertex A b x) :
    Function.Injective (restrictRows A (tightRows A b x)) :=
  LinearMap.ker_eq_bot.1 <| LinearMap.ker_eq_bot'.2 fun v hv =>
    h.2 v fun k hk => congrFun hv ⟨k, hk⟩

/-- A vertex has at least `card ι` tight rows. -/
theorem IsVertex.card_le_card_tightRows (h : IsVertex A b x) :
    Fintype.card ι ≤ #(tightRows A b x) := by
  have := LinearMap.finrank_le_finrank_of_injective (restrictRows_injective h)
  rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at this

/-- A vertex is the only point of the polyhedron's affine space on which its tight rows are tight:
if they are all tight at `y`, then `y = x`. -/
theorem IsVertex.eq_of_tightRows_subset (hx : IsVertex A b x)
    (h : tightRows A b x ⊆ tightRows A b y) : y = x :=
  sub_eq_zero.1 <| hx.2 (y - x) fun k hk => by
    rw [mulVec_sub, Pi.sub_apply, mem_tightRows.1 hk, mem_tightRows.1 (h hk), sub_self]

/-- A vertex is determined by its set of tight rows. -/
theorem IsVertex.eq_of_tightRows_eq (hx : IsVertex A b x)
    (h : tightRows A b x = tightRows A b y) : x = y :=
  (hx.eq_of_tightRows_subset h.subset).symm

/-- A polyhedron has finitely many vertices. -/
theorem setOf_isVertex_finite : {x | IsVertex A b x}.Finite :=
  Set.Finite.of_finite_image (f := tightRows A b) (Set.toFinite _)
    fun _ hx _ _ h => IsVertex.eq_of_tightRows_eq hx h

/-- In a nondegenerate system, every vertex has exactly `card ι` tight rows. -/
theorem IsVertex.card_tightRows (hnd : IsNondegenerateSystem A b) (hx : IsVertex A b x) :
    #(tightRows A b x) = Fintype.card ι :=
  le_antisymm (hnd x hx.1) hx.card_le_card_tightRows

/-- Permuting the rows of `A *ᵥ x ≤ b` by `e : κ' ≃ κ` permutes the tight rows by `e.symm`. -/
theorem tightRows_submatrix_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (A : Matrix κ ι K) (b : κ → K) (x : ι → K) :
    tightRows (A.submatrix e id) (b ∘ e) x = (tightRows A b x).map e.symm.toEmbedding := by
  have hmul : (A.submatrix e id) *ᵥ x = (A *ᵥ x) ∘ e :=
    A.submatrix_mulVec_equiv x e (.refl ι)
  ext k'
  simp only [mem_tightRows, hmul, Function.comp_apply, mem_map_equiv, Equiv.symm_symm]

/-- Permuting the rows of `A *ᵥ x ≤ b` by an equivalence preserves vertices. -/
theorem isVertex_submatrix_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ) :
    IsVertex (A.submatrix e id) (b ∘ e) x ↔ IsVertex A b x := by
  have hmul (v : ι → K) : (A.submatrix e id) *ᵥ v = (A *ᵥ v) ∘ e :=
    A.submatrix_mulVec_equiv v e (.refl ι)
  simp only [IsVertex, tightRows_submatrix_equiv, hmul, Pi.le_def, Function.comp_apply,
    e.forall_congr_left, Equiv.apply_symm_apply, mem_map_equiv, Equiv.symm_symm]

/-- Permuting the rows of `A *ᵥ x ≤ b` by an equivalence preserves nondegeneracy. -/
theorem isNondegenerateSystem_submatrix_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ) :
    IsNondegenerateSystem (A.submatrix e id) (b ∘ e) ↔ IsNondegenerateSystem A b := by
  have hmul (v : ι → K) : (A.submatrix e id) *ᵥ v = (A *ᵥ v) ∘ e :=
    A.submatrix_mulVec_equiv v e (.refl ι)
  simp only [IsNondegenerateSystem, tightRows_submatrix_equiv, card_map, hmul, Pi.le_def,
    Function.comp_apply, e.forall_congr_left, Equiv.apply_symm_apply]

/-- If a point `y ≠ x` keeps all tight rows of the vertex `x` except `l` tight, then `l` is not
tight at `y`. -/
theorem IsVertex.notMem_tightRows_of_erase_subset [DecidableEq κ] (hx : IsVertex A b x) {l : κ}
    (hyx : y ≠ x) (hyT : (tightRows A b x).erase l ⊆ tightRows A b y) :
    l ∉ tightRows A b y := fun h =>
  hyx <| hx.eq_of_tightRows_subset fun k hk => by
    by_cases hkl : k = l
    · exact hkl ▸ h
    · exact hyT (mem_erase.2 ⟨hkl, hk⟩)

variable [IsStrictOrderedRing K]

omit [Fintype κ] in
/-- Ray shooting, the minimum ratio test: from a feasible `x`, moving in a direction `v` that
increases some row, the largest feasible step `t` makes some row `c` with `0 < (A *ᵥ v) c` tight. -/
theorem exists_tight_add_smul [Finite κ] (hx : A *ᵥ x ≤ b) {v : ι → K} {c : κ}
    (hc : 0 < (A *ᵥ v) c) :
    ∃ t : K, ∃ c, 0 < (A *ᵥ v) c ∧ A *ᵥ (x + t • v) ≤ b ∧ (A *ᵥ (x + t • v)) c = b c := by
  have := Fintype.ofFinite κ
  obtain ⟨c₀, hc₀s, hc₀⟩ := exists_min_image ({k | 0 < (A *ᵥ v) k} : Finset κ)
    (fun k => (b k - (A *ᵥ x) k) / (A *ᵥ v) k) ⟨c, by simp [hc]⟩
  have hpos : 0 < (A *ᵥ v) c₀ := by simpa using hc₀s
  refine ⟨(b c₀ - (A *ᵥ x) c₀) / (A *ᵥ v) c₀, c₀, hpos, fun k => ?_, ?_⟩
  · simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_or_gt ((A *ᵥ v) k) 0 with hk | hk
    · have := mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.2 (hx c₀)) hpos.le) hk
      linarith [hx k]
    · linarith [(le_div_iff₀ hk).1 (hc₀ k (by simp [hk]))]
  · simp [mulVec_add, mulVec_smul, div_mul_cancel₀ _ hpos.ne']

/-- In a bounded nondegenerate system, a feasible point with at least `card ι` tight rows is a
vertex. -/
theorem isVertex_of_card_tightRows (hnd : IsNondegenerateSystem A b)
    (hrec : ∀ v, A *ᵥ v ≤ 0 → v = 0) (hx : A *ᵥ x ≤ b)
    (hcard : Fintype.card ι ≤ #(tightRows A b x)) : IsVertex A b x := by
  classical
  refine ⟨hx, fun v hv => ?_⟩
  by_contra hne
  obtain ⟨c, hc⟩ : ∃ c, 0 < (A *ᵥ v) c := by
    simpa [Pi.le_def] using fun h : A *ᵥ v ≤ 0 => hne (hrec v h)
  obtain ⟨t, c', hc', hle, htight⟩ := exists_tight_add_smul hx hc
  have hsub : insert c' (tightRows A b x) ⊆ tightRows A b (x + t • v) := fun k hk => by
    rcases mem_insert.1 hk with rfl | hk
    · exact mem_tightRows.2 htight
    · simp [mulVec_add, mulVec_smul, hv k hk, mem_tightRows.1 hk]
  have h1 := (card_insert_of_notMem fun h => (hv c' h ▸ hc').false) ▸ card_le_card hsub
  have := hnd _ hle
  omega

/-- The vertices of a bounded nondegenerate system are its feasible points with exactly `card ι`
tight rows. -/
theorem isVertex_iff_card_tightRows (hnd : IsNondegenerateSystem A b)
    (hrec : ∀ v, A *ᵥ v ≤ 0 → v = 0) :
    IsVertex A b x ↔ A *ᵥ x ≤ b ∧ #(tightRows A b x) = Fintype.card ι :=
  ⟨fun hx => ⟨hx.1, hx.card_tightRows hnd⟩,
    fun h => isVertex_of_card_tightRows hnd hrec h.1 h.2.ge⟩

variable [DecidableEq κ]

/-- **Pivoting, existence.** In a bounded nondegenerate system, for every tight row `l` of a vertex
`x` there is another vertex at which all other tight rows of `x` stay tight. -/
theorem IsVertex.exists_pivot (hnd : IsNondegenerateSystem A b)
    (hrec : ∀ v, A *ᵥ v ≤ 0 → v = 0) (hx : IsVertex A b x) {l : κ} (hl : l ∈ tightRows A b x) :
    ∃ y, IsVertex A b y ∧ y ≠ x ∧ (tightRows A b x).erase l ⊆ tightRows A b y := by
  set T := tightRows A b x
  have hT : #T = Fintype.card ι := hx.card_tightRows hnd
  have hsurj : Function.Surjective (restrictRows A T) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank <| by
      simp [Module.finrank_fintype_fun_eq_card, hT]).1 (restrictRows_injective hx)
  obtain ⟨v, hv⟩ := hsurj fun k => if (k : κ) = l then -1 else 0
  have hvT (k) (hk : k ∈ T) : (A *ᵥ v) k = if k = l then -1 else 0 := congrFun hv ⟨k, hk⟩
  have hv0 : ¬ A *ᵥ v ≤ 0 := fun h => by simpa [hrec v h] using hvT l hl
  obtain ⟨c, hc⟩ : ∃ c, 0 < (A *ᵥ v) c := by simpa [Pi.le_def] using hv0
  obtain ⟨t, c', hc', hle, htight⟩ := exists_tight_add_smul hx.1 hc
  have hc'T : c' ∉ T := fun h => absurd (hvT c' h) (by split_ifs <;> linarith)
  have hsub : insert c' (T.erase l) ⊆ tightRows A b (x + t • v) := fun k hk => by
    rcases mem_insert.1 hk with rfl | hk
    · exact mem_tightRows.2 htight
    · obtain ⟨hkl, hkT⟩ := mem_erase.1 hk
      simp [mulVec_add, mulVec_smul, hvT k hkT, hkl, mem_tightRows.1 hkT]
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem fun h => hc'T (mem_of_mem_erase h), card_erase_of_mem hl, hT] at h1
  have : 0 < Fintype.card ι := hT ▸ card_pos.2 ⟨l, hl⟩
  refine ⟨x + t • v, isVertex_of_card_tightRows hnd hrec hle (by omega),
    fun h => hc'T (mem_tightRows.2 (h ▸ htight)), fun k hk => hsub (mem_insert_of_mem hk)⟩

/-- The direction from a vertex `x` to a pivot `y` (dropping `l`) strictly decreases row `l`, and
some row not tight at `x` becomes tight at `y` while strictly increasing. -/
private theorem IsVertex.pivot_aux (hnd : IsNondegenerateSystem A b) (hx : IsVertex A b x)
    {l : κ} (hl : l ∈ tightRows A b x) (hy : IsVertex A b y) (hyx : y ≠ x)
    (hyT : (tightRows A b x).erase l ⊆ tightRows A b y) :
    (A *ᵥ (y - x)) l < 0 ∧ ∃ c, 0 < (A *ᵥ (y - x)) c ∧ (A *ᵥ y) c = b c := by
  have hlnot := hx.notMem_tightRows_of_erase_subset hyx hyT
  have hl' : (A *ᵥ (y - x)) l < 0 := by
    rw [mulVec_sub, Pi.sub_apply, mem_tightRows.1 hl]
    exact sub_neg.2 ((hy.1 l).lt_of_ne fun h => hlnot (mem_tightRows.2 h))
  obtain ⟨c, hcy, hcT⟩ := not_subset.1 fun h =>
    (((hx.card_tightRows hnd).trans_le hy.card_le_card_tightRows).trans (card_le_card h)).not_gt
      (card_erase_lt_of_mem hl)
  refine ⟨hl', c, ?_, mem_tightRows.1 hcy⟩
  rw [mulVec_sub, Pi.sub_apply, mem_tightRows.1 hcy, sub_pos]
  exact (hx.1 c).lt_of_ne fun h => hcT (mem_erase.2 ⟨fun hcl => hlnot (hcl ▸ hcy),
    mem_tightRows.2 h⟩)

/-- **Pivoting, uniqueness.** In a nondegenerate system, there is at most one vertex `y ≠ x` at
which all tight rows of the vertex `x` other than `l` stay tight. -/
theorem IsVertex.eq_of_erase_subset (hnd : IsNondegenerateSystem A b) (hx : IsVertex A b x)
    {l : κ} (hl : l ∈ tightRows A b x) {z : ι → K} (hy : IsVertex A b y) (hyx : y ≠ x)
    (hyT : (tightRows A b x).erase l ⊆ tightRows A b y) (hz : IsVertex A b z) (hzx : z ≠ x)
    (hzT : (tightRows A b x).erase l ⊆ tightRows A b z) : z = y := by
  obtain ⟨hyl, c, hc, hcy⟩ := hx.pivot_aux hnd hl hy hyx hyT
  obtain ⟨hzl, c', hc', hc'z⟩ := hx.pivot_aux hnd hl hz hzx hzT
  have hrow {u} (hu : (tightRows A b x).erase l ⊆ tightRows A b u) (k)
      (hk : k ∈ tightRows A b x) (hkl : k ≠ l) : (A *ᵥ (u - x)) k = 0 := by
    rw [mulVec_sub, Pi.sub_apply, mem_tightRows.1 (hu (mem_erase.2 ⟨hkl, hk⟩)),
      mem_tightRows.1 hk, sub_self]
  set s := (A *ᵥ (z - x)) l / (A *ᵥ (y - x)) l with hs
  have hw : z - x = s • (y - x) := sub_eq_zero.1 <| hx.2 _ fun k hk => by
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hkl : k = l
    · simp [hkl, hs, div_mul_cancel₀ _ hyl.ne]
    · rw [hrow hyT k hk hkl, hrow hzT k hk hkl, mul_zero, sub_zero]
  have hsub {u v d} (h : (A *ᵥ u) d ≤ (A *ᵥ v) d) : (A *ᵥ (u - x)) d ≤ (A *ᵥ (v - x)) d := by
    simpa only [mulVec_sub, Pi.sub_apply, sub_le_sub_iff_right] using h
  have hmul (d) : (A *ᵥ (z - x)) d = s * (A *ᵥ (y - x)) d := by simp [hw, mulVec_smul]
  have h1 : s * (A *ᵥ (y - x)) c ≤ (A *ᵥ (y - x)) c := hmul c ▸ hsub (hcy.symm ▸ hz.1 c)
  have h2 : (A *ᵥ (y - x)) c' ≤ s * (A *ᵥ (y - x)) c' := hmul c' ▸ hsub (hc'z.symm ▸ hy.1 c')
  have hpos' : 0 < (A *ᵥ (y - x)) c' :=
    pos_of_mul_pos_right (hmul c' ▸ hc') (div_pos_of_neg_of_neg hzl hyl).le
  have hs1 : s = 1 := le_antisymm (by nlinarith) (by nlinarith)
  rwa [hs1, one_smul, sub_left_inj] at hw

/-- The vertex reached from the vertex `x` by dropping its tight row `l`: the other vertex at which
all tight rows of `x` except `l` are tight. For a bounded nondegenerate system it exists and is
unique (`Matrix.IsVertex.pivotVertex_spec`, `Matrix.IsVertex.eq_pivotVertex`); otherwise the value
is unspecified. -/
noncomputable def pivotVertex (A : Matrix κ ι K) (b : κ → K) (x : ι → K) (l : κ) : ι → K :=
  Classical.epsilon fun y => IsVertex A b y ∧ y ≠ x ∧
    ∀ k ∈ tightRows A b x, k ≠ l → k ∈ tightRows A b y

/-- The pivot is a vertex different from `x` that keeps all tight rows of `x` except `l`. -/
theorem IsVertex.pivotVertex_spec (hnd : IsNondegenerateSystem A b)
    (hrec : ∀ v, A *ᵥ v ≤ 0 → v = 0) (hx : IsVertex A b x) {l : κ} (hl : l ∈ tightRows A b x) :
    IsVertex A b (pivotVertex A b x l) ∧ pivotVertex A b x l ≠ x ∧
      (tightRows A b x).erase l ⊆ tightRows A b (pivotVertex A b x l) := by
  obtain ⟨y, hy, hyx, hyT⟩ := hx.exists_pivot hnd hrec hl
  obtain ⟨h1, h2, h3⟩ := Classical.epsilon_spec (p := fun y => IsVertex A b y ∧ y ≠ x ∧
    ∀ k ∈ tightRows A b x, k ≠ l → k ∈ tightRows A b y)
    ⟨y, hy, hyx, fun k hk hkl => hyT (mem_erase.2 ⟨hkl, hk⟩)⟩
  exact ⟨h1, h2, fun k hk => h3 k (mem_erase.1 hk).2 (mem_erase.1 hk).1⟩

/-- Every vertex `y ≠ x` keeping all tight rows of `x` except `l` is the pivot. -/
theorem IsVertex.eq_pivotVertex (hnd : IsNondegenerateSystem A b)
    (hrec : ∀ v, A *ᵥ v ≤ 0 → v = 0) (hx : IsVertex A b x) {l : κ} (hl : l ∈ tightRows A b x)
    (hy : IsVertex A b y) (hyx : y ≠ x) (hyT : (tightRows A b x).erase l ⊆ tightRows A b y) :
    y = pivotVertex A b x l := by
  obtain ⟨h1, h2, h3⟩ := hx.pivotVertex_spec hnd hrec hl
  exact hx.eq_of_erase_subset hnd hl h1 h2 h3 hy hyx hyT

omit [DecidableEq κ] in
/-- The dropped row is not tight at the pivot. -/
theorem IsVertex.notMem_tightRows_pivotVertex (hnd : IsNondegenerateSystem A b)
    (hrec : ∀ v, A *ᵥ v ≤ 0 → v = 0) (hx : IsVertex A b x) {l : κ} (hl : l ∈ tightRows A b x) :
    l ∉ tightRows A b (pivotVertex A b x l) := by
  classical
  obtain ⟨-, h2, h3⟩ := hx.pivotVertex_spec hnd hrec hl
  exact hx.notMem_tightRows_of_erase_subset h2 h3

/-- In a bounded nondegenerate system, the neighbours of a vertex `x` are exactly its pivots. -/
theorem vertexAdj_iff_exists_pivotVertex (hnd : IsNondegenerateSystem A b)
    (hrec : ∀ v, A *ᵥ v ≤ 0 → v = 0) (hx : IsVertex A b x) :
    VertexAdj A b x y ↔ ∃ l ∈ tightRows A b x, y = pivotVertex A b x l := by
  refine ⟨?_, ?_⟩
  · rintro ⟨-, hy, hxy, hcard⟩
    obtain ⟨l, hlx, hly⟩ := not_subset.1 fun h => hxy (hx.eq_of_tightRows_subset h).symm
    refine ⟨l, hlx, hx.eq_pivotVertex hnd hrec hlx hy hxy.symm ?_⟩
    have hsub : tightRows A b x ∩ tightRows A b y ⊆ (tightRows A b x).erase l :=
      fun k hk => mem_erase.2 ⟨fun h => hly (h ▸ (mem_inter.1 hk).2), (mem_inter.1 hk).1⟩
    exact eq_of_subset_of_card_le hsub
      (by rw [card_erase_of_mem hlx, hx.card_tightRows hnd]; omega) ▸ inter_subset_right
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hx.pivotVertex_spec hnd hrec hl
    have := card_le_card (subset_inter (erase_subset l _) h3)
    rw [card_erase_of_mem hl, hx.card_tightRows hnd] at this
    exact ⟨hx, h1, h2.symm, by omega⟩

omit [DecidableEq κ] in
/-- Dropping different tight rows of a vertex leads to different pivots. -/
theorem IsVertex.pivotVertex_injOn (hnd : IsNondegenerateSystem A b)
    (hrec : ∀ v, A *ᵥ v ≤ 0 → v = 0) (hx : IsVertex A b x) :
    Set.InjOn (pivotVertex A b x) (tightRows A b x) := by
  classical
  exact fun l₁ hl₁ l₂ hl₂ h => by_contra fun hne => hx.notMem_tightRows_pivotVertex hnd hrec hl₁
    (h ▸ (hx.pivotVertex_spec hnd hrec hl₂).2.2 (mem_erase.2 ⟨hne, hl₁⟩))

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {A : Matrix κ ι K} {b : κ → K} {x : ι → K}

/-- A feasible point `x` of `{y | A *ᵥ y ≤ b}` that is not the midpoint of two distinct feasible
points is a vertex (`Matrix.IsVertex A b x`). -/
theorem isVertex_of_midpoint_extreme (hx : A *ᵥ x ≤ b)
    (hext : ∀ y z : ι → K, A *ᵥ y ≤ b → A *ᵥ z ≤ b → (1 / 2 : K) • (y + z) = x → y = x) :
    IsVertex A b x := by
  classical
  rw [isVertex_iff]
  refine ⟨hx, fun v hv => ?_⟩
  by_contra hv0
  let slack : Finset κ := univ \ tightRows A b x
  let ε : K :=
    if hne : slack.Nonempty then
      slack.inf' hne fun k => (b k - (A *ᵥ x) k) / (|(A *ᵥ v) k| + 1)
    else 1
  have hε : 0 < ε := by
    dsimp only [ε]
    split_ifs with hne
    · exact (lt_inf'_iff hne).2 fun k hk => div_pos
        (sub_pos.2 (lt_of_le_of_ne (hx k) fun h => (mem_sdiff.1 hk).2 (mem_tightRows.2 h)))
        (by linarith [abs_nonneg ((A *ᵥ v) k)])
    · exact one_pos
  have hbound (k : κ) : ε * |(A *ᵥ v) k| ≤ b k - (A *ᵥ x) k := by
    by_cases htk : k ∈ tightRows A b x
    · simp [hv k htk, mem_tightRows.1 htk]
    · have hk : k ∈ slack := mem_sdiff.2 ⟨mem_univ k, htk⟩
      have hε_le : ε ≤ (b k - (A *ᵥ x) k) / (|(A *ᵥ v) k| + 1) :=
        (dite_eq_left (⟨k, hk⟩ : slack.Nonempty)).trans_le (inf'_le _ hk)
      have hden : 0 < |(A *ᵥ v) k| + 1 := by linarith [abs_nonneg ((A *ᵥ v) k)]
      linarith [(le_div_iff₀ hden).1 hε_le, hε]
  have hx₁ : A *ᵥ (x + ε • v) ≤ b := fun k => by
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hbound k, mul_le_mul_of_nonneg_left (le_abs_self ((A *ᵥ v) k)) hε.le]
  have hx₂ : A *ᵥ (x - ε • v) ≤ b := fun k => by
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hbound k, mul_le_mul_of_nonneg_left (neg_le_abs ((A *ᵥ v) k)) hε.le]
  have hmid : (1 / 2 : K) • ((x + ε • v) + (x - ε • v)) = x := funext fun j => by
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    linarith
  have hεv : ε • v = 0 := by simpa using hext _ _ hx₁ hx₂ hmid
  exact hv0 ((smul_eq_zero.1 hεv).resolve_left hε.ne')

/-- Every nonempty line-free polyhedron `{y | A *ᵥ y ≤ b}` (`ker A = 0`) admits a vertex. -/
theorem exists_isVertex_of_mulVec_eq_zero (hker : ∀ v : ι → K, A *ᵥ v = 0 → v = 0)
    {x : ι → K} (hx : A *ᵥ x ≤ b) : ∃ y : ι → K, IsVertex A b y := by
  classical
  by_cases hv : IsVertex A b x
  · exact ⟨x, hv⟩
  obtain ⟨v₀, hv₀, hv₀_ne⟩ : ∃ v₀ : ι → K,
      (∀ k ∈ tightRows A b x, (A *ᵥ v₀) k = 0) ∧ v₀ ≠ 0 := by
    rw [isVertex_iff] at hv
    push Not at hv
    exact hv hx
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (mt (hker v₀) hv₀_ne)
  obtain ⟨v, hv_tight, hc⟩ : ∃ v : ι → K,
      (∀ k ∈ tightRows A b x, (A *ᵥ v) k = 0) ∧ 0 < (A *ᵥ v) c₀ :=
    (lt_or_gt_of_ne hc₀).elim
      (fun h => ⟨-v₀, fun k hk => by simp [mulVec_neg, hv₀ k hk], by simpa [mulVec_neg] using h⟩)
      (fun h => ⟨v₀, hv₀, h⟩)
  obtain ⟨t, c', hc', hx', htight⟩ := exists_tight_add_smul hx hc
  have hsub : tightRows A b x ⊆ tightRows A b (x + t • v) := fun k hk => by
    simp [mem_tightRows, mulVec_add, mulVec_smul, hv_tight k hk, mem_tightRows.1 hk]
  have hc'_not : c' ∉ tightRows A b x := fun h => hc'.ne' (hv_tight c' h)
  have hlt : #(tightRows A b x) < #(tightRows A b (x + t • v)) :=
    card_lt_card ⟨hsub, fun h => hc'_not (h (mem_tightRows.2 htight))⟩
  have hcard_lt : Fintype.card κ - #(tightRows A b (x + t • v)) <
      Fintype.card κ - #(tightRows A b x) :=
    Nat.sub_lt_sub_left (lt_of_lt_of_le hlt (card_le_univ _)) hlt
  exact exists_isVertex_of_mulVec_eq_zero hker hx'
termination_by Fintype.card κ - #(tightRows A b x)

end Cslib.ForMathlib.Matrix
