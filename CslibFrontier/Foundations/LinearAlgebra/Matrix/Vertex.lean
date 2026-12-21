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
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
* `Cslib.ForMathlib.Matrix.exists_basis_tightRows`: every vertex admits `card ι` tight rows whose
  normals are linearly independent over `K`.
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
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective (restrictRows_injective h)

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

omit [LinearOrder K] [Fintype κ] in
private theorem submatrix_id_mulVec {κ' : Type*} (e : κ' ≃ κ) (A : Matrix κ ι K) (v : ι → K) :
    (A.submatrix e id) *ᵥ v = (A *ᵥ v) ∘ e :=
  A.submatrix_mulVec_equiv v e (.refl ι)

/-- Permuting the rows of `A *ᵥ x ≤ b` by `e : κ' ≃ κ` permutes the tight rows by `e.symm`. -/
theorem tightRows_submatrix_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (A : Matrix κ ι K) (b : κ → K) (x : ι → K) :
    tightRows (A.submatrix e id) (b ∘ e) x = (tightRows A b x).map e.symm.toEmbedding := by
  ext k'
  simp [mem_tightRows, submatrix_id_mulVec]

/-- Permuting the rows of `A *ᵥ x ≤ b` by an equivalence preserves vertices. -/
theorem isVertex_submatrix_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ) :
    IsVertex (A.submatrix e id) (b ∘ e) x ↔ IsVertex A b x := by
  simp only [IsVertex, tightRows_submatrix_equiv, submatrix_id_mulVec, Pi.le_def,
    Function.comp_apply, e.forall_congr_left, Equiv.apply_symm_apply, mem_map_equiv,
    Equiv.symm_symm]

/-- Permuting the rows of `A *ᵥ x ≤ b` by an equivalence preserves nondegeneracy. -/
theorem isNondegenerateSystem_submatrix_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ) :
    IsNondegenerateSystem (A.submatrix e id) (b ∘ e) ↔ IsNondegenerateSystem A b := by
  simp only [IsNondegenerateSystem, tightRows_submatrix_equiv, card_map, submatrix_id_mulVec,
    Pi.le_def, Function.comp_apply, e.forall_congr_left, Equiv.apply_symm_apply]

/-- If a point `y ≠ x` keeps all tight rows of the vertex `x` except `l` tight, then `l` is not
tight at `y`. -/
theorem IsVertex.notMem_tightRows_of_erase_subset [DecidableEq κ] (hx : IsVertex A b x) {l : κ}
    (hyx : y ≠ x) (hyT : (tightRows A b x).erase l ⊆ tightRows A b y) :
    l ∉ tightRows A b y := fun h =>
  hyx <| hx.eq_of_tightRows_subset fun k hk =>
    (eq_or_ne k l).elim (· ▸ h) fun hkl => hyT (mem_erase.2 ⟨hkl, hk⟩)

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
  refine ⟨(b c₀ - (A *ᵥ x) c₀) / (A *ᵥ v) c₀, c₀, hpos, fun k => ?_, by
    simp [mulVec_add, mulVec_smul, div_mul_cancel₀ _ hpos.ne']⟩
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases le_or_gt ((A *ᵥ v) k) 0 with hk | hk
  · linarith [hx k, mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.2 (hx c₀)) hpos.le) hk]
  · linarith [(le_div_iff₀ hk).1 (hc₀ k (by simp [hk]))]

private theorem exists_add_smul_insert_tightRows [DecidableEq κ] (hx : A *ᵥ x ≤ b)
    {s : Finset κ} (hs : s ⊆ tightRows A b x) {v : ι → K} (hv : ∀ k ∈ s, (A *ᵥ v) k = 0)
    {c : κ} (hc : 0 < (A *ᵥ v) c) :
    ∃ (t : K) (c' : κ), 0 < (A *ᵥ v) c' ∧ c' ∉ s ∧ A *ᵥ (x + t • v) ≤ b ∧
      insert c' s ⊆ tightRows A b (x + t • v) := by
  obtain ⟨t, c', hc', hle, htight⟩ := exists_tight_add_smul hx hc
  exact ⟨t, c', hc', fun h => hc'.ne' (hv c' h), hle, insert_subset (mem_tightRows.2 htight)
    fun k hk => by simp [mulVec_add, mulVec_smul, hv k hk, mem_tightRows.1 (hs hk)]⟩

/-- In a bounded nondegenerate system, a feasible point with at least `card ι` tight rows is a
vertex. -/
theorem isVertex_of_card_tightRows (hnd : IsNondegenerateSystem A b)
    (hrec : ∀ v, A *ᵥ v ≤ 0 → v = 0) (hx : A *ᵥ x ≤ b)
    (hcard : Fintype.card ι ≤ #(tightRows A b x)) : IsVertex A b x := by
  classical
  refine ⟨hx, fun v hv => by_contra fun hne => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, 0 < (A *ᵥ v) c := by simpa [Pi.le_def] using mt (hrec v) hne
  obtain ⟨t, c', -, hc', hle, hsub⟩ := exists_add_smul_insert_tightRows hx Subset.rfl hv hc
  exact ((card_insert_of_notMem hc' ▸ card_le_card hsub).trans (hnd _ hle)).not_gt
    (Nat.lt_succ_of_le hcard)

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
  have hT := hx.card_tightRows hnd
  obtain ⟨v, hv⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank <| by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hT]).1
    (restrictRows_injective hx)) fun k => if (k : κ) = l then -1 else 0
  have hvT (k) (hk : k ∈ tightRows A b x) : (A *ᵥ v) k = if k = l then -1 else 0 :=
    congrFun hv ⟨k, hk⟩
  obtain ⟨c, hc⟩ : ∃ c, 0 < (A *ᵥ v) c := by
    simpa [Pi.le_def] using
      (fun h : A *ᵥ v ≤ 0 => by simpa [hrec v h] using hvT l hl : ¬ A *ᵥ v ≤ 0)
  obtain ⟨t, c', hc', -, hle, hsub⟩ := exists_add_smul_insert_tightRows hx.1 (erase_subset l _)
    (fun k hk => by simp [hvT k (mem_of_mem_erase hk), (mem_erase.1 hk).1]) hc
  have hc'T : c' ∉ tightRows A b x := fun h => absurd (hvT c' h) (by split_ifs <;> linarith)
  exact ⟨x + t • v, isVertex_of_card_tightRows hnd hrec hle <| by
      simpa only [card_insert_of_notMem (mt mem_of_mem_erase hc'T), card_erase_add_one hl, hT] using
        card_le_card hsub,
    fun h => hc'T (h ▸ hsub (mem_insert_self c' _)), (subset_insert c' _).trans hsub⟩

/-- The direction from a vertex `x` to a pivot `y` (dropping `l`) strictly decreases row `l`, and
some row not tight at `x` becomes tight at `y` while strictly increasing. -/
private theorem IsVertex.pivot_aux (hnd : IsNondegenerateSystem A b) (hx : IsVertex A b x)
    {l : κ} (hl : l ∈ tightRows A b x) (hy : IsVertex A b y) (hyx : y ≠ x)
    (hyT : (tightRows A b x).erase l ⊆ tightRows A b y) :
    (A *ᵥ (y - x)) l < 0 ∧ ∃ c, 0 < (A *ᵥ (y - x)) c ∧ (A *ᵥ y) c = b c := by
  have hlnot := hx.notMem_tightRows_of_erase_subset hyx hyT
  obtain ⟨c, hcy, hcT⟩ := not_subset.1 fun h =>
    (((hx.card_tightRows hnd).trans_le hy.card_le_card_tightRows).trans (card_le_card h)).not_gt
      (card_erase_lt_of_mem hl)
  refine ⟨by simpa only [mulVec_sub, Pi.sub_apply, mem_tightRows.1 hl, sub_neg] using
      (hy.1 l).lt_of_ne fun h => hlnot (mem_tightRows.2 h),
    c, by simpa only [mulVec_sub, Pi.sub_apply, mem_tightRows.1 hcy, sub_pos] using
      (hx.1 c).lt_of_ne fun h =>
        hcT (mem_erase.2 ⟨fun hcl => hlnot (hcl ▸ hcy), mem_tightRows.2 h⟩),
    mem_tightRows.1 hcy⟩

/-- **Pivoting, uniqueness.** In a nondegenerate system, there is at most one vertex `y ≠ x` at
which all tight rows of the vertex `x` other than `l` stay tight. -/
theorem IsVertex.eq_of_erase_subset (hnd : IsNondegenerateSystem A b) (hx : IsVertex A b x)
    {l : κ} (hl : l ∈ tightRows A b x) {z : ι → K} (hy : IsVertex A b y) (hyx : y ≠ x)
    (hyT : (tightRows A b x).erase l ⊆ tightRows A b y) (hz : IsVertex A b z) (hzx : z ≠ x)
    (hzT : (tightRows A b x).erase l ⊆ tightRows A b z) : z = y := by
  obtain ⟨hyl, c, hc, hcy⟩ := hx.pivot_aux hnd hl hy hyx hyT
  obtain ⟨hzl, c', hc', hc'z⟩ := hx.pivot_aux hnd hl hz hzx hzT
  set s := (A *ᵥ (z - x)) l / (A *ᵥ (y - x)) l
  have hw : z - x = s • (y - x) := sub_eq_zero.1 <| hx.2 _ fun k hk => by
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne k l with rfl | hkl
    · simp [s, div_mul_cancel₀ _ hyl.ne]
    · simp [mulVec_sub, mem_tightRows.1 hk, mem_tightRows.1 (hyT (mem_erase.2 ⟨hkl, hk⟩)),
        mem_tightRows.1 (hzT (mem_erase.2 ⟨hkl, hk⟩))]
  have hmul (d) : (A *ᵥ (z - x)) d = s * (A *ᵥ (y - x)) d := by simp [hw, mulVec_smul]
  have hs1 : s = 1 := le_antisymm
    ((mul_le_iff_le_one_left hc).1 <| hmul c ▸ by simpa [mulVec_sub, hcy] using hz.1 c)
    ((le_mul_iff_one_le_left (pos_of_mul_pos_right (hmul c' ▸ hc')
      (div_pos_of_neg_of_neg hzl hyl).le)).1 <| hmul c' ▸ by simpa [mulVec_sub, hc'z] using hy.1 c')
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
      (tightRows A b x).erase l ⊆ tightRows A b (pivotVertex A b x l) :=
  let ⟨y, hy, hyx, hyT⟩ := hx.exists_pivot hnd hrec hl
  let ⟨h1, h2, h3⟩ := Classical.epsilon_spec (p := fun y => IsVertex A b y ∧ y ≠ x ∧
    ∀ k ∈ tightRows A b x, k ≠ l → k ∈ tightRows A b y)
    ⟨y, hy, hyx, fun _ hk hkl => hyT (mem_erase.2 ⟨hkl, hk⟩)⟩
  ⟨h1, h2, fun k hk => h3 k (mem_erase.1 hk).2 (mem_erase.1 hk).1⟩

/-- Every vertex `y ≠ x` keeping all tight rows of `x` except `l` is the pivot. -/
theorem IsVertex.eq_pivotVertex (hnd : IsNondegenerateSystem A b)
    (hrec : ∀ v, A *ᵥ v ≤ 0 → v = 0) (hx : IsVertex A b x) {l : κ} (hl : l ∈ tightRows A b x)
    (hy : IsVertex A b y) (hyx : y ≠ x) (hyT : (tightRows A b x).erase l ⊆ tightRows A b y) :
    y = pivotVertex A b x l :=
  let ⟨h1, h2, h3⟩ := hx.pivotVertex_spec hnd hrec hl
  hx.eq_of_erase_subset hnd hl h1 h2 h3 hy hyx hyT

omit [DecidableEq κ] in
/-- The dropped row is not tight at the pivot. -/
theorem IsVertex.notMem_tightRows_pivotVertex (hnd : IsNondegenerateSystem A b)
    (hrec : ∀ v, A *ᵥ v ≤ 0 → v = 0) (hx : IsVertex A b x) {l : κ} (hl : l ∈ tightRows A b x) :
    l ∉ tightRows A b (pivotVertex A b x l) := by
  classical
  exact let ⟨_, h2, h3⟩ := hx.pivotVertex_spec hnd hrec hl
    hx.notMem_tightRows_of_erase_subset h2 h3

/-- In a bounded nondegenerate system, the neighbours of a vertex `x` are exactly its pivots. -/
theorem vertexAdj_iff_exists_pivotVertex (hnd : IsNondegenerateSystem A b)
    (hrec : ∀ v, A *ᵥ v ≤ 0 → v = 0) (hx : IsVertex A b x) :
    VertexAdj A b x y ↔ ∃ l ∈ tightRows A b x, y = pivotVertex A b x l := by
  refine ⟨fun ⟨_, hy, hxy, hcard⟩ => ?_, fun ⟨l, hl, h⟩ => h ▸ ?_⟩
  · obtain ⟨l, hlx, hly⟩ := not_subset.1 fun h => hxy (hx.eq_of_tightRows_subset h).symm
    have heq : tightRows A b x ∩ tightRows A b y = (tightRows A b x).erase l :=
      eq_of_subset_of_card_le
        (fun k hk => mem_erase.2 ⟨fun h => hly (h ▸ (mem_inter.1 hk).2), (mem_inter.1 hk).1⟩)
        (Nat.le_of_add_le_add_right (b := 1) <| by
          simpa only [card_erase_add_one hlx, hx.card_tightRows hnd] using hcard)
    exact ⟨l, hlx, hx.eq_pivotVertex hnd hrec hlx hy hxy.symm (heq ▸ inter_subset_right)⟩
  · obtain ⟨h1, h2, h3⟩ := hx.pivotVertex_spec hnd hrec hl
    exact ⟨hx, h1, h2.symm, by
      simpa only [card_erase_add_one hl, hx.card_tightRows hnd] using
        Nat.add_le_add_right (card_le_card (subset_inter (erase_subset l _) h3)) 1⟩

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
  refine ⟨hx, fun v hv => by_contra fun hv0 => ?_⟩
  let S := insert (1 : K) <| (univ.filter fun k => (A *ᵥ x) k < b k).image fun k =>
    (b k - (A *ᵥ x) k) / (|(A *ᵥ v) k| + 1)
  let ε := S.min' (insert_nonempty _ _)
  have hε : 0 < ε := (lt_min'_iff S _).2 fun y hy => (mem_insert.1 hy).elim (· ▸ one_pos) fun hy =>
    let ⟨k, hk, hkf⟩ := mem_image.1 hy
    hkf ▸ div_pos (sub_pos.2 (mem_filter.1 hk).2) (by linarith [abs_nonneg ((A *ᵥ v) k)])
  have hfeas (ε' : K) (hε' : |ε'| = ε) : A *ᵥ (x + ε' • v) ≤ b := fun k => by
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases (hx k).eq_or_lt with htk | htk
    · simp [hv k (mem_tightRows.2 htk), htk]
    · have hle :=
        min'_le S _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ k, htk⟩)))
      have : ε' * (A *ᵥ v) k ≤ ε * |(A *ᵥ v) k| := (le_abs_self _).trans_eq (by rw [abs_mul, hε'])
      linarith [(le_div_iff₀ (by linarith [abs_nonneg ((A *ᵥ v) k)])).1 hle, hε]
  have hεv : ε • v = 0 := by
    simpa using hext _ _ (hfeas ε (abs_of_pos hε)) (hfeas (-ε) (by rw [abs_neg, abs_of_pos hε]))
      (funext fun j => by
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        linarith)
  exact hv0 ((smul_eq_zero.1 hεv).resolve_left hε.ne')

/-- Every nonempty line-free polyhedron `{y | A *ᵥ y ≤ b}` (`ker A = 0`) admits a vertex. -/
theorem exists_isVertex_of_mulVec_eq_zero (hker : ∀ v : ι → K, A *ᵥ v = 0 → v = 0)
    {x : ι → K} (hx : A *ᵥ x ≤ b) : ∃ y : ι → K, IsVertex A b y := by
  classical
  by_cases hv : IsVertex A b x
  · exact ⟨x, hv⟩
  obtain ⟨v₀, hv₀, hv₀_ne⟩ : ∃ v₀, (∀ k ∈ tightRows A b x, (A *ᵥ v₀) k = 0) ∧ v₀ ≠ 0 := by
    simpa [IsVertex, hx] using hv
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (mt (hker v₀) hv₀_ne)
  obtain ⟨v, hv_tight, hc⟩ : ∃ v, (∀ k ∈ tightRows A b x, (A *ᵥ v) k = 0) ∧ 0 < (A *ᵥ v) c₀ :=
    (lt_or_gt_of_ne hc₀).elim
      (fun h => ⟨-v₀, fun k hk => by simp [mulVec_neg, hv₀ k hk], by simpa [mulVec_neg] using h⟩)
      (fun h => ⟨v₀, hv₀, h⟩)
  obtain ⟨t, c', -, hc', hx', hsub⟩ := exists_add_smul_insert_tightRows hx Subset.rfl hv_tight hc
  have := (card_insert_of_notMem hc' ▸ card_le_card hsub).trans (card_le_univ _)
  have := card_insert_of_notMem hc' ▸ card_le_card hsub
  exact exists_isVertex_of_mulVec_eq_zero hker hx'
termination_by Fintype.card κ - #(tightRows A b x)

omit [IsStrictOrderedRing K] in
/-- Every vertex of `{y | A *ᵥ y ≤ b}` admits `card ι` tight rows whose normals are linearly
independent over `K`. -/
theorem exists_basis_tightRows (hx : IsVertex A b x) :
    ∃ σ : ι → κ, (∀ i, σ i ∈ tightRows A b x) ∧ LinearIndependent K (fun i => A (σ i)) := by
  classical
  let S : Set (ι → K) := (fun p => A p) '' (tightRows A b x : Set κ)
  have htop : Submodule.span K S = ⊤ := by_contra fun hne => by
    obtain ⟨f, hf0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let v : ι → K := fun j => f (Pi.single j 1)
    have hfv : ∀ r, f r = r ⬝ᵥ v := fun r => (LinearMap.pi_apply_eq_sum_univ f r).trans
      (Finset.sum_congr rfl fun j _ => by
        rw [smul_eq_mul, show (fun k => if j = k then (1 : K) else 0) = Pi.single j 1 by
          funext k; simp [Pi.single_apply, eq_comm]])
    have hv0 : v = 0 := (isVertex_iff.mp hx).2 v fun p hp =>
      (hfv (A p)).symm.trans (hker (Submodule.subset_span ⟨p, hp, rfl⟩))
    exact hf0 (LinearMap.ext fun r => by simp [hfv, hv0])
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent K S
  have : Fintype B := (((tightRows A b x).finite_toSet.image _).subset hBsub).fintype
  let e : ι ≃ B := (Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis
        (Module.Basis.mk hBli (by rw [Subtype.range_coe, hBspan, htop])),
      Module.finrank_fintype_fun_eq_card])).symm
  choose σ hσ_mem hσ_eq using fun i : ι => hBsub (e i).property
  exact ⟨σ, hσ_mem, (funext hσ_eq : (fun i => A (σ i)) = Subtype.val ∘ e) ▸ hBli.comp e e.injective⟩

end Cslib.ForMathlib.Matrix
