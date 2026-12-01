/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bimatrix.BestResponsePolytope
public import CslibFrontier.GameTheory.Bimatrix.Symmetric
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-polytope symmetric Lemke–Howson algorithm

For a symmetric two-player bimatrix game `G : BimatrixGame M M` (`G.B = G.Aᵀ`) whose payoff matrix
`A = G.A` has nonnegative entries and no all-zero column, [Papadimitriou2007], Section 2.3.2
(pp. 34–36) gives a single-polytope presentation of the Lemke–Howson algorithm on the polytope
`P = {z : M → ℝ | z ≥ 0 ∧ A *ᵥ z ≤ 1}` — which coincides with `G.matP *ᵥ z ≤ rhsP M M` from
`CslibFrontier.GameTheory.Bimatrix.BestResponsePolytope`.

A strategy `i : M` is **represented** at `z` (`SymRepresented G z i`) if either `z i = 0`
(`.inl i ∈ tightRows G.matP (rhsP M M) z`) or `(A *ᵥ z) i = 1`
(`.inr i ∈ tightRows G.matP (rhsP M M) z`). A point `z` is **completely represented**
(`SymCompletelyLabeled G z`) if every strategy `i : M` is represented at `z`. Under nondegeneracy
of `P`, the nonzero completely represented vertices of `P` are in bijection with the symmetric Nash
equilibria of `G` via `z ↦ (∑ i, z i)⁻¹ • z` (`IsSymmetric.setOf_symCompletelyLabeled_eq`).

Fixing a dropped strategy `k : M`, the nodes of the single-polytope symmetric Lemke–Howson graph
(`symLHGraph G k`) are the vertices of `P` at which every strategy `i ≠ k` is represented
(`SymLHNode G k`). Two nodes `p, q` are adjacent iff they are adjacent vertices of `P` whose shared
tight rows (`tightRows p.z ∩ tightRows q.z`, the constraints defining the connecting edge of `P`)
already represent every strategy `i ≠ k`. Equivalently, under nondegeneracy and boundedness, `q` is
obtained from `p` by pivoting off a tight row belonging either to `k` or to a doubly represented
strategy (`symLHGraph_adj_iff`). Every completely represented node (including the origin `0`) has
degree `1` (`ncard_neighborSet_of_symCompletelyLabeled`), while every other node has a unique
doubly represented strategy and degree `2` (`ncard_neighborSet_of_not_symCompletelyLabeled`).

Consequently:
* The number of completely represented vertices of `P` is even (`even_ncard_symCompletelyLabeled`),
  so every nondegenerate symmetric bimatrix game has an **odd** (hence positive) number of symmetric
  Nash equilibria (`IsSymmetric.odd_ncard_isSymmetricNash`,
  `IsSymmetric.odd_ncard_isSymmetricNash_of_isNondegenerate`).
* Following the unique edge from `0` and taking the unvisited neighbor at each degree-`2` node
  (`symLHRun`) visits distinct vertices without repeating or returning to `0` ([Papadimitriou2007],
  Figure 2.2, p. 36) and terminates at a nonzero completely represented vertex whose normalization
  is a symmetric Nash equilibrium (`IsSymmetric.symLHRun_isSymmetricNash`).

## Main definitions

* `Cslib.GameTheory.BimatrixGame.SymRepresented`,
  `Cslib.GameTheory.BimatrixGame.SymCompletelyLabeled`: strategy representation and complete
  representation on the single polytope `P = {z ≥ 0 | A z ≤ 1}`.
* `Cslib.GameTheory.BimatrixGame.symToPolytope`: maps a symmetric Nash equilibrium `x` to
  `(G.payoff₁ x x)⁻¹ • x ∈ P`.
* `Cslib.GameTheory.BimatrixGame.SymLHNode`, `Cslib.GameTheory.BimatrixGame.symLHGraph`:
  `k`-almost completely represented vertices of `P` and their adjacency graph.
* `Cslib.GameTheory.BimatrixGame.symLHOrigin`, `Cslib.GameTheory.BimatrixGame.symLHRun`:
  origin node and deterministic path-following walk on `symLHGraph`.

## Main results

* `Cslib.GameTheory.BimatrixGame.IsSymmetric.eq_zero_of_matP_mulVec_nonpos`: boundedness of `P`
  whenever `G.A ≥ 0` has no all-zero column ([Papadimitriou2007], Section 2.3.2, p. 34).
* `Cslib.GameTheory.BimatrixGame.IsSymmetric.isSymmetricNash_of_symCompletelyLabeled`,
  `Cslib.GameTheory.BimatrixGame.IsSymmetric.symCompletelyLabeled_symToPolytope`,
  `Cslib.GameTheory.BimatrixGame.IsSymmetric.setOf_symCompletelyLabeled_eq`: bijection between
  nonzero completely represented vertices of `P` and symmetric Nash equilibria.
* `Cslib.GameTheory.BimatrixGame.symLHGraph_adj_iff`,
  `Cslib.GameTheory.BimatrixGame.ncard_neighborSet_of_symCompletelyLabeled`,
  `Cslib.GameTheory.BimatrixGame.ncard_neighborSet_of_not_symCompletelyLabeled`: pivot
  characterization and degree `1` / `2` structure of `symLHGraph`.
* `Cslib.GameTheory.BimatrixGame.even_ncard_symCompletelyLabeled`,
  `Cslib.GameTheory.BimatrixGame.IsSymmetric.odd_ncard_isSymmetricNash`,
  `Cslib.GameTheory.BimatrixGame.IsSymmetric.odd_ncard_isSymmetricNash_of_isNondegenerate`:
  evenness of completely represented vertices and oddness of symmetric Nash equilibria.
* `Cslib.GameTheory.BimatrixGame.symLHRun_nodup`,
  `Cslib.GameTheory.BimatrixGame.IsSymmetric.symLHRun_isSymmetricNash`: non-repeating termination
  of the single-polytope symmetric Lemke–Howson path at a symmetric Nash equilibrium
  ([Papadimitriou2007], Section 2.3.2, pp. 34–36, Figure 2.2).

## References

* [C. H. Papadimitriou, *The Complexity of Finding Nash Equilibria*][Papadimitriou2007],
  Section 2.3.2, pp. 34–36 (Figures 2.1–2.2) and Example 2.2, pp. 30–31
-/

public section

namespace Cslib.GameTheory.BimatrixGame

open Finset Function Matrix

section SinglePolytope

variable {M : Type*} [Fintype M]

/-! ### Single polytope `P = {z ≥ 0 | A z ≤ 1}` for symmetric bimatrix games -/

/-- For a symmetric bimatrix game `G` (`G.B = G.Aᵀ`), `z ᵥ* G.B = G.A *ᵥ z`. -/
theorem IsSymmetric.vecMul_B_eq_mulVec_A {G : BimatrixGame M M} (hG : G.IsSymmetric)
    (z : M → ℝ) : z ᵥ* G.B = G.A *ᵥ z := by
  rw [hG, vecMul_transpose]

/-- In a symmetric game with nonnegative payoffs and no all-zero column, every symmetric Nash
equilibrium yields strictly positive equilibrium payoff. -/
theorem IsSymmetric.payoff₁_pos_of_isSymmetricNash {G : BimatrixGame M M} (hG : G.IsSymmetric)
    (hnn : ∀ i j, 0 ≤ G.A i j) (hcol : ∀ j, ∃ i, 0 < G.A i j)
    {x : M → ℝ} (hx : G.IsSymmetricNash x) :
    0 < G.payoff₁ x x := by
  obtain ⟨hmix, hopt⟩ := hG.isSymmetricNash_iff.1 hx
  obtain ⟨j₀, hj₀⟩ := hmix.exists_pos
  obtain ⟨i₀, hi₀⟩ := hcol j₀
  have hpos : 0 < (G.A *ᵥ x) i₀ :=
    (sum_pos_iff_of_nonneg fun j _ => mul_nonneg (hnn i₀ j) (hmix.nonneg j)).2
      ⟨j₀, mem_univ _, mul_pos hi₀ hj₀⟩
  exact hpos.trans_le (hopt i₀)

/-- Map sending a symmetric Nash equilibrium `x` to its corresponding point `(payoff₁ x x)⁻¹ • x`
in the single polytope `P = {z ≥ 0 | A z ≤ 1}`. -/
noncomputable def symToPolytope (G : BimatrixGame M M) (x : M → ℝ) : M → ℝ :=
  (G.payoff₁ x x)⁻¹ • x

/-- Normalization recovers `x` from `G.symToPolytope x`. -/
theorem IsSymmetric.inv_sum_smul_symToPolytope {G : BimatrixGame M M} (hG : G.IsSymmetric)
    (hnn : ∀ i j, 0 ≤ G.A i j) (hcol : ∀ j, ∃ i, 0 < G.A i j)
    {x : M → ℝ} (hx : G.IsSymmetricNash x) :
    (∑ i : M, G.symToPolytope x i)⁻¹ • G.symToPolytope x = x := by
  have hmix := (hG.isSymmetricNash_iff.1 hx).1
  have hpay : 0 < G.payoff₁ x x := hG.payoff₁_pos_of_isSymmetricNash hnn hcol hx
  have hsum : ∑ i : M, G.symToPolytope x i = (G.payoff₁ x x)⁻¹ := by
    simp only [symToPolytope, Pi.smul_apply, smul_eq_mul, ← mul_sum, hmix.sum_eq_one, mul_one]
  rw [hsum, inv_inv, symToPolytope, smul_smul, mul_inv_cancel₀ hpay.ne', one_smul]

section DecidablePolytope

variable [DecidableEq M]

/-- Feasibility on `G.matP *ᵥ z ≤ rhsP M M` for a symmetric game `G`: `z ≥ 0` and `G.A *ᵥ z ≤ 1`.
-/
theorem IsSymmetric.matP_mulVec_le_iff {G : BimatrixGame M M} (hG : G.IsSymmetric) {z : M → ℝ} :
    G.matP *ᵥ z ≤ rhsP M M ↔ (∀ i, 0 ≤ z i) ∧ ∀ i, (G.A *ᵥ z) i ≤ 1 := by
  rw [BimatrixGame.matP_mulVec_le_iff, hG.vecMul_B_eq_mulVec_A]

/-- Tightness of `.inr i` on `G.matP` for a symmetric game `G`: `(G.A *ᵥ z) i = 1`. -/
theorem IsSymmetric.inr_mem_tightRows_matP {G : BimatrixGame M M} (hG : G.IsSymmetric)
    {z : M → ℝ} {i : M} :
    .inr i ∈ tightRows G.matP (rhsP M M) z ↔ (G.A *ᵥ z) i = 1 := by
  rw [BimatrixGame.inr_mem_tightRows_matP, hG.vecMul_B_eq_mulVec_A]

/-- **Boundedness of the symmetric polytope `P`** ([Papadimitriou2007], Section 2.3.2, p. 34):
if `G` is symmetric with nonnegative payoffs and no all-zero column (`∀ j, ∃ i, 0 < G.A i j`),
then the recession cone of `G.matP *ᵥ z ≤ rhsP M M` is trivial (`{0}`). -/
theorem IsSymmetric.eq_zero_of_matP_mulVec_nonpos {G : BimatrixGame M M} (hG : G.IsSymmetric)
    (hnn : ∀ i j, 0 ≤ G.A i j) (hcol : ∀ j, ∃ i, 0 < G.A i j)
    {v : M → ℝ} (hv : G.matP *ᵥ v ≤ 0) : v = 0 := by
  have hv_nn : ∀ j, 0 ≤ v j := fun j => by simpa [matP_mulVec] using hv (.inl j)
  funext j
  obtain ⟨i, hij⟩ := hcol j
  have hle : (G.A *ᵥ v) i ≤ 0 := by
    have h := hv (.inr i)
    simpa [matP_mulVec, hG.vecMul_B_eq_mulVec_A] using h
  have hsum0 : ∑ k : M, G.A i k * v k = 0 :=
    le_antisymm hle (sum_nonneg fun k _ => mul_nonneg (hnn i k) (hv_nn k))
  have hterm := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hnn i k) (hv_nn k)).1
    hsum0 j (mem_univ j)
  exact (mul_eq_zero.1 hterm).resolve_left hij.ne'

/-! ### Strategy representation and bijection with symmetric Nash equilibria -/

/-- Strategy `i : M` is **represented** at `z` in the single polytope `P` ([Papadimitriou2007],
Section 2.3.2, p. 34) if at least one of the two inequalities associated with `i` (`z i = 0` or
`(G.Bᵀ *ᵥ z) i = 1`, i.e., `(G.A *ᵥ z) i = 1` when `G.IsSymmetric`) is tight at `z`. -/
@[expose] def SymRepresented (G : BimatrixGame M M) (z : M → ℝ) (i : M) : Prop :=
  .inl i ∈ tightRows G.matP (rhsP M M) z ∨ .inr i ∈ tightRows G.matP (rhsP M M) z

/-- `z` is **completely represented** (all strategies represented) in the single polytope `P`
([Papadimitriou2007], Section 2.3.2, pp. 34–35). -/
@[expose] def SymCompletelyLabeled (G : BimatrixGame M M) (z : M → ℝ) : Prop :=
  ∀ i : M, SymRepresented G z i

theorem symRepresented_iff_of_isSymmetric {G : BimatrixGame M M} (hG : G.IsSymmetric)
    {z : M → ℝ} {i : M} :
    SymRepresented G z i ↔ z i = 0 ∨ (G.A *ᵥ z) i = 1 := by
  rw [SymRepresented, inl_mem_tightRows_matP, hG.inr_mem_tightRows_matP]

theorem symCompletelyLabeled_zero (G : BimatrixGame M M) : SymCompletelyLabeled G 0 :=
  fun _ => .inl (inl_mem_tightRows_matP.2 rfl)

/-- **Every nonzero feasible completely represented point of `P` normalizes to a symmetric Nash
equilibrium** ([Papadimitriou2007], Section 2.3.2, pp. 34–35). -/
theorem IsSymmetric.isSymmetricNash_of_symCompletelyLabeled {G : BimatrixGame M M}
    (hG : G.IsSymmetric) {z : M → ℝ} (hz : G.matP *ᵥ z ≤ rhsP M M) (hz0 : z ≠ 0)
    (hcl : SymCompletelyLabeled G z) :
    G.IsSymmetricNash ((∑ i : M, z i)⁻¹ • z) := by
  obtain ⟨hnn, hAz⟩ := hG.matP_mulVec_le_iff.1 hz
  have hx : IsMixedStrategy ((∑ i : M, z i)⁻¹ • z) := isMixedStrategy_inv_sum_smul hnn hz0
  have hsum_pos : 0 < ∑ i : M, z i := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hz0
    exact (sum_pos_iff_of_nonneg fun j _ => hnn j).2 ⟨i₀, mem_univ _, (hnn i₀).lt_of_ne' hi₀⟩
  refine hG.isSymmetricNash_iff_pureBestResponse.2 ⟨hx, fun i hi => isPureBestResponse₁_iff.2
    fun i' => ?_⟩
  have hzi_pos : 0 < z i := pos_of_mul_pos_right hi (inv_nonneg.2 hsum_pos.le)
  have hAzi : (G.A *ᵥ z) i = 1 :=
    ((symRepresented_iff_of_isSymmetric hG).1 (hcl i)).resolve_left hzi_pos.ne'
  rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((hAz i').trans_eq hAzi.symm) (inv_nonneg.2 hsum_pos.le)

/-- **Every symmetric Nash equilibrium maps to a nonzero feasible completely represented point of
`P`** ([Papadimitriou2007], Section 2.3.2, pp. 34–35). -/
theorem IsSymmetric.symCompletelyLabeled_symToPolytope {G : BimatrixGame M M} (hG : G.IsSymmetric)
    (hnn : ∀ i j, 0 ≤ G.A i j) (hcol : ∀ j, ∃ i, 0 < G.A i j)
    {x : M → ℝ} (hx : G.IsSymmetricNash x) :
    G.matP *ᵥ G.symToPolytope x ≤ rhsP M M ∧ G.symToPolytope x ≠ 0 ∧
      SymCompletelyLabeled G (G.symToPolytope x) := by
  obtain ⟨hmix, hopt⟩ := hG.isSymmetricNash_iff.1 hx
  have hpay : 0 < G.payoff₁ x x := hG.payoff₁_pos_of_isSymmetricNash hnn hcol hx
  have hbr := hG.isSymmetricNash_iff_isBestResponse₁.1 hx
  refine ⟨hG.matP_mulVec_le_iff.2 ⟨fun i => mul_nonneg (inv_nonneg.2 hpay.le) (hmix.nonneg i),
    fun i => ?_⟩, ?_, fun i => (symRepresented_iff_of_isSymmetric hG).2 ?_⟩
  · rw [symToPolytope, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hopt i) (inv_nonneg.2 hpay.le)).trans_eq
      (inv_mul_cancel₀ hpay.ne')
  · intro h0
    have := smul_eq_zero.1 h0
    exact hmix.ne_zero (this.resolve_left (inv_ne_zero hpay.ne'))
  · rcases (hmix.nonneg i).eq_or_lt with hxi | hxi
    · exact .inl (by simp [symToPolytope, ← hxi])
    · right
      rw [symToPolytope, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← hbr.payoff₁_eq_of_pos hxi,
        inv_mul_cancel₀ hpay.ne']

/-- `G.symToPolytope` recovers `z` from its normalization `(∑ i, z i)⁻¹ • z`. -/
theorem IsSymmetric.symToPolytope_inv_sum_smul {G : BimatrixGame M M} (hG : G.IsSymmetric)
    {z : M → ℝ} (hz : G.matP *ᵥ z ≤ rhsP M M) (hz0 : z ≠ 0) (hcl : SymCompletelyLabeled G z) :
    G.symToPolytope ((∑ i : M, z i)⁻¹ • z) = z := by
  obtain ⟨hnn, -⟩ := hG.matP_mulVec_le_iff.1 hz
  have hx := isMixedStrategy_inv_sum_smul hnn hz0
  have hsum_pos : 0 < ∑ i : M, z i := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hz0
    exact (sum_pos_iff_of_nonneg fun j _ => hnn j).2 ⟨i₀, mem_univ _, (hnn i₀).lt_of_ne' hi₀⟩
  have hpay : G.payoff₁ ((∑ i : M, z i)⁻¹ • z) ((∑ i : M, z i)⁻¹ • z) = (∑ i : M, z i)⁻¹ := by
    rw [payoff₁_eq_dotProduct]
    refine hx.dotProduct_eq_of_forall_pos fun i hi => ?_
    have hzi : 0 < z i := pos_of_mul_pos_right hi (inv_nonneg.2 hsum_pos.le)
    have hAzi : (G.A *ᵥ z) i = 1 :=
      ((symRepresented_iff_of_isSymmetric hG).1 (hcl i)).resolve_left hzi.ne'
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, hAzi, mul_one]
  rw [symToPolytope, hpay, inv_inv, smul_smul, mul_inv_cancel₀ hsum_pos.ne', one_smul]

/-- A feasible completely represented point of a bounded nondegenerate polytope `P` is a vertex. -/
theorem isVertex_of_symCompletelyLabeled {G : BimatrixGame M M}
    (hnd : IsNondegenerateSystem G.matP (rhsP M M)) (hrec : ∀ v, G.matP *ᵥ v ≤ 0 → v = 0)
    {z : M → ℝ} (hz : G.matP *ᵥ z ≤ rhsP M M) (hcl : SymCompletelyLabeled G z) :
    IsVertex G.matP (rhsP M M) z := by
  refine isVertex_of_card_tightRows hnd hrec hz ?_
  let T := tightRows G.matP (rhsP M M) z
  have hsub : (univ : Finset M) ⊆ T.toLeft ∪ T.toRight := fun i _ => by
    rw [mem_union, mem_toLeft, mem_toRight]
    exact hcl i
  calc Fintype.card M = #(univ : Finset M) := (card_univ).symm
    _ ≤ #(T.toLeft ∪ T.toRight) := card_le_card hsub
    _ ≤ #T.toLeft + #T.toRight := card_union_le _ _
    _ = #T := card_toLeft_add_card_toRight

/-- **Exact set of completely represented vertices of `P`**: under nondegeneracy, nonnegativity,
and no all-zero column, the completely represented vertices of `P` are precisely `{0}` together
with the image of the symmetric Nash equilibria under `symToPolytope`. -/
theorem IsSymmetric.setOf_symCompletelyLabeled_eq {G : BimatrixGame M M} (hG : G.IsSymmetric)
    (hnd : IsNondegenerateSystem G.matP (rhsP M M))
    (hnn : ∀ i j, 0 ≤ G.A i j) (hcol : ∀ j, ∃ i, 0 < G.A i j) :
    {z : M → ℝ | IsVertex G.matP (rhsP M M) z ∧ SymCompletelyLabeled G z} =
      insert 0 (G.symToPolytope '' {x : M → ℝ | G.IsSymmetricNash x}) := by
  have hrec : ∀ v, G.matP *ᵥ v ≤ 0 → v = 0 := fun _ hv =>
    hG.eq_zero_of_matP_mulVec_nonpos hnn hcol hv
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
  constructor
  · rintro ⟨hv, hcl⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · exact .inl rfl
    · exact .inr ⟨(∑ i : M, z i)⁻¹ • z,
        hG.isSymmetricNash_of_symCompletelyLabeled hv.mulVec_le hz0 hcl,
        hG.symToPolytope_inv_sum_smul hv.mulVec_le hz0 hcl⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨G.isVertex_matP_zero, symCompletelyLabeled_zero G⟩
    · obtain ⟨hfeas, -, hcl⟩ := hG.symCompletelyLabeled_symToPolytope hnn hcol hx
      exact ⟨isVertex_of_symCompletelyLabeled hnd hrec hfeas hcl, hcl⟩

/-! ### The single-polytope symmetric Lemke–Howson graph `symLHGraph` -/

/-- A node of the single-polytope symmetric Lemke–Howson graph for dropped strategy `k : M`
([Papadimitriou2007], Section 2.3.2, p. 35): a vertex `z` of `P` at which every strategy `i ≠ k`
is represented. -/
structure SymLHNode (G : BimatrixGame M M) (k : M) where
  /-- The vertex of `P`. -/
  z : M → ℝ
  /-- `z` is a vertex of `P`. -/
  isVertex : IsVertex G.matP (rhsP M M) z
  /-- Every strategy other than `k` is represented at `z`. -/
  almostCompletelyLabeled : ∀ i : M, i ≠ k → SymRepresented G z i

@[ext]
theorem SymLHNode.ext {G : BimatrixGame M M} {k : M} {p q : SymLHNode G k}
    (h : p.z = q.z) : p = q := by
  cases p; cases q; cases h; rfl

theorem SymLHNode.z_injective (G : BimatrixGame M M) (k : M) :
    Function.Injective (SymLHNode.z : SymLHNode G k → (M → ℝ)) :=
  fun _ _ h => SymLHNode.ext h

/-- There are finitely many nodes in `SymLHNode G k`. -/
theorem finite_symLHNode (G : BimatrixGame M M) (k : M) : Finite (SymLHNode G k) := by
  have := (setOf_isVertex_finite (A := G.matP) (b := rhsP M M)).to_subtype
  exact Finite.of_injective
    (fun p : SymLHNode G k => (⟨p.z, p.isVertex⟩ : ↥{z | IsVertex G.matP (rhsP M M) z}))
    (fun _ _ h => SymLHNode.ext (congrArg Subtype.val h))

/-- The origin `0` as a node of `SymLHNode G k`. -/
def symLHOrigin (G : BimatrixGame M M) (k : M) : SymLHNode G k where
  z := 0
  isVertex := G.isVertex_matP_zero
  almostCompletelyLabeled i _ := symCompletelyLabeled_zero G i

@[simp]
theorem symLHOrigin_z (G : BimatrixGame M M) (k : M) : (symLHOrigin G k).z = 0 := by
  rw [symLHOrigin]

/-- The **single-polytope symmetric Lemke–Howson graph** for dropped strategy `k : M`
([Papadimitriou2007], Section 2.3.2, pp. 35–36): two `k`-almost completely represented vertices of
`P` are adjacent iff they are adjacent vertices of `P` whose shared tight rows (defining the
connecting edge of `P`) already represent every strategy `i ≠ k`. -/
def symLHGraph (G : BimatrixGame M M) (k : M) : SimpleGraph (SymLHNode G k) where
  Adj p q :=
    VertexAdj G.matP (rhsP M M) p.z q.z ∧
    ∀ i : M, i ≠ k →
      .inl i ∈ tightRows G.matP (rhsP M M) p.z ∩ tightRows G.matP (rhsP M M) q.z ∨
      .inr i ∈ tightRows G.matP (rhsP M M) p.z ∩ tightRows G.matP (rhsP M M) q.z
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i hi => by simpa only [inter_comm] using h.2 i hi⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem symLHGraph_adj {G : BimatrixGame M M} {k : M} {p q : SymLHNode G k} :
    (symLHGraph G k).Adj p q ↔
      VertexAdj G.matP (rhsP M M) p.z q.z ∧
      ∀ i : M, i ≠ k →
        .inl i ∈ tightRows G.matP (rhsP M M) p.z ∩ tightRows G.matP (rhsP M M) q.z ∨
        .inr i ∈ tightRows G.matP (rhsP M M) p.z ∩ tightRows G.matP (rhsP M M) q.z := by
  rw [symLHGraph]

omit [Fintype M] in
/-- Deleting row `l` from a `k`-almost completely represented tight-row set `T` preserves
representation of all `j ≠ k` iff `Sum.elim id id l = k` or `l.swap ∈ T`. -/
private theorem erase_represents_iff {k : M} {T : Finset (M ⊕ M)} {l : M ⊕ M}
    (hT : ∀ j : M, j ≠ k → .inl j ∈ T ∨ .inr j ∈ T) :
    (∀ j : M, j ≠ k → .inl j ∈ T.erase l ∨ .inr j ∈ T.erase l) ↔
      Sum.elim id id l = k ∨ l.swap ∈ T := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hrep := h (Sum.elim id id l) hne.1
    cases l with
    | inl i =>
      rcases hrep with h1 | h2
      · exact (mem_erase.1 h1).1 rfl
      · exact hne.2 (mem_erase.1 h2).2
    | inr i =>
      rcases hrep with h1 | h2
      · exact hne.2 (mem_erase.1 h1).2
      · exact (mem_erase.1 h2).1 rfl
  · rintro (hr | ho) j hj
    · cases l with
      | inl i =>
        have hji : j ≠ i := fun h => hj (h.trans hr)
        exact (hT j hj).imp (fun h1 => mem_erase.2 ⟨by simpa using hji, h1⟩)
          (fun h2 => mem_erase.2 ⟨Sum.inr_ne_inl, h2⟩)
      | inr i =>
        have hji : j ≠ i := fun h => hj (h.trans hr)
        exact (hT j hj).imp (fun h1 => mem_erase.2 ⟨Sum.inl_ne_inr, h1⟩)
          (fun h2 => mem_erase.2 ⟨by simpa using hji, h2⟩)
    · by_cases hjl : j = Sum.elim id id l
      · subst hjl
        cases l with
        | inl i => exact .inr (mem_erase.2 ⟨Sum.inr_ne_inl, ho⟩)
        | inr i => exact .inl (mem_erase.2 ⟨Sum.inl_ne_inr, ho⟩)
      · cases l with
        | inl i =>
          exact (hT j hj).imp (fun h1 => mem_erase.2 ⟨by simpa using hjl, h1⟩)
            (fun h2 => mem_erase.2 ⟨Sum.inr_ne_inl, h2⟩)
        | inr i =>
          exact (hT j hj).imp (fun h1 => mem_erase.2 ⟨Sum.inl_ne_inr, h1⟩)
            (fun h2 => mem_erase.2 ⟨by simpa using hjl, h2⟩)

/-- Counting droppable rows at a completely represented vertex (`#T = card M`): exactly `1`
tight row satisfies `Sum.elim id id l = k ∨ l.swap ∈ T` (namely the unique tight row of `k`). -/
private theorem card_droppable_of_completelyLabeled {k : M} {T : Finset (M ⊕ M)}
    (hcard : #T = Fintype.card M) (hcl : ∀ j : M, .inl j ∈ T ∨ .inr j ∈ T) :
    #{l ∈ T | Sum.elim id id l = k ∨ l.swap ∈ T} = 1 := by
  have hui := card_union_add_card_inter T.toLeft T.toRight
  have hu : T.toLeft ∪ T.toRight = univ := eq_univ_of_forall fun j => by
    rw [mem_union, mem_toLeft, mem_toRight]; exact hcl j
  have hsum : #T.toLeft + #T.toRight = Fintype.card M :=
    (card_toLeft_add_card_toRight (u := T)).trans hcard
  rw [hu, card_univ] at hui
  have hdisj : Disjoint T.toLeft T.toRight :=
    disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 (by omega))
  have hno_other : ∀ l ∈ T, l.swap ∉ T := fun l hl ho => by
    cases l with
    | inl i => exact disjoint_left.1 hdisj (mem_toLeft.2 hl) (mem_toRight.2 ho)
    | inr i => exact disjoint_left.1 hdisj (mem_toLeft.2 ho) (mem_toRight.2 hl)
  have hfilt : {l ∈ T | Sum.elim id id l = k ∨ l.swap ∈ T} = {l ∈ T | Sum.elim id id l = k} :=
    filter_congr fun l hl => by simp [hno_other l hl]
  rw [hfilt]
  rcases hcl k with hkL | hkR
  · have hnotR : .inr k ∉ T := hno_other (.inl k) hkL
    have heq : {l ∈ T | Sum.elim id id l = k} = {.inl k} := by
      ext l
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hlT, hlk⟩
        cases l with
        | inl i => exact congrArg Sum.inl hlk
        | inr i => exact absurd (show .inr k ∈ T from hlk ▸ hlT) hnotR
      · rintro rfl; exact ⟨hkL, rfl⟩
    rw [heq, card_singleton]
  · have hnotL : .inl k ∉ T := hno_other (.inr k) hkR
    have heq : {l ∈ T | Sum.elim id id l = k} = {.inr k} := by
      ext l
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hlT, hlk⟩
        cases l with
        | inl i => exact absurd (show .inl k ∈ T from hlk ▸ hlT) hnotL
        | inr i => exact congrArg Sum.inr hlk
      · rintro rfl; exact ⟨hkR, rfl⟩
    rw [heq, card_singleton]

/-- Counting droppable rows at a `k`-almost but not completely represented vertex (`#T = card M`):
exactly one strategy `i* ≠ k` is doubly represented, giving exactly `2` droppable rows
(`.inl i*` and `.inr i*`). -/
private theorem card_droppable_of_not_completelyLabeled {k : M} {T : Finset (M ⊕ M)}
    (hcard : #T = Fintype.card M) (hacl : ∀ j : M, j ≠ k → .inl j ∈ T ∨ .inr j ∈ T)
    (hncl : ¬ ∀ j : M, .inl j ∈ T ∨ .inr j ∈ T) :
    #{l ∈ T | Sum.elim id id l = k ∨ l.swap ∈ T} = 2 := by
  push Not at hncl
  obtain ⟨j, hjL, hjR⟩ := hncl
  obtain rfl : j = k := by_contra fun h => (hacl j h).elim hjL hjR
  have hui := card_union_add_card_inter T.toLeft T.toRight
  have hu : T.toLeft ∪ T.toRight = univ.erase j := Finset.ext fun i => by
    simp only [mem_union, mem_toLeft, mem_toRight, mem_erase, mem_univ, and_true]
    exact ⟨by rintro (h | h) rfl <;> contradiction, hacl i⟩
  have hsum : #T.toLeft + #T.toRight = Fintype.card M :=
    (card_toLeft_add_card_toRight (u := T)).trans hcard
  have hpos : 0 < Fintype.card M := Fintype.card_pos_iff.2 ⟨j⟩
  rw [hu, card_erase_of_mem (mem_univ j), card_univ] at hui
  have hinter_card : #(T.toLeft ∩ T.toRight) = 1 := by omega
  obtain ⟨i₀, hi₀⟩ := card_eq_one.1 hinter_card
  have hi₀_mem : i₀ ∈ T.toLeft ∩ T.toRight := hi₀ ▸ mem_singleton_self i₀
  have hi₀L : .inl i₀ ∈ T := mem_toLeft.1 (mem_inter.1 hi₀_mem).1
  have hi₀R : .inr i₀ ∈ T := mem_toRight.1 (mem_inter.1 hi₀_mem).2
  have heq : {l ∈ T | Sum.elim id id l = j ∨ l.swap ∈ T} = {.inl i₀, .inr i₀} := by
    ext l
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hlT, hlj | hlo⟩
      · cases l with
        | inl i => exact (hjL (hlj ▸ hlT)).elim
        | inr i => exact (hjR (hlj ▸ hlT)).elim
      · cases l with
        | inl i =>
          have hi : i ∈ T.toLeft ∩ T.toRight := mem_inter.2 ⟨mem_toLeft.2 hlT, mem_toRight.2 hlo⟩
          rw [hi₀, mem_singleton] at hi
          exact .inl (congrArg Sum.inl hi)
        | inr i =>
          have hi : i ∈ T.toLeft ∩ T.toRight := mem_inter.2 ⟨mem_toLeft.2 hlo, mem_toRight.2 hlT⟩
          rw [hi₀, mem_singleton] at hi
          exact .inr (congrArg Sum.inr hi)
    · rintro (rfl | rfl)
      · exact ⟨hi₀L, .inr hi₀R⟩
      · exact ⟨hi₀R, .inr hi₀L⟩
  rw [heq, card_pair Sum.inl_ne_inr]

section DegreeAndParity

variable {G : BimatrixGame M M} {k : M}
variable (hnd : IsNondegenerateSystem G.matP (rhsP M M))
variable (hrec : ∀ v, G.matP *ᵥ v ≤ 0 → v = 0)
include hnd hrec

/-- For a pivot `q = pivotVertex A b x l`, the tight rows shared by `x` and `q` are precisely
`(tightRows A b x).erase l`. -/
private theorem tightRows_inter_pivotVertex {x : M → ℝ} (hx : IsVertex G.matP (rhsP M M) x)
    {l : M ⊕ M} (hl : l ∈ tightRows G.matP (rhsP M M) x) :
    tightRows G.matP (rhsP M M) x ∩
        tightRows G.matP (rhsP M M) (pivotVertex G.matP (rhsP M M) x l) =
      (tightRows G.matP (rhsP M M) x).erase l := by
  obtain ⟨-, -, hsub⟩ := hx.pivotVertex_spec hnd hrec hl
  have hnot := hx.notMem_tightRows_pivotVertex hnd hrec hl
  ext r
  simp only [mem_inter, mem_erase]
  constructor
  · rintro ⟨hrx, hrp⟩
    exact ⟨fun hrl => hnot (hrl ▸ hrp), hrx⟩
  · rintro ⟨hne, hrx⟩
    exact ⟨hrx, hsub (mem_erase.2 ⟨hne, hrx⟩)⟩

/-- **Pivot characterization of edges in `symLHGraph`**: `p` and `q` are adjacent in
`symLHGraph G k` iff `q` is obtained from `p` by pivoting off a tight row `l` whose strategy is
either `k` or doubly represented at `p`. -/
theorem symLHGraph_adj_iff {p q : SymLHNode G k} :
    (symLHGraph G k).Adj p q ↔
      ∃ l ∈ tightRows G.matP (rhsP M M) p.z,
        (Sum.elim id id l = k ∨ l.swap ∈ tightRows G.matP (rhsP M M) p.z) ∧
        q.z = pivotVertex G.matP (rhsP M M) p.z l := by
  rw [symLHGraph_adj]
  constructor
  · rintro ⟨hadj, hshared⟩
    obtain ⟨l, hl, hqz⟩ := (vertexAdj_iff_exists_pivotVertex hnd hrec p.isVertex).1 hadj
    refine ⟨l, hl, ?_, hqz⟩
    rw [hqz, tightRows_inter_pivotVertex hnd hrec p.isVertex hl] at hshared
    exact (erase_represents_iff p.almostCompletelyLabeled).1 hshared
  · rintro ⟨l, hl, hdrop, hqz⟩
    refine ⟨hqz ▸ (vertexAdj_iff_exists_pivotVertex hnd hrec p.isVertex).2 ⟨l, hl, rfl⟩, ?_⟩
    rw [hqz, tightRows_inter_pivotVertex hnd hrec p.isVertex hl]
    exact (erase_represents_iff p.almostCompletelyLabeled).2 hdrop

/-- The degree of any node `p` in `symLHGraph G k` equals the number of droppable tight rows at
`p.z`. -/
private theorem ncard_neighborSet_symLHGraph (p : SymLHNode G k) :
    ((symLHGraph G k).neighborSet p).ncard =
      #{l ∈ tightRows G.matP (rhsP M M) p.z |
        Sum.elim id id l = k ∨ l.swap ∈ tightRows G.matP (rhsP M M) p.z} := by
  have himg : SymLHNode.z '' (symLHGraph G k).neighborSet p =
      ↑(({l ∈ tightRows G.matP (rhsP M M) p.z |
          Sum.elim id id l = k ∨ l.swap ∈ tightRows G.matP (rhsP M M) p.z} : Finset (M ⊕ M)).image
        (pivotVertex G.matP (rhsP M M) p.z)) := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, coe_image, mem_coe, mem_filter]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨l, hl, hdrop, hqz⟩ := (symLHGraph_adj_iff hnd hrec).1 hq
      exact ⟨l, ⟨hl, hdrop⟩, hqz.symm⟩
    · rintro ⟨l, ⟨hl, hdrop⟩, rfl⟩
      obtain ⟨hv, -, hsub⟩ := p.isVertex.pivotVertex_spec hnd hrec hl
      have hacl : ∀ i : M, i ≠ k →
          SymRepresented G (pivotVertex G.matP (rhsP M M) p.z l) i := fun i hi =>
        ((erase_represents_iff p.almostCompletelyLabeled).2 hdrop i hi).imp
          (fun h1 => hsub h1) (fun h2 => hsub h2)
      let q : SymLHNode G k := ⟨pivotVertex G.matP (rhsP M M) p.z l, hv, hacl⟩
      exact ⟨q, (symLHGraph_adj_iff hnd hrec).2 ⟨l, hl, hdrop, rfl⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ (SymLHNode.z_injective G k), himg, Set.ncard_coe_finset,
    card_image_of_injOn]
  exact fun l₁ hl₁ l₂ hl₂ heq =>
    p.isVertex.pivotVertex_injOn hnd hrec (mem_filter.1 hl₁).1 (mem_filter.1 hl₂).1 heq

/-- **Every completely represented node has degree `1` in `symLHGraph G k`** ([Papadimitriou2007],
Section 2.3.2, pp. 35–36). -/
theorem ncard_neighborSet_of_symCompletelyLabeled (p : SymLHNode G k)
    (hcl : SymCompletelyLabeled G p.z) :
    ((symLHGraph G k).neighborSet p).ncard = 1 := by
  rw [ncard_neighborSet_symLHGraph hnd hrec]
  exact card_droppable_of_completelyLabeled (p.isVertex.card_tightRows hnd) hcl

/-- **Every non-completely-represented node has degree `2` in `symLHGraph G k`**
([Papadimitriou2007], Section 2.3.2, pp. 35–36). -/
theorem ncard_neighborSet_of_not_symCompletelyLabeled (p : SymLHNode G k)
    (hncl : ¬ SymCompletelyLabeled G p.z) :
    ((symLHGraph G k).neighborSet p).ncard = 2 := by
  rw [ncard_neighborSet_symLHGraph hnd hrec]
  exact card_droppable_of_not_completelyLabeled (p.isVertex.card_tightRows hnd)
    p.almostCompletelyLabeled hncl

/-- **Parity of completely represented vertices of `P`**: in a bounded nondegenerate polytope `P`
with `Nonempty M`, the number of completely represented vertices is even. -/
theorem even_ncard_symCompletelyLabeled [Nonempty M] :
    Even {z : M → ℝ | IsVertex G.matP (rhsP M M) z ∧ SymCompletelyLabeled G z}.ncard := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty M›
  have := finite_symLHNode G k₀
  let _ : Fintype (SymLHNode G k₀) := Fintype.ofFinite (SymLHNode G k₀)
  have heven := (symLHGraph G k₀).even_card_odd_degree_vertices
  have hodd : (univ.filter fun p => Odd ((symLHGraph G k₀).degree p)) =
      univ.filter fun p : SymLHNode G k₀ => SymCompletelyLabeled G p.z :=
    filter_congr fun p _ => by
      simp only [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
        SimpleGraph.coe_neighborFinset]
      by_cases h : SymCompletelyLabeled G p.z
      · simp [h, ncard_neighborSet_of_symCompletelyLabeled hnd hrec p h]
      · simp [h, ncard_neighborSet_of_not_symCompletelyLabeled hnd hrec p h]
  rw [hodd, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ (SymLHNode.z_injective G k₀)] at heven
  convert heven using 2
  ext z
  simp only [Set.mem_ofPred_eq, coe_filter, mem_univ, true_and, Set.mem_image]
  exact ⟨fun ⟨hv, hcl⟩ => ⟨⟨z, hv, fun i _ => hcl i⟩, hcl, rfl⟩,
    fun ⟨p, hcl, hz⟩ => hz ▸ ⟨p.isVertex, hcl⟩⟩

end DegreeAndParity

/-! ### Oddness of symmetric Nash equilibria -/

/-- **Oddness of symmetric Nash equilibria via single-polytope Lemke–Howson**
([Papadimitriou2007], Section 2.3.2, pp. 34–36): every symmetric bimatrix game with nonnegative
payoffs, no all-zero column, and nondegenerate polytope `P` has an odd (hence positive) number of
symmetric Nash equilibria. -/
theorem IsSymmetric.odd_ncard_isSymmetricNash [Nonempty M] {G : BimatrixGame M M}
    (hG : G.IsSymmetric) (hnd : IsNondegenerateSystem G.matP (rhsP M M))
    (hnn : ∀ i j, 0 ≤ G.A i j) (hcol : ∀ j, ∃ i, 0 < G.A i j) :
    Odd {x : M → ℝ | G.IsSymmetricNash x}.ncard := by
  have hrec : ∀ v, G.matP *ᵥ v ≤ 0 → v = 0 := fun _ hv =>
    hG.eq_zero_of_matP_mulVec_nonpos hnn hcol hv
  have heven := even_ncard_symCompletelyLabeled hnd hrec
  rw [hG.setOf_symCompletelyLabeled_eq hnd hnn hcol] at heven
  have hfin_cl :
      (insert (0 : M → ℝ) (G.symToPolytope '' {x : M → ℝ | G.IsSymmetricNash x})).Finite := by
    rw [← hG.setOf_symCompletelyLabeled_eq hnd hnn hcol]
    exact (setOf_isVertex_finite (A := G.matP) (b := rhsP M M)).subset fun _ h => h.1
  have hfin_img : (G.symToPolytope '' {x : M → ℝ | G.IsSymmetricNash x}).Finite :=
    hfin_cl.subset (Set.subset_insert _ _)
  have hzero_notMem : (0 : M → ℝ) ∉ G.symToPolytope '' {x : M → ℝ | G.IsSymmetricNash x} := by
    rintro ⟨x, hx, h0⟩
    obtain ⟨-, hne, -⟩ := hG.symCompletelyLabeled_symToPolytope hnn hcol hx
    exact hne h0
  have hinj : Set.InjOn G.symToPolytope {x : M → ℝ | G.IsSymmetricNash x} :=
    fun x₁ hx₁ x₂ hx₂ heq => by
      have h1 := hG.inv_sum_smul_symToPolytope hnn hcol hx₁
      have h2 := hG.inv_sum_smul_symToPolytope hnn hcol hx₂
      rw [heq] at h1
      exact h1.symm.trans h2
  have hfin_sym : {x : M → ℝ | G.IsSymmetricNash x}.Finite :=
    Set.Finite.of_finite_image hfin_img hinj
  rw [Set.ncard_insert_of_notMem hzero_notMem hfin_img,
    (Set.ncard_image_iff hfin_sym).2 hinj] at heven
  exact Nat.not_even_iff_odd.1 (Nat.even_add_one.1 heven)

/-! ### Deterministic path-following on `symLHGraph` (Figure 2.2) -/

section PathFollower

variable {G : BimatrixGame M M} {k : M}

/-- Given a node `curr` in `symLHGraph G k` and a previous node `prev`, selects an adjacent node of
`curr` distinct from `prev` whenever one exists (unique at degree-`2` nodes and at `0` when
`prev = 0`), and returns `none` when no other neighbor exists (i.e., at a terminal completely
represented node `curr ≠ 0`). -/
noncomputable def symLHNext (G : BimatrixGame M M) (k : M) (prev curr : SymLHNode G k) :
    Option (SymLHNode G k) :=
  @dite _ (∃ q : SymLHNode G k, (symLHGraph G k).Adj curr q ∧ q ≠ prev)
    (Classical.propDecidable _)
    (fun h => some h.choose) (fun _ => none)

/-- Walks `n` steps of the single-polytope symmetric Lemke–Howson path starting from
`(prev, curr)`, returning the visited node list in chronological order. -/
noncomputable def symLHWalkFrom (G : BimatrixGame M M) (k : M) :
    ℕ → SymLHNode G k → SymLHNode G k → List (SymLHNode G k)
  | 0, _, curr => [curr]
  | n + 1, prev, curr =>
    match symLHNext G k prev curr with
    | none => [curr]
    | some nxt => curr :: symLHWalkFrom G k n curr nxt

/-- Runs the single-polytope symmetric Lemke–Howson path starting at `v₀ = 0` for up to `n`
pivots ([Papadimitriou2007], Section 2.3.2, pp. 35–36, Figure 2.2). -/
noncomputable def symLHRun (G : BimatrixGame M M) (k : M) (n : ℕ) : List (SymLHNode G k) :=
  symLHWalkFrom G k n (symLHOrigin G k) (symLHOrigin G k)

private theorem symLHNext_eq_some_iff (prev curr nxt : SymLHNode G k) :
    symLHNext G k prev curr = some nxt → (symLHGraph G k).Adj curr nxt ∧ nxt ≠ prev := by
  unfold symLHNext
  split_ifs with h
  · intro heq
    cases Option.some.inj heq
    exact h.choose_spec
  · intro heq
    cases heq

private theorem symLHNext_eq_none_iff (prev curr : SymLHNode G k) :
    symLHNext G k prev curr = none ↔ ∀ q, (symLHGraph G k).Adj curr q → q = prev := by
  unfold symLHNext
  split_ifs with h
  · constructor
    · intro h0; cases h0
    · intro hall
      obtain ⟨q, hadj, hne⟩ := h
      exact (hne (hall q hadj)).elim
  · constructor
    · intro _ q hadj
      by_contra hne
      exact h ⟨q, hadj, hne⟩
    · intro _; rfl

/-- At a node of degree `2`, there is always a neighbor distinct from `prev`. -/
private theorem symLHNext_isSome_of_deg_two {prev curr : SymLHNode G k}
    (hdeg : ((symLHGraph G k).neighborSet curr).ncard = 2) :
    ∃ nxt, symLHNext G k prev curr = some nxt := by
  have := finite_symLHNode G k
  cases h : symLHNext G k prev curr with
  | some nxt => exact ⟨nxt, rfl⟩
  | none =>
    have hall := (symLHNext_eq_none_iff prev curr).1 h
    have hsub : (symLHGraph G k).neighborSet curr ⊆ {prev} := fun q hq => hall q hq
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hdeg, Set.ncard_singleton] at hle
    omega

/-- At the origin `v₀ = 0` (degree `1`), there is a unique neighbor `v₁ ≠ 0`. -/
private theorem symLHNext_origin_isSome
    (hnd : IsNondegenerateSystem G.matP (rhsP M M)) (hrec : ∀ v, G.matP *ᵥ v ≤ 0 → v = 0) :
    ∃ v₁, symLHNext G k (symLHOrigin G k) (symLHOrigin G k) = some v₁ := by
  cases h : symLHNext G k (symLHOrigin G k) (symLHOrigin G k) with
  | some v₁ => exact ⟨v₁, rfl⟩
  | none =>
    have hall := (symLHNext_eq_none_iff _ _).1 h
    have hdeg := ncard_neighborSet_of_symCompletelyLabeled (k := k) hnd hrec (symLHOrigin G k)
      (symCompletelyLabeled_zero G)
    have hne0 : ((symLHGraph G k).neighborSet (symLHOrigin G k)).ncard ≠ 0 := by rw [hdeg]; omega
    obtain ⟨q, hq⟩ := Set.nonempty_of_ncard_ne_zero hne0
    have heq := hall q hq
    exact ((symLHGraph G k).ne_of_adj hq heq.symm).elim

/-- Structural invariant of `symLHWalkFrom`: nonempty, starts at `curr`, every consecutive pair is
an edge, no immediate backtracking (`L[i] ≠ L[i + 2]`), first step avoids `prev`, and if
`L.length ≤ n` then the last vertex has no neighbor outside its predecessor (hence is terminal). -/
private theorem symLHWalkFrom_props :
    ∀ (n : ℕ) (prev curr : SymLHNode G k),
      let L := symLHWalkFrom G k n prev curr
      0 < L.length ∧
      (∀ h0 : 0 < L.length, L[0] = curr) ∧
      (∀ h1 : 1 < L.length, L[1] ≠ prev) ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length), (symLHGraph G k).Adj L[i] L[i + 1]) ∧
      (∀ (i : ℕ) (hi : i + 2 < L.length), L[i] ≠ L[i + 2]) ∧
      (L.length ≤ n →
        (∀ h1 : 1 < L.length,
          symLHNext G k (L[L.length - 2]'(by omega)) (L[L.length - 1]'(by omega)) = none) ∧
        (L.length = 1 → symLHNext G k prev curr = none)) := by
  intro n
  induction n with
  | zero =>
    intro prev curr
    refine ⟨by simp [symLHWalkFrom], fun _ => rfl, fun h1 => by simp [symLHWalkFrom] at h1,
      fun i hi => by simp [symLHWalkFrom] at hi, fun i hi => by simp [symLHWalkFrom] at hi,
      fun hle => by simp [symLHWalkFrom] at hle⟩
  | succ n ih =>
    intro prev curr
    rcases Option.eq_none_or_eq_some (symLHNext G k prev curr) with hnxt | ⟨nxt, hnxt⟩
    · have hwalk : symLHWalkFrom G k (n + 1) prev curr = [curr] := by
        rw [symLHWalkFrom, hnxt]
      simp only [hwalk]
      refine ⟨by simp, fun _ => rfl, fun h1 => by simp at h1,
        fun i hi => by simp at hi, fun i hi => by simp at hi,
        fun _ => ⟨fun h1 => by simp at h1, fun _ => hnxt⟩⟩
    · have hwalk : symLHWalkFrom G k (n + 1) prev curr =
          curr :: symLHWalkFrom G k n curr nxt := by
        rw [symLHWalkFrom, hnxt]
      simp only [hwalk]
      obtain ⟨hadj, hne⟩ := symLHNext_eq_some_iff prev curr nxt hnxt
      obtain ⟨hpos', h0', h1', hadj', hbt', hterm'⟩ := ih curr nxt
      refine ⟨by simp, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro _
        simpa only [List.getElem_cons_succ, h0' hpos'] using hne
      · intro i hi
        cases i with
        | zero => simpa only [List.getElem_cons_zero, List.getElem_cons_succ, h0' hpos'] using hadj
        | succ j => exact hadj' j (by simp only [List.length_cons] at hi; omega)
      · intro i hi
        cases i with
        | zero =>
          have h1L' : 1 < (symLHWalkFrom G k n curr nxt).length := by
            simp only [List.length_cons] at hi; omega
          simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using (h1' h1L').symm
        | succ j => exact hbt' j (by simp only [List.length_cons] at hi; omega)
      · intro hle
        have hle' : (symLHWalkFrom G k n curr nxt).length ≤ n := by
          simp only [List.length_cons] at hle; omega
        refine ⟨fun h1c => ?_, fun h1 => by simp only [List.length_cons] at h1; omega⟩
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hpos') with heq1 | hgt1
        · have hlen1 : (symLHWalkFrom G k n curr nxt).length = 1 := heq1.symm
          have hterm1 := (hterm' hle').2 hlen1
          have hidx1 : (curr :: symLHWalkFrom G k n curr nxt).length - 1 = 1 := by simp [hlen1]
          have hidx2 : (curr :: symLHWalkFrom G k n curr nxt).length - 2 = 0 := by simp [hlen1]
          have hlast : (curr :: symLHWalkFrom G k n curr nxt)[
              (curr :: symLHWalkFrom G k n curr nxt).length - 1]'(by omega) = nxt := by
            simp only [hidx1, List.getElem_cons_succ, h0' hpos']
          have hprev : (curr :: symLHWalkFrom G k n curr nxt)[
              (curr :: symLHWalkFrom G k n curr nxt).length - 2]'(by omega) = curr := by
            simp only [hidx2, List.getElem_cons_zero]
          rw [hprev, hlast]
          exact hterm1
        · have hterm2 := (hterm' hle').1 hgt1
          have hidx1 : (curr :: symLHWalkFrom G k n curr nxt).length - 1 =
              ((symLHWalkFrom G k n curr nxt).length - 1) + 1 := by simp; omega
          have hidx2 : (curr :: symLHWalkFrom G k n curr nxt).length - 2 =
              ((symLHWalkFrom G k n curr nxt).length - 2) + 1 := by simp; omega
          have hlast : (curr :: symLHWalkFrom G k n curr nxt)[
              (curr :: symLHWalkFrom G k n curr nxt).length - 1]'(by omega) =
              (symLHWalkFrom G k n curr nxt)[
                (symLHWalkFrom G k n curr nxt).length - 1]'(by omega) := by
            simp only [hidx1, List.getElem_cons_succ]
          have hprev : (curr :: symLHWalkFrom G k n curr nxt)[
              (curr :: symLHWalkFrom G k n curr nxt).length - 2]'(by omega) =
              (symLHWalkFrom G k n curr nxt)[
                (symLHWalkFrom G k n curr nxt).length - 2]'(by omega) := by
            simp only [hidx2, List.getElem_cons_succ]
          rw [hprev, hlast]
          exact hterm2

/-- **No vertex repetition on a max-degree-2 graph started from a degree-1 origin**
([Papadimitriou2007], Figure 2.2, p. 36): any non-backtracking walk starting at a degree-`1` vertex
in a finite graph of maximum degree `2` visits strictly distinct vertices (`Nodup`). -/
private theorem nodup_of_nonbacktracking_deg_le_two
    {V : Type*} [Finite V] {H : SimpleGraph V} {L : List V}
    (hdeg0 : ∀ h0 : 0 < L.length, (H.neighborSet L[0]).ncard = 1)
    (hdeg : ∀ v : V, (H.neighborSet v).ncard ≤ 2)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), H.Adj L[i] L[i + 1])
    (hbt : ∀ (i : ℕ) (hi : i + 2 < L.length), L[i] ≠ L[i + 2]) :
    L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  by_contra hinj
  have hex : ∃ j : ℕ, ∃ hj : j < L.length, ∃ i : ℕ, ∃ hij : i < j, L[i]'(hij.trans hj) = L[j] := by
    by_contra hnone
    push Not at hnone
    apply hinj
    intro a b hab
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact (hnone b.val b.isLt a.val hlt hab).elim
    · exact Fin.ext heq
    · exact (hnone a.val a.isLt b.val hgt hab.symm).elim
  classical
  let j : ℕ := Nat.find hex
  obtain ⟨hj, i, hij, heq⟩ := Nat.find_spec hex
  have hmin : ∀ k < j, ∀ hk : k < L.length, ∀ r : ℕ, ∀ hrk : r < k,
      L[r]'(hrk.trans hk) ≠ L[k] := by
    intro k hkj hk r hrk hEq
    exact Nat.find_min hex hkj ⟨hk, r, hrk, hEq⟩
  have hne1 : i + 1 ≠ j := by
    intro h1
    have hi1 : i + 1 < L.length := h1 ▸ hj
    have h := hadj i hi1
    have heq' : L[i]'(by omega) = L[i + 1]'hi1 := by
      simpa [h1] using heq
    exact H.ne_of_adj h heq'
  have hne2 : i + 2 ≠ j := by
    intro h2
    have hi2 : i + 2 < L.length := h2 ▸ hj
    have heq' : L[i]'(by omega) = L[i + 2]'hi2 := by
      simpa [h2] using heq
    exact hbt i hi2 heq'
  have hi2_lt_j : i + 2 < j := by omega
  have hj1_lt : j - 1 < L.length := by omega
  have hadj_j : H.Adj (L[i]'(by omega)) (L[j - 1]'hj1_lt) := by
    have h := hadj (j - 1) (by omega)
    have hsub : j - 1 + 1 = j := by omega
    have h' : H.Adj (L[j - 1]'hj1_lt) (L[j]'hj) := by
      simpa [hsub] using h
    rw [heq]
    exact h'.symm
  cases i with
  | zero =>
    have h1_lt : 1 < L.length := by omega
    have hadj_1 : H.Adj (L[0]'(by omega)) (L[1]'h1_lt) := hadj 0 h1_lt
    have hle : ({L[1]'h1_lt, L[j - 1]'hj1_lt} : Set V).ncard ≤
        (H.neighborSet (L[0]'(by omega))).ncard :=
      Set.ncard_le_ncard (fun x hx => by
        rcases hx with rfl | rfl
        · exact hadj_1
        · exact hadj_j) (Set.toFinite _)
    rw [hdeg0 (by omega)] at hle
    have hne_1j : L[1]'h1_lt ≠ L[j - 1]'hj1_lt := hmin (j - 1) (by omega) hj1_lt 1 (by omega)
    rw [Set.ncard_pair hne_1j] at hle
    omega
  | succ m =>
    have hadj_prev : H.Adj (L[m + 1]'(by omega)) (L[m]'(by omega)) :=
      (hadj m (by omega)).symm
    have hadj_next : H.Adj (L[m + 1]'(by omega)) (L[m + 2]'(by omega)) :=
      hadj (m + 1) (by omega)
    have hne_pn : L[m]'(by omega) ≠ L[m + 2]'(by omega) := hbt m (by omega)
    have hne_pj : L[m]'(by omega) ≠ L[j - 1]'hj1_lt :=
      hmin (j - 1) (by omega) hj1_lt m (by omega)
    have hne_nj : L[m + 2]'(by omega) ≠ L[j - 1]'hj1_lt :=
      hmin (j - 1) (by omega) hj1_lt (m + 2) (by omega)
    have hsub : ({L[m]'(by omega), L[m + 2]'(by omega), L[j - 1]'hj1_lt} : Set V) ⊆
        H.neighborSet (L[m + 1]'(by omega)) := by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact hadj_prev
      · exact hadj_next
      · exact hadj_j
    have hle : ({L[m]'(by omega), L[m + 2]'(by omega), L[j - 1]'hj1_lt} : Set V).ncard ≤ 2 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hdeg (L[m + 1]'(by omega)))
    have hcard3 : ({L[m]'(by omega), L[m + 2]'(by omega), L[j - 1]'hj1_lt} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hne_pn, hne_pj]) (Set.toFinite _),
        Set.ncard_pair hne_nj]
    omega

/-- **The single-polytope symmetric Lemke–Howson path never repeats a vertex**
([Papadimitriou2007], Section 2.3.2, p. 36, Figure 2.2). -/
theorem symLHRun_nodup
    (hnd : IsNondegenerateSystem G.matP (rhsP M M)) (hrec : ∀ v, G.matP *ᵥ v ≤ 0 → v = 0)
    (n : ℕ) : (symLHRun G k n).Nodup := by
  have := finite_symLHNode G k
  obtain ⟨_, h0, _, hadj, hbt, _⟩ := symLHWalkFrom_props (G := G) (k := k) n
    (symLHOrigin G k) (symLHOrigin G k)
  unfold symLHRun
  refine nodup_of_nonbacktracking_deg_le_two (H := symLHGraph G k)
    (fun hpos => by
      rw [h0 hpos]
      exact ncard_neighborSet_of_symCompletelyLabeled hnd hrec (symLHOrigin G k)
        (symCompletelyLabeled_zero G))
    (fun v => by
      by_cases hv : SymCompletelyLabeled G v.z
      · rw [ncard_neighborSet_of_symCompletelyLabeled hnd hrec v hv]; omega
      · rw [ncard_neighborSet_of_not_symCompletelyLabeled hnd hrec v hv])
    hadj hbt

/-- **Termination of the single-polytope symmetric Lemke–Howson path at a nonzero completely
represented vertex** ([Papadimitriou2007], Section 2.3.2, pp. 35–36): running `symLHRun G k N`
for `N ≥ Nat.card (SymLHNode G k)` steps terminates at a nonzero completely represented vertex of
`P`. -/
theorem symLHRun_last_spec
    (hnd : IsNondegenerateSystem G.matP (rhsP M M)) (hrec : ∀ v, G.matP *ᵥ v ≤ 0 → v = 0)
    {N : ℕ} (hN : Nat.card (SymLHNode G k) ≤ N) :
    let L := symLHRun G k N
    ∃ hpos : 0 < L.length,
      let v := L[L.length - 1]'(Nat.sub_lt hpos Nat.one_pos)
      v.z ≠ 0 ∧ SymCompletelyLabeled G v.z := by
  have := finite_symLHNode G k
  classical
  let _ : Fintype (SymLHNode G k) := Fintype.ofFinite (SymLHNode G k)
  obtain ⟨hpos, h0, _, _, _, hterm⟩ := symLHWalkFrom_props (G := G) (k := k) N
    (symLHOrigin G k) (symLHOrigin G k)
  have hnodup : (symLHWalkFrom G k N (symLHOrigin G k) (symLHOrigin G k)).Nodup :=
    symLHRun_nodup hnd hrec N
  have hlen_le_card :
      (symLHWalkFrom G k N (symLHOrigin G k) (symLHOrigin G k)).length ≤
        Nat.card (SymLHNode G k) := by
    rw [Nat.card_eq_fintype_card]
    exact hnodup.length_le_card
  have hlen_le_N :
      (symLHWalkFrom G k N (symLHOrigin G k) (symLHOrigin G k)).length ≤ N :=
    hlen_le_card.trans hN
  have h1_lt : 1 < (symLHWalkFrom G k N (symLHOrigin G k) (symLHOrigin G k)).length := by
    by_contra hnot
    have hlen1 : (symLHWalkFrom G k N (symLHOrigin G k) (symLHOrigin G k)).length = 1 := by omega
    have hnone := (hterm hlen_le_N).2 hlen1
    obtain ⟨v₁, hv₁⟩ := symLHNext_origin_isSome (k := k) hnd hrec
    rw [hnone] at hv₁
    cases hv₁
  change ∃ hpos : 0 < (symLHWalkFrom G k N (symLHOrigin G k) (symLHOrigin G k)).length,
    let v := (symLHWalkFrom G k N (symLHOrigin G k) (symLHOrigin G k))[
      (symLHWalkFrom G k N (symLHOrigin G k) (symLHOrigin G k)).length - 1]'(
        Nat.sub_lt hpos Nat.one_pos)
    v.z ≠ 0 ∧ SymCompletelyLabeled G v.z
  refine ⟨hpos, ?_, ?_⟩
  · intro hz0
    set W := symLHWalkFrom G k N (symLHOrigin G k) (symLHOrigin G k)
    have hlast_eq : W[W.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = W[0]'hpos := by
      apply SymLHNode.ext
      rw [h0 hpos, symLHOrigin_z, hz0]
    have hinj := List.nodup_iff_injective_getElem.1 hnodup
    have hidx := congrArg Fin.val (@hinj ⟨W.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
      ⟨0, hpos⟩ hlast_eq)
    dsimp only at hidx
    omega
  · by_contra hncl
    have hnone := (hterm hlen_le_N).1 h1_lt
    have hdeg2 := ncard_neighborSet_of_not_symCompletelyLabeled hnd hrec
      ((symLHWalkFrom G k N (symLHOrigin G k) (symLHOrigin G k))[
        (symLHWalkFrom G k N (symLHOrigin G k) (symLHOrigin G k)).length - 1]'(
          Nat.sub_lt hpos Nat.one_pos)) hncl
    obtain ⟨nxt, hnxt⟩ := symLHNext_isSome_of_deg_two
      (prev := (symLHWalkFrom G k N (symLHOrigin G k) (symLHOrigin G k))[
        (symLHWalkFrom G k N (symLHOrigin G k) (symLHOrigin G k)).length - 2]'(by omega)) hdeg2
    rw [hnone] at hnxt
    cases hnxt

/-- **Correctness of single-polytope symmetric Lemke–Howson** ([Papadimitriou2007], Section 2.3.2,
pp. 34–36): for any symmetric bimatrix game with nonnegative payoffs, no all-zero column, and
nondegenerate polytope `P`, normalizing the terminal vertex of `symLHRun G k N` (for
`N ≥ Nat.card (SymLHNode G k)`) yields a symmetric Nash equilibrium of `G`. -/
theorem IsSymmetric.symLHRun_isSymmetricNash (hG : G.IsSymmetric)
    (hnd : IsNondegenerateSystem G.matP (rhsP M M))
    (hnn : ∀ i j, 0 ≤ G.A i j) (hcol : ∀ j, ∃ i, 0 < G.A i j)
    {N : ℕ} (hN : Nat.card (SymLHNode G k) ≤ N) :
    ∃ hpos : 0 < (symLHRun G k N).length,
      let z := ((symLHRun G k N)[(symLHRun G k N).length - 1]'(Nat.sub_lt hpos Nat.one_pos)).z
      G.IsSymmetricNash ((∑ i : M, z i)⁻¹ • z) := by
  have hrec : ∀ v, G.matP *ᵥ v ≤ 0 → v = 0 := fun _ hv =>
    hG.eq_zero_of_matP_mulVec_nonpos hnn hcol hv
  obtain ⟨hpos, hne, hcl⟩ := symLHRun_last_spec (k := k) hnd hrec hN
  exact ⟨hpos, hG.isSymmetricNash_of_symCompletelyLabeled
    ((symLHRun G k N)[(symLHRun G k N).length - 1]'(Nat.sub_lt hpos Nat.one_pos)).isVertex.mulVec_le
    hne hcl⟩

end PathFollower

end DecidablePolytope

/-- **Every nondegenerate finite symmetric bimatrix game (with arbitrary-sign payoffs) has an odd
number of symmetric Nash equilibria** ([Papadimitriou2007], Section 2.3.2, pp. 34–36). -/
theorem IsSymmetric.odd_ncard_isSymmetricNash_of_isNondegenerate [Nonempty M]
    {G : BimatrixGame M M} (hG : G.IsSymmetric) (hnd : G.IsNondegenerate) :
    Odd {x : M → ℝ | G.IsSymmetricNash x}.ncard := by
  classical
  obtain ⟨c, hA, -⟩ := G.exists_addConst_pos
  have hGc_sym : (G.addConst c).IsSymmetric := by
    ext i j
    simp only [addConst_B_apply, addConst_A_apply, Matrix.transpose_apply]
    exact congrArg (· + c) (congrFun (congrFun hG i) j)
  have hGc_nd : (G.addConst c).IsNondegenerate := isNondegenerate_addConst.2 hnd
  have heq : {x : M → ℝ | (G.addConst c).IsSymmetricNash x} =
      {x : M → ℝ | G.IsSymmetricNash x} := by
    ext x
    simp only [Set.mem_ofPred_eq, IsSymmetricNash, isNash_addConst]
  rw [← heq]
  exact hGc_sym.odd_ncard_isSymmetricNash hGc_nd.isNondegenerateSystem_matP
    (fun i j => (hA i j).le) (fun j => ⟨Classical.arbitrary M, hA _ j⟩)

end SinglePolytope

end Cslib.GameTheory.BimatrixGame
