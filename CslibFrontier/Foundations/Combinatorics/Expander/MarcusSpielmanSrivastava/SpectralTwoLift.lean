/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral `2`-Lift Transfer and Connectedness for Bipartite Ramanujan Graphs

Spectral ingredients connecting signed adjacency matrices, `2`-lifts, Rayleigh-quotient bounds,
and connectedness for bipartite Ramanujan graphs.

## Main results

* `Cslib.Ramanujan.neg_mem_roots_signedAdj_of_coloring`: root symmetry `r ↦ -r` for bipartite
  signed adjacency matrices.
* `Cslib.Ramanujan.abs_dotProduct_mulVec_le_of_charpoly_roots`: quadratic-form bound from
  characteristic-polynomial root bounds for real symmetric matrices.
* `Cslib.Ramanujan.twoLift_bipartite_rayleigh_bound`: `2`-lift transfer of `d`-regularity,
  bipartition, and nontrivial Rayleigh-quotient bounds.
* `Cslib.Ramanujan.connected_of_isRamanujanBipartite`: connectedness of `d`-regular bipartite
  Ramanujan graphs with `3 ≤ d`.

## References

* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families I: Bipartite
  Ramanujan Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
-/

namespace Cslib.Ramanujan

open Matrix Polynomial Finset
open scoped BigOperators

/-- For any bipartite graph (`c : G.Coloring Bool`), the characteristic polynomial roots of
`signedAdjMatrix G s` are symmetric about `0`: if `r` is a root, so is `-r`. -/
public theorem neg_mem_roots_signedAdj_of_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sym2 V → Bool) (c : G.Coloring Bool)
    {r : ℝ} (hr : r ∈ (signedAdjMatrix G s).charpoly.roots) :
    -r ∈ (signedAdjMatrix G s).charpoly.roots := by
  let D : Matrix V V ℝ := Matrix.diagonal fun v => if c v then (1 : ℝ) else -1
  have hmat : D * (-(Matrix.scalar V r - signedAdjMatrix G s)) * D =
      Matrix.scalar V (-r) - signedAdjMatrix G s := by
    ext u v
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, signedAdjMatrix, Matrix.of_apply]
    by_cases huv : u = v
    · subst huv
      cases hcu : c u <;> simp
    · by_cases hadj : G.Adj u v
      · have hne : c u ≠ c v := c.valid hadj
        cases hcu : c u <;> cases hcv : c v <;> cases hs : s s(u, v) <;> simp_all
      · simp [huv, hadj]
  have hdet : (Matrix.scalar V r - signedAdjMatrix G s).det = 0 :=
    (Matrix.eval_charpoly _ r).symm.trans (Polynomial.isRoot_of_mem_roots hr)
  rw [Polynomial.mem_roots (signedAdjMatrix G s).charpoly_monic.ne_zero, Polynomial.IsRoot,
    Matrix.eval_charpoly, ← hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_neg, hdet]
  simp

/-- For a real symmetric matrix `A` whose characteristic polynomial roots all satisfy `|r| ≤ B`,
the quadratic form satisfies `|f ⬝ᵥ (A *ᵥ f)| ≤ B * (f ⬝ᵥ f)` for every `f : V → ℝ`. -/
public theorem abs_dotProduct_mulVec_le_of_charpoly_roots {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {B : ℝ}
    (hroots : ∀ r ∈ A.charpoly.roots, |r| ≤ B) (f : V → ℝ) :
    |f ⬝ᵥ (A *ᵥ f)| ≤ B * (f ⬝ᵥ f) := by
  have hH : A.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  let U : Matrix V V ℝ := hH.eigenvectorUnitary
  let y : V → ℝ := Uᵀ *ᵥ f
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hnorm : y ⬝ᵥ y = f ⬝ᵥ f := by
    calc y ⬝ᵥ y = (f ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ f) := congrArg (· ⬝ᵥ (Uᵀ *ᵥ f)) (Matrix.mulVec_transpose U f)
      _ = f ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ f)) := (Matrix.dotProduct_mulVec f U (Uᵀ *ᵥ f)).symm
      _ = f ⬝ᵥ f := by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hquad : f ⬝ᵥ (A *ᵥ f) = ∑ i : V, hH.eigenvalues i * y i ^ 2 := by
    have hspec : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [dotProduct, Matrix.mulVec_diagonal, y, sq, mul_left_comm]
  rw [hquad, ← hnorm, dotProduct, Finset.mul_sum]
  calc |∑ i : V, hH.eigenvalues i * y i ^ 2|
      ≤ ∑ i : V, |hH.eigenvalues i * y i ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : V, |hH.eigenvalues i| * y i ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg (y i))]
    _ ≤ ∑ i : V, B * (y i * y i) := Finset.sum_le_sum fun i _ => by
        rw [← sq]
        have hmem : hH.eigenvalues i ∈ A.charpoly.roots :=
          hH.roots_charpoly_eq_eigenvalues ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)
        exact mul_le_mul_of_nonneg_right (hroots _ hmem) (sq_nonneg _)

/-- Parameterized 2-lift bipartite Rayleigh-bound transfer: if `G` is `d`-regular with 2-coloring
`c` and nontrivial Rayleigh bound `B`, and `s : Sym2 V → Bool` is an edge signing whose signed
adjacency quadratic form is bounded by `B` everywhere, then `twoLift G s` is `d`-regular with a
lifted 2-coloring and the same nontrivial Rayleigh bound `B`. -/
public theorem twoLift_bipartite_rayleigh_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (c : G.Coloring Bool) {B : ℝ}
    (hquad : ∀ f : V → ℝ,
      (∑ v : V, f v = 0) →
      (∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) →
      |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ B * (f ⬝ᵥ f))
    (s : Sym2 V → Bool)
    (hAs_bound : ∀ g : V → ℝ, |g ⬝ᵥ (signedAdjMatrix G s *ᵥ g)| ≤ B * (g ⬝ᵥ g)) :
    ∀ [DecidableRel (twoLift G s).Adj],
      (twoLift G s).IsRegularOfDegree d ∧
      ∃ c_lift : (twoLift G s).Coloring Bool,
        ∀ f : V × Fin 2 → ℝ,
          (∑ p : V × Fin 2, f p = 0) →
          (∑ p : V × Fin 2, (if c_lift p then (1 : ℝ) else -1) * f p = 0) →
          |f ⬝ᵥ ((twoLift G s).adjMatrix ℝ *ᵥ f)| ≤ B * (f ⬝ᵥ f) := by
  classical
  intro _
  have hreg_lift : (twoLift G s).IsRegularOfDegree d := fun ⟨u, a⟩ => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hreg u,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun p _ => p.1)
      (fun p hp => (SimpleGraph.mem_neighborFinset G u p.1).mpr
        ((SimpleGraph.mem_neighborFinset (twoLift G s) (u, a) p).mp hp).1)
      (fun ⟨v₁, b₁⟩ h1 ⟨v₂, b₂⟩ h2 heq => ?_)
      (fun v hv => ⟨(v, if s s(u, v) then 1 - a else a),
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mp hv,
          by split_ifs <;> (fin_cases a <;> simp)⟩, rfl⟩)
    dsimp only at heq
    subst heq
    have ha1 := ((SimpleGraph.mem_neighborFinset (twoLift G s) (u, a) (v₁, b₁)).mp h1).2
    have ha2 := ((SimpleGraph.mem_neighborFinset (twoLift G s) (u, a) (v₁, b₂)).mp h2).2
    refine Prod.ext rfl ?_
    split_ifs at ha1 ha2
    · fin_cases a <;> fin_cases b₁ <;> fin_cases b₂ <;> simp_all
    · exact ha1.symm.trans ha2
  refine ⟨hreg_lift, SimpleGraph.Coloring.mk (fun p => c p.1) fun h => c.valid h.1,
    fun f hf1 hf2 => ?_⟩
  let fpos : V → ℝ := fun u => f (u, 0) + f (u, 1)
  let fneg : V → ℝ := fun u => f (u, 0) - f (u, 1)
  have hfpos1 : ∑ u : V, fpos u = 0 := by
    simpa [fpos, Fintype.sum_prod_type, Fin.sum_univ_two] using hf1
  have hfpos2 : ∑ u : V, (if c u then (1 : ℝ) else -1) * fpos u = 0 := by
    have h : ∑ p : V × Fin 2, (if c p.1 then (1 : ℝ) else -1) * f p = 0 := hf2
    simpa [fpos, Fintype.sum_prod_type, Fin.sum_univ_two, mul_add] using h
  have hparseval : 2 * (f ⬝ᵥ f) = fpos ⬝ᵥ fpos + fneg ⬝ᵥ fneg := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum,
      ← Finset.sum_add_distrib, fpos, fneg]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hquad_split : 2 * (f ⬝ᵥ ((twoLift G s).adjMatrix ℝ *ᵥ f)) =
      fpos ⬝ᵥ (G.adjMatrix ℝ *ᵥ fpos) + fneg ⬝ᵥ (signedAdjMatrix G s *ᵥ fneg) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Finset.mul_sum, ← Finset.sum_add_distrib, SimpleGraph.adjMatrix_apply,
      signedAdjMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj u v
    · cases hs_uv : s s(u, v) <;>
        simp only [twoLift, hadj, hs_uv, ↓reduceIte, Bool.false_eq_true, fpos, fneg, ne_eq,
          Fin.isValue, zero_ne_one, one_ne_zero, not_false_eq_true, not_true_eq_false,
          and_true, and_false] <;> ring
    · simp [twoLift, hadj]
  have htot : 2 * |f ⬝ᵥ ((twoLift G s).adjMatrix ℝ *ᵥ f)| ≤ 2 * (B * (f ⬝ᵥ f)) := by
    conv_lhs => rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, hquad_split]
    rw [mul_left_comm, hparseval, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hquad fpos hfpos1 hfpos2) (hAs_bound fneg))
  linarith

/-- Any `d`-regular bipartite Ramanujan graph with `3 ≤ d` on a nonempty vertex set is connected
(since `2 √(d - 1) < d`, a second connected component would yield a balanced eigenvector of
eigenvalue `d`). -/
public theorem connected_of_isRamanujanBipartite {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd3 : 3 ≤ d)
    (hR : IsRamanujanBipartite G d) : G.Connected := by
  classical
  obtain ⟨hreg, c, hquad⟩ := hR
  refine SimpleGraph.Connected.mk fun u₀ v₀ => ?_
  by_contra hnot
  let C : Finset V := Finset.univ.filter fun w => G.Reachable u₀ w
  have hu₀_in : u₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hCc_pos : 0 < Cᶜ.card :=
    Finset.card_pos.mpr ⟨v₀, Finset.mem_compl.mpr fun h => hnot (Finset.mem_filter.mp h).2⟩
  have hclosed (u v : V) (huv : G.Adj u v) : u ∈ C ↔ v ∈ C := by
    simpa [C] using ⟨fun h => h.trans huv.reachable, fun h => h.trans huv.symm.reachable⟩
  have hbal (S : Finset V) (hS : ∀ u v, G.Adj u v → (u ∈ S ↔ v ∈ S)) :
      ∑ v ∈ S, (if c v then (1 : ℝ) else -1) = 0 := by
    have hside (b : Bool) : d * (S.filter (c · = b)).card =
        ∑ u ∈ S.filter (c · = b), ∑ v ∈ S.filter (c · = !b), if G.Adj u v then 1 else 0 := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨huS, hub⟩ := Finset.mem_filter.mp hu
      rw [← hreg u, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole]
      congr 1
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      refine ⟨fun huv => ⟨⟨(hS u v huv).mp huS, ?_⟩, huv⟩, (·.2)⟩
      have hne := c.valid huv
      cases b <;> cases hcv : c v <;> simp_all
    have hcount : d * (S.filter (c · = true)).card = d * (S.filter (c · = false)).card := by
      rw [hside true, hside false, Bool.not_true, Bool.not_false, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [G.adj_comm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      show S.filter (fun v => ¬ c v = true) = S.filter (c · = false) from
        Finset.ext fun _ => by simp,
      Nat.eq_of_mul_eq_mul_left (by omega) hcount]
    ring
  let f : V → ℝ := fun v => if v ∈ C then (Cᶜ.card : ℝ) else -(C.card : ℝ)
  have hf1 : ∑ v : V, f v = 0 := by
    simp [f, Finset.sum_ite, Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff, mul_comm]
  have hf2 : ∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0 := by
    simp only [f, mul_ite, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff, ← Finset.sum_mul,
      hbal C hclosed, hbal Cᶜ fun u v huv => by simp [hclosed u v huv], zero_mul, add_zero]
  have heig : G.adjMatrix ℝ *ᵥ f = (d : ℝ) • f := by
    ext u
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
      ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    rw [Finset.sum_congr rfl fun v hv =>
        show f v = f u by simp [f, hclosed u v (Finset.mem_filter.mp hv).2],
      Finset.sum_const, nsmul_eq_mul,
      show Finset.univ.filter (G.Adj u ·) = G.neighborFinset u from
        Finset.ext fun _ => by simp [SimpleGraph.mem_neighborFinset],
      SimpleGraph.card_neighborFinset_eq_degree, hreg u]
  have hnorm_pos : 0 < f ⬝ᵥ f :=
    Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨u₀, Finset.mem_univ _, by simp only [f, hu₀_in, ↓reduceIte]; positivity⟩
  have hbound := hquad f hf1 hf2
  rw [heig, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d),
    abs_of_pos hnorm_pos] at hbound
  have hd_le : (d : ℝ) ≤ 2 * Real.sqrt ((d : ℝ) - 1) := le_of_mul_le_mul_right hbound hnorm_pos
  have hsq : (d : ℝ) ^ 2 ≤ (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 := by
    nlinarith [Real.sqrt_nonneg ((d : ℝ) - 1)]
  rw [mul_pow, Real.sq_sqrt (by cast_linarith)] at hsq
  cast_nlinarith

end Cslib.Ramanujan
