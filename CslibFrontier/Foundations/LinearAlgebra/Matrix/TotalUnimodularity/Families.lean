/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.HoffmanKruskal
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.GhouilaHouriCamion

/-!
# Canonical totally unimodular families and the `C_3` sharpness witness

Zero-`Real` (`assert_not_exists Real`) and zero-`Complex` (`assert_not_exists Complex`) theory of
canonical totally unimodular matrix families and the odd-triangle sharpness obstruction:

* `digraphIncMatrix`, `undirEdgeList`, `undirIncMatrix`, `c3IncMatrix`.
* `canonical_tu_families_poincare_bipartite_interval_and_c3`: H. Poincaré's (1900) directed graph
  incidence theorem, undirected incidence total unimodularity `↔ SimpleGraph.IsBipartite`,
  consecutive-ones interval matrices (rows or columns), and the `C_3` (`det = 2`) fractional
  extreme-point witness `(1/2, 1/2, 1/2)`.

## References

* H. Poincaré, *Second complément à l'Analysis Situs*, *Proc. London Math. Soc.* 32 (1900),
  277–308.
* [Schrijver1986], Chapter 19, Section 19.3.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Matrix.TotalUnimodularity

open scoped BigOperators

/-- Directed graph vertex-arc incidence matrix (`+1` at tail, `-1` at head, `0` on self-loops and
non-incident vertices). -/
@[expose] def digraphIncMatrix {m n : ℕ} (arcs : Fin n → Fin m × Fin m) :
    Matrix (Fin m) (Fin n) ℤ :=
  fun i j =>
    let a := arcs j
    if a.fst = a.snd then 0
    else if i = a.fst then 1
    else if i = a.snd then -1
    else 0

/-- Canonically ordered computable list of undirected edges `{p : Fin m × Fin m | u < v ∧ Adj u v}`
of `G : SimpleGraph (Fin m)`. -/
@[expose] def undirEdgeList {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    List (Fin m × Fin m) :=
  ((List.finRange m).flatMap fun u => (List.finRange m).map fun v => (u, v)).filter
    fun p => decide (p.fst < p.snd ∧ G.Adj p.fst p.snd)

/-- Computable `{0, 1}` vertex-edge incidence matrix of an undirected simple graph `G`. -/
@[expose] def undirIncMatrix {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    Matrix (Fin m) (Fin (undirEdgeList G).length) ℤ :=
  fun i j =>
    let e := (undirEdgeList G)[j.val]
    if i = e.fst ∨ i = e.snd then 1 else 0

/-- Explicit `3 × 3` `{0, 1}` incidence matrix of the odd triangle `C_3` (`det = 2`). -/
@[expose] def c3IncMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => if j.val = i.val ∨ j.val = (i.val + 1) % 3 then 1 else 0

private theorem sum_range_neg_one_pow (k : ℕ) :
    ∑ r ∈ Finset.range k, (-1 : ℤ) ^ r = (k % 2 : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, neg_one_pow_eq_pow_mod_two]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.add_mod]

private theorem digraphIncMatrix_tu {m n : ℕ} (arcs : Fin n → Fin m × Fin m) :
    IsTotallyUnimodular (digraphIncMatrix arcs) := by
  refine (ghouila_houri_equitable_signing_iff _).1.mpr fun R =>
    ⟨fun i => if i ∈ R then 1 else 0,
      fun i hi => by simp [hi], fun i hi => by simp [hi], fun j => ?_⟩
  by_cases hloop : (arcs j).1 = (arcs j).2
  · simp [digraphIncMatrix, hloop, IsTriSign]
  · rw [← Finset.sum_subset (Finset.subset_univ {(arcs j).1, (arcs j).2}) fun i _ hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [digraphIncMatrix, hloop, hi.1, hi.2],
      Finset.sum_pair hloop]
    simp only [digraphIncMatrix, hloop, Ne.symm hloop, ↓reduceIte, mul_one, mul_neg]
    split_ifs <;> grind

private theorem sum_mul_undirIncMatrix {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (s : Fin m → ℤ) (j : Fin (undirEdgeList G).length) {u v : Fin m}
    (heq : (undirEdgeList G)[j.val] = (u, v)) (hne : u ≠ v) :
    ∑ i : Fin m, s i * undirIncMatrix G i j = s u + s v := by
  rw [← Finset.sum_subset (Finset.subset_univ {u, v}) fun i _ hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [undirIncMatrix, heq, hi.1, hi.2],
    Finset.sum_pair hne]
  simp [undirIncMatrix, heq]

private theorem undirIncMatrix_tu_iff_bipartite {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] :
    IsTotallyUnimodular (undirIncMatrix G) ↔ G.IsBipartite := by
  constructor
  · intro hTU
    obtain ⟨s, hs_on, _, hs_tri⟩ := (ghouila_houri_equitable_signing_iff _).1.mp hTU Finset.univ
    have hpm (v) := hs_on v (Finset.mem_univ v)
    have hlt {u v : Fin m} (huv : u < v) (hadj : G.Adj u v) : s u ≠ s v := by
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp
        (show (u, v) ∈ undirEdgeList G by simp [undirEdgeList, huv, hadj])
      grind [sum_mul_undirIncMatrix G s ⟨idx, hidx⟩ heq huv.ne ▸ hs_tri ⟨idx, hidx⟩, hpm u, hpm v]
    refine ⟨SimpleGraph.Coloring.mk (fun v => if s v = 1 then 0 else 1) fun {u v} hadj => ?_⟩
    have hne : s u ≠ s v := (lt_or_gt_of_ne (G.ne_of_adj hadj)).elim
      (fun h => hlt h hadj) fun h => (hlt h hadj.symm).symm
    split_ifs <;> grind [hpm u, hpm v]
  · rintro ⟨c⟩
    refine (ghouila_houri_equitable_signing_iff _).1.mpr fun R =>
      ⟨fun i => if i ∈ R then (if (c i).val = 0 then 1 else -1) else 0,
        fun i hi => by by_cases h : (c i).val = 0 <;> simp [hi, h],
        fun i hi => by simp [hi], fun j => ?_⟩
    have hmem : (undirEdgeList G)[j.val] ∈ undirEdgeList G := List.getElem_mem j.isLt
    simp only [undirEdgeList, List.mem_filter, decide_eq_true_eq] at hmem
    rw [sum_mul_undirIncMatrix G _ j rfl hmem.2.1.ne]
    have hne : (c (undirEdgeList G)[j.val].1).val ≠ (c (undirEdgeList G)[j.val].2).val :=
      fun h => c.valid hmem.2.2 (Fin.ext h)
    split_ifs <;> grind [(c _).isLt]

private theorem consecutive_ones_col_tu {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hconsec : ∀ j : Fin n, ∀ i₁ i₂ i₃ : Fin m, i₁ ≤ i₂ → i₂ ≤ i₃ →
      A i₁ j = 1 → A i₃ j = 1 → A i₂ j = 1) :
    IsTotallyUnimodular A := (ghouila_houri_equitable_signing_iff A).1.mpr fun R => by
  let e := R.orderEmbOfFin rfl
  let s : Fin m → ℤ := Function.extend e (fun a => (-1 : ℤ) ^ a.val) 0
  refine ⟨s, fun i hi => ?_, fun i hi => Function.extend_apply' _ (0 : Fin m → ℤ) i
      fun ⟨a, ha⟩ => hi (ha ▸ Finset.orderEmbOfFin_mem R rfl a), fun j => ?_⟩
  · obtain ⟨a, rfl⟩ : i ∈ Set.range e := (Finset.range_orderEmbOfFin R rfl).symm ▸ hi
    exact (show s (e a) = (-1 : ℤ) ^ a.val from e.injective.extend_apply _ 0 a).symm ▸
      neg_one_pow_eq_or ℤ a.val
  · let S : Finset (Fin R.card) := Finset.univ.filter fun a => A (e a) j = 1
    rw [show ∑ i, s i * A i j = ∑ a ∈ S, (-1 : ℤ) ^ a.val from
        (extend_zero_dotProduct e.injective _ _).trans <| by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun a _ => by rcases h01 (e a) j with h | h <;> simp [h]]
    by_cases hSne : S.Nonempty
    · let lo := S.min' hSne
      let hi := S.max' hSne
      have hS_img : S.image Fin.val = Finset.Ico lo.val (hi.val + 1) := Finset.ext fun x => by
        simp only [Finset.mem_image, Finset.mem_Ico]
        exact ⟨fun ⟨a, ha, hax⟩ =>
          hax ▸ ⟨Finset.min'_le S a ha, Nat.lt_succ_of_le (Finset.le_max' S a ha)⟩,
          fun ⟨h1, h2⟩ => ⟨⟨x, lt_of_le_of_lt (Nat.le_of_lt_succ h2) hi.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconsec j (e lo) (e _) (e hi)
              (e.monotone h1) (e.monotone (Nat.le_of_lt_succ h2))
              (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
              (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2⟩, rfl⟩⟩
      rw [← Finset.sum_image (f := fun x : ℕ => (-1 : ℤ) ^ x) fun _ _ _ _ h => Fin.ext h,
        hS_img, Finset.sum_Ico_eq_sub _
          (Nat.le_succ_of_le (Finset.min'_le S hi (Finset.max'_mem S hSne))),
        sum_range_neg_one_pow, sum_range_neg_one_pow]
      grind
    · simp [Finset.not_nonempty_iff_eq_empty.mp hSne, IsTriSign]

private theorem c3IncMatrix_mulVec (w : Fin 3 → ℚ) :
    (c3IncMatrix.map (Int.cast : ℤ → ℚ)).mulVec w 0 = w 0 + w 1 ∧
    (c3IncMatrix.map (Int.cast : ℤ → ℚ)).mulVec w 1 = w 1 + w 2 ∧
    (c3IncMatrix.map (Int.cast : ℤ → ℚ)).mulVec w 2 = w 0 + w 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [c3IncMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three,
        Fin.val_zero, Fin.val_one, Fin.val_two, Int.cast_ite, Int.cast_one, Int.cast_zero]
      simp [add_comm]

private theorem c3IncMatrix_extreme_pt :
    IsPolyhedronExtremePt c3IncMatrix (fun _ => 1) (fun _ => (1 / 2 : ℚ)) := by
  refine ⟨⟨fun _ => by grind, fun i => ?_⟩, fun y z hy hz hmid => ?_⟩
  · have ⟨_, _, _⟩ := c3IncMatrix_mulVec (fun _ => (1 / 2 : ℚ))
    match i with | 0 | 1 | 2 => grind
  · have ⟨_, _, _⟩ := c3IncMatrix_mulVec y
    have ⟨_, _, _⟩ := c3IncMatrix_mulVec z
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩ <;> match j with
      | 0 | 1 | 2 =>
        grind [hy.2 0, hy.2 1, hy.2 2, hz.2 0, hz.2 1, hz.2 2, hmid 0, hmid 1, hmid 2, Int.cast_one]

private theorem c3IncMatrix_int_sum_le_one (z : Fin 3 → ℤ)
    (hz : inRatPolyhedron c3IncMatrix (fun _ => 1) (fun j => (z j : ℚ))) :
    ∑ j : Fin 3, z j ≤ 1 := by
  obtain ⟨_, _, _⟩ := c3IncMatrix_mulVec (fun j => (z j : ℚ))
  have h2z : 2 * ∑ j : Fin 3, z j ≤ 3 := Int.cast_le (R := ℚ).mp <| by
    simp only [Fin.sum_univ_three, Int.cast_mul, Int.cast_ofNat, Int.cast_add]
    grind [hz.2 0, hz.2 1, hz.2 2, Int.cast_one]
  omega

/-- Canonical totally unimodular matrix families and the `C_3` odd-cycle sharpness witness:
(1) H. Poincaré (1900): every directed graph incidence matrix is totally unimodular;
(2) an undirected graph incidence matrix `undirIncMatrix G` is totally unimodular iff
`G.IsBipartite`;
(3) every `{0, 1}` matrix with consecutive ones in columns or in rows is totally unimodular;
(4) `c3IncMatrix` has determinant `2`, is not totally unimodular, has entry sum `6`, admits the
non-integral extreme point `(1/2, 1/2, 1/2)` on `P(c3IncMatrix, 1)`, and bounds every integer
feasible point to coordinate sum `≤ 1`. -/
theorem canonical_tu_families_poincare_bipartite_interval_and_c3 :
    (∀ {m n : ℕ} (arcs : Fin n → Fin m × Fin m), IsTotallyUnimodular (digraphIncMatrix arcs)) ∧
    (∀ {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      IsTotallyUnimodular (undirIncMatrix G) ↔ G.IsBipartite) ∧
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
      (∀ i j, A i j = 0 ∨ A i j = 1) →
      ((∀ j : Fin n, ∀ i₁ i₂ i₃ : Fin m, i₁ ≤ i₂ → i₂ ≤ i₃ →
          A i₁ j = 1 → A i₃ j = 1 → A i₂ j = 1) ∨
        (∀ i : Fin m, ∀ j₁ j₂ j₃ : Fin n, j₁ ≤ j₂ → j₂ ≤ j₃ →
          A i j₁ = 1 → A i j₃ = 1 → A i j₂ = 1)) →
      IsTotallyUnimodular A) ∧
    c3IncMatrix.det = 2 ∧
    ¬ IsTotallyUnimodular c3IncMatrix ∧
    (∑ i : Fin 3, ∑ j : Fin 3, c3IncMatrix i j) = 6 ∧
    IsPolyhedronExtremePt c3IncMatrix (fun _ => 1) (fun _ => (1 / 2 : ℚ)) ∧
    ¬ IsIntegralVec (fun _ : Fin 3 => (1 / 2 : ℚ)) ∧
    (∀ z : Fin 3 → ℤ, inRatPolyhedron c3IncMatrix (fun _ => 1) (fun j => (z j : ℚ)) →
      ∑ j : Fin 3, z j ≤ 1) := by
  have hc3_det : c3IncMatrix.det = 2 := by decide
  refine ⟨fun arcs => digraphIncMatrix_tu arcs, fun G => undirIncMatrix_tu_iff_bipartite G,
    fun A h01 h => h.elim (consecutive_ones_col_tu A h01) fun hrow =>
      (isTotallyUnimodular_closure_and_pivot A).1.mp
        (consecutive_ones_col_tu A.transpose (fun j i => h01 i j) hrow),
    hc3_det,
    fun htu => absurd
      (by simpa [hc3_det] using htu 3 id id Function.injective_id Function.injective_id)
      (by decide),
    by decide, c3IncMatrix_extreme_pt, ?_, c3IncMatrix_int_sum_le_one⟩
  intro hint
  obtain ⟨z₀, hz₀⟩ := hint 0
  have h2z : 2 * z₀ = 1 := by exact_mod_cast (by grind : (2 : ℚ) * z₀ = 1)
  omega

end Cslib.Matrix.TotalUnimodularity
