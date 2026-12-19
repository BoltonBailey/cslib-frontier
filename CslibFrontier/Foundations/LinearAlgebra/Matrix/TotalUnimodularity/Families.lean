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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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

private theorem isTriSign_alt_sum_range (p : ℕ) :
    ∀ k : ℕ,
      (∑ r ∈ Finset.range k, (-1 : ℤ) ^ (p + r) = 0 ∧ Even k) ∨
        (∑ r ∈ Finset.range k, (-1 : ℤ) ^ (p + r) = (-1 : ℤ) ^ p ∧ Odd k)
  | 0 => Or.inl ⟨Finset.sum_range_zero _, Even.zero⟩
  | k + 1 => by
    rw [Finset.sum_range_succ]
    rcases isTriSign_alt_sum_range p k with ⟨hs, ⟨t, ht⟩⟩ | ⟨hs, ⟨t, ht⟩⟩
    · refine Or.inr ⟨?_, ⟨t, by omega⟩⟩
      have hpow : (-1 : ℤ) ^ (p + k) = (-1 : ℤ) ^ p := by
        rw [ht, pow_add, ← two_mul, pow_mul]
        norm_num
      rw [hs, zero_add, hpow]
    · refine Or.inl ⟨?_, ⟨t + 1, by omega⟩⟩
      have hpow : (-1 : ℤ) ^ (p + k) = -((-1 : ℤ) ^ p) := by
        rw [ht, ← add_assoc, pow_add _ _ 1, pow_one, pow_add, pow_mul]
        norm_num
      rw [hs, hpow, add_neg_cancel]

private theorem digraphIncMatrix_tu {m n : ℕ} (arcs : Fin n → Fin m × Fin m) :
    IsTotallyUnimodular (digraphIncMatrix arcs) := by
  refine (ghouila_houri_equitable_signing_iff (digraphIncMatrix arcs)).1.mpr fun R => ?_
  let s : Fin m → ℤ := fun i => if i ∈ R then 1 else 0
  refine ⟨s, fun i hi => Or.inl (ite_eq_left_iff.mpr fun h => absurd hi h),
    fun i hi => ite_eq_right_iff.mpr fun h => absurd h hi, fun j => ?_⟩
  let a := arcs j
  by_cases hloop : a.fst = a.snd
  · have hz : ∑ i : Fin m, s i * digraphIncMatrix arcs i j = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [digraphIncMatrix, a, hloop]
    rw [hz]
    grind
  · have hpair : ∑ i : Fin m, s i * digraphIncMatrix arcs i j =
        ∑ i ∈ ({a.fst, a.snd} : Finset (Fin m)), s i * digraphIncMatrix arcs i j :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [digraphIncMatrix, a, hloop, hi.1, hi.2]).symm
    rw [hpair, Finset.sum_pair hloop]
    simp only [digraphIncMatrix, a, hloop, Ne.symm hloop, ↓reduceIte, mul_one, mul_neg]
    dsimp only [s]
    split_ifs <;> grind

private theorem sum_mul_undirIncMatrix {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (s : Fin m → ℤ) (j : Fin (undirEdgeList G).length) {u v : Fin m}
    (heq : (undirEdgeList G)[j.val] = (u, v)) (hne : u ≠ v) :
    ∑ i : Fin m, s i * undirIncMatrix G i j = s u + s v := by
  have hsub : ∑ i : Fin m, s i * undirIncMatrix G i j =
      ∑ i ∈ ({u, v} : Finset (Fin m)), s i * undirIncMatrix G i j :=
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [undirIncMatrix, heq, hi.1, hi.2]).symm
  rw [hsub, Finset.sum_pair hne]
  simp [undirIncMatrix, heq]

private theorem undirIncMatrix_tu_iff_bipartite {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] :
    IsTotallyUnimodular (undirIncMatrix G) ↔ G.IsBipartite := by
  constructor
  · intro hTU
    obtain ⟨s, hs_on, _, hs_tri⟩ :=
      (ghouila_houri_equitable_signing_iff (undirIncMatrix G)).1.mp hTU Finset.univ
    let col : Fin m → Fin 2 := fun v => if s v = 1 then 0 else 1
    have hlt_case (u v : Fin m) (huv : u < v) (hadj : G.Adj u v) : col u ≠ col v := by
      have hmem : (u, v) ∈ undirEdgeList G := by
        simp only [undirEdgeList, List.mem_filter, decide_eq_true_eq, List.mem_flatMap,
          List.mem_map]
        exact ⟨⟨u, List.mem_finRange u, v, List.mem_finRange v, rfl⟩, huv, hadj⟩
      obtain ⟨idx, hidx, heq_uv⟩ := List.mem_iff_getElem.mp hmem
      have htri := hs_tri ⟨idx, hidx⟩
      rw [sum_mul_undirIncMatrix G s ⟨idx, hidx⟩ heq_uv huv.ne] at htri
      have hsu := hs_on u (Finset.mem_univ u)
      have hsv := hs_on v (Finset.mem_univ v)
      intro hcol_eq
      dsimp only [col] at hcol_eq
      split_ifs at hcol_eq <;> grind
    refine ⟨SimpleGraph.Coloring.mk col fun {u v} hadj => ?_⟩
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact hlt_case u v huv hadj
    · exact absurd rfl (G.ne_of_adj hadj)
    · exact fun h => hlt_case v u hvu hadj.symm h.symm
  · rintro ⟨c⟩
    refine (ghouila_houri_equitable_signing_iff (undirIncMatrix G)).1.mpr fun R => ?_
    let s : Fin m → ℤ := fun i => if i ∈ R then (if (c i).val = 0 then 1 else -1) else 0
    refine ⟨s, fun i hi => ?_,
      fun i hi => ite_eq_right_iff.mpr fun h => absurd h hi, fun j => ?_⟩
    · dsimp only [s]
      rw [ite_eq_left_iff.mpr fun h => absurd hi h]
      split_ifs <;> simp
    · have hmem : (undirEdgeList G)[j.val] ∈ undirEdgeList G := List.getElem_mem j.isLt
      simp only [undirEdgeList, List.mem_filter, decide_eq_true_eq] at hmem
      obtain ⟨huv_lt, hadj⟩ := hmem.2
      let e := (undirEdgeList G)[j.val]
      rw [sum_mul_undirIncMatrix G s j
        (show (undirEdgeList G)[j.val] = (e.1, e.2) from rfl) huv_lt.ne]
      have hval_ne : (c e.1).val ≠ (c e.2).val := fun h => c.valid hadj (Fin.ext h)
      have hcu := (c e.1).isLt
      have hcv := (c e.2).isLt
      dsimp only [s]
      split_ifs <;> grind

private theorem consecutive_ones_col_tu {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hconsec : ∀ j : Fin n, ∀ i₁ i₂ i₃ : Fin m, i₁ ≤ i₂ → i₂ ≤ i₃ →
      A i₁ j = 1 → A i₃ j = 1 → A i₂ j = 1) :
    IsTotallyUnimodular A := by
  refine (ghouila_houri_equitable_signing_iff A).1.mpr fun R => ?_
  let e := R.orderEmbOfFin rfl
  let s : Fin m → ℤ := Function.extend e (fun a => (-1 : ℤ) ^ a.val) 0
  have hrange : Set.range e = (R : Set (Fin m)) := Finset.range_orderEmbOfFin R rfl
  refine ⟨s, fun i hi => ?_,
    fun i hi => Function.extend_apply' (fun a => (-1 : ℤ) ^ a.val) (0 : Fin m → ℤ) i
      fun ⟨a, ha⟩ => hi (ha ▸ Finset.orderEmbOfFin_mem R rfl a),
    fun j => ?_⟩
  · obtain ⟨a, rfl⟩ : i ∈ Set.range e := hrange.symm ▸ hi
    rw [show s (e a) = (-1 : ℤ) ^ a.val from e.injective.extend_apply _ 0 a]
    exact neg_one_pow_eq_or ℤ a.val
  · have hsum_R : ∑ i : Fin m, s i * A i j = ∑ a : Fin R.card, (-1 : ℤ) ^ a.val * A (e a) j :=
      extend_zero_dotProduct e.injective (fun a => (-1 : ℤ) ^ a.val) fun i => A i j
    let S : Finset (Fin R.card) := Finset.univ.filter fun a => A (e a) j = 1
    have hsum_S : ∑ a : Fin R.card, (-1 : ℤ) ^ a.val * A (e a) j = ∑ a ∈ S, (-1 : ℤ) ^ a.val := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases h01 (e a) j with h | h <;> simp [h]
    rw [hsum_R, hsum_S]
    by_cases hSne : S.Nonempty
    · let lo := S.min' hSne
      let hi := S.max' hSne
      have hlo_le_hi : lo.val ≤ hi.val :=
        Fin.le_def.mp (Finset.min'_le S hi (Finset.max'_mem S hSne))
      have hS_char (a : Fin R.card) : a ∈ S ↔ lo ≤ a ∧ a ≤ hi :=
        ⟨fun ha => ⟨Finset.min'_le S a ha, Finset.le_max' S a ha⟩, fun ⟨hla, hai⟩ =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, hconsec j (e lo) (e a) (e hi)
            (e.monotone hla) (e.monotone hai)
            (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
            (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2⟩⟩
      have hbij : ∑ a ∈ S, (-1 : ℤ) ^ a.val =
          ∑ r ∈ Finset.range (hi.val - lo.val + 1), (-1 : ℤ) ^ (lo.val + r) := by
        refine Finset.sum_bij (fun a _ => a.val - lo.val) ?_ ?_ ?_ ?_
        · intro a ha
          have h := (hS_char a).mp ha
          have h1 : lo.val ≤ a.val := Fin.le_def.mp h.1
          have h2 : a.val ≤ hi.val := Fin.le_def.mp h.2
          rw [Finset.mem_range]
          omega
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 : lo.val ≤ a₁.val := Fin.le_def.mp ((hS_char a₁).mp ha₁).1
          have h2 : lo.val ≤ a₂.val := Fin.le_def.mp ((hS_char a₂).mp ha₂).1
          exact Fin.ext (by omega)
        · intro r hr
          rw [Finset.mem_range] at hr
          have hle : lo.val + r ≤ hi.val := by omega
          let a : Fin R.card := ⟨lo.val + r, lt_of_le_of_lt hle hi.isLt⟩
          exact ⟨a, (hS_char a).mpr ⟨Fin.le_def.mpr (Nat.le_add_right _ _),
            Fin.le_def.mpr hle⟩, Nat.add_sub_cancel_left lo.val r⟩
        · intro a ha
          rw [Nat.add_sub_of_le (Fin.le_def.mp ((hS_char a).mp ha).1)]
      rw [hbij]
      rcases isTriSign_alt_sum_range lo.val (hi.val - lo.val + 1) with ⟨h0, _⟩ | ⟨hp, _⟩
      · rw [h0]
        grind
      · rw [hp, isTriSign_iff_abs_le_one, abs_pow, abs_neg, abs_one, one_pow]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
      grind

private theorem c3IncMatrix_mulVec (w : Fin 3 → ℚ) :
    (c3IncMatrix.map (Int.cast : ℤ → ℚ)).mulVec w 0 = w 0 + w 1 ∧
    (c3IncMatrix.map (Int.cast : ℤ → ℚ)).mulVec w 1 = w 1 + w 2 ∧
    (c3IncMatrix.map (Int.cast : ℤ → ℚ)).mulVec w 2 = w 0 + w 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [c3IncMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three,
        Fin.val_zero, Fin.val_one, Fin.val_two, Int.cast_ite, Int.cast_one, Int.cast_zero]
      norm_num

private theorem c3IncMatrix_extreme_pt :
    IsPolyhedronExtremePt c3IncMatrix (fun _ => 1) (fun _ => (1 / 2 : ℚ)) := by
  refine ⟨⟨fun _ => by norm_num, fun i => ?_⟩, fun y z hy hz hmid => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := c3IncMatrix_mulVec (fun _ => (1 / 2 : ℚ))
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2] <;> norm_num
  · obtain ⟨hy0, hy1, hy2⟩ := c3IncMatrix_mulVec y
    obtain ⟨hz0, hz1, hz2⟩ := c3IncMatrix_mulVec z
    have hy_r0 : y 0 + y 1 ≤ 1 := by simpa only [hy0, Int.cast_one] using hy.2 0
    have hy_r1 : y 1 + y 2 ≤ 1 := by simpa only [hy1, Int.cast_one] using hy.2 1
    have hy_r2 : y 0 + y 2 ≤ 1 := by simpa only [hy2, Int.cast_one] using hy.2 2
    have hz_r0 : z 0 + z 1 ≤ 1 := by simpa only [hz0, Int.cast_one] using hz.2 0
    have hz_r1 : z 1 + z 2 ≤ 1 := by simpa only [hz1, Int.cast_one] using hz.2 1
    have hz_r2 : z 0 + z 2 ≤ 1 := by simpa only [hz2, Int.cast_one] using hz.2 2
    have hm0 : (1 / 2 : ℚ) = 1 / 2 * (y 0 + z 0) := hmid 0
    have hm1 : (1 / 2 : ℚ) = 1 / 2 * (y 1 + z 1) := hmid 1
    have hm2 : (1 / 2 : ℚ) = 1 / 2 * (y 2 + z 2) := hmid 2
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩ <;>
      · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

private theorem c3IncMatrix_int_sum_le_one (z : Fin 3 → ℤ)
    (hz : inRatPolyhedron c3IncMatrix (fun _ => 1) (fun j => (z j : ℚ))) :
    ∑ j : Fin 3, z j ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := c3IncMatrix_mulVec (fun j => (z j : ℚ))
  have hz01 : z 0 + z 1 ≤ 1 := by
    exact_mod_cast (by simpa only [h0, Int.cast_one] using hz.2 0 : (z 0 : ℚ) + z 1 ≤ 1)
  have hz12 : z 1 + z 2 ≤ 1 := by
    exact_mod_cast (by simpa only [h1, Int.cast_one] using hz.2 1 : (z 1 : ℚ) + z 2 ≤ 1)
  have hz02 : z 0 + z 2 ≤ 1 := by
    exact_mod_cast (by simpa only [h2, Int.cast_one] using hz.2 2 : (z 0 : ℚ) + z 2 ≤ 1)
  rw [Fin.sum_univ_three]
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
  refine ⟨fun arcs => digraphIncMatrix_tu arcs, fun G => undirIncMatrix_tu_iff_bipartite G, ?_,
    hc3_det, ?_, by decide, c3IncMatrix_extreme_pt, ?_, c3IncMatrix_int_sum_le_one⟩
  · rintro m n A h01 (hcol | hrow)
    · exact consecutive_ones_col_tu A h01 hcol
    · exact (isTotallyUnimodular_closure_and_pivot A).1.mp
        (consecutive_ones_col_tu A.transpose (fun j i => h01 i j)
          fun i j₁ j₂ j₃ h12 h23 h1 h3 => hrow i j₁ j₂ j₃ h12 h23 h1 h3)
  · intro htu
    have hd := htu 3 id id Function.injective_id Function.injective_id
    rw [Matrix.submatrix_id_id, hc3_det] at hd
    revert hd
    decide
  · intro hint
    obtain ⟨z₀, hz₀⟩ := hint 0
    have h2 : (2 : ℚ) * (z₀ : ℚ) = 1 := by linarith
    have h2z : 2 * z₀ = 1 := by exact_mod_cast h2
    omega

end Cslib.Matrix.TotalUnimodularity
