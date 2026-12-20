/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Graph
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-set vertex support and clique threshold potential

For a finite set of edges `A : Finset (Edge n)` on `n` vertices and clique size `k ≥ 2`, the
threshold exponent is `cliqueAlpha k = 2 / (k - 1)` and the threshold potential is
`potential k A = #(verts A) - cliqueAlpha k * #A`, corresponding to the negative base-`n`
log-expectation exponent of `A` in the Erdős–Rényi random graph `G(n, n ^ (-cliqueAlpha k))`
[Rossman2008].

An edge set `A` is `Small k A` when `2 * #(verts A) < k`. The central algebraic identity of this
file (`potential_ge_sq_div_of_union`) shows that whenever `A` and `B` each span at most `k / 2`
vertices and their union spans at least `k / 2` vertices, their union (which omits edges crossing
between `verts A \ verts B` and `verts B \ verts A`) satisfies
`potential k (A ∪ B) ≥ k ^ 2 / (4 * (k - 1)) > (k + 1) / 4`.
Together with the singleton boundary bound for `k = 3, 4` (`potential_singleton_ge_of_not_small`),
this supplies the uniform `(k + 1) / 4 > k / 4` exponent gap intended for the `ω(n ^ (k / 4))`
constant-depth `k`-clique lower bound.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.verts`: the set of vertices incident to an edge set.
* `Cslib.Circuits.Boolean.RossmanClique.cliqueAlpha`: the clique threshold exponent `2 / (k - 1)`.
* `Cslib.Circuits.Boolean.RossmanClique.potential`: the threshold potential
  `#(verts A) - cliqueAlpha k * #A`.
* `Cslib.Circuits.Boolean.RossmanClique.Small`: predicate `2 * #(verts A) < k`.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.card_cliqueEdges`: `#(cliqueEdges X) = (#X).choose 2`.
* `Cslib.Circuits.Boolean.RossmanClique.card_union_add_inter_choose_two_le`: edge-count bound for
  a union of two edge sets via their vertex supports.
* `Cslib.Circuits.Boolean.RossmanClique.potential_nonneg_of_card_verts_le`: every edge set on at
  most `k` vertices has nonnegative potential.
* `Cslib.Circuits.Boolean.RossmanClique.potential_ge_sq_div_of_union`: union of two edge sets of
  vertex size at most `k / 2` reaching at least `k / 2` has potential at least `k² / (4 (k - 1))`.
* `Cslib.Circuits.Boolean.RossmanClique.potential_ge_of_small_union`: uniform `(k + 1) / 4` bound
  when two `Small k` edge sets merge into a non-`Small k` edge set.
* `Cslib.Circuits.Boolean.RossmanClique.potential_singleton_ge_of_not_small`: singleton edge bound
  for `k ≥ 3` (`k = 3, 4`).
* `Cslib.Circuits.Boolean.RossmanClique.potential_ge_of_small_union_or_singleton`: unified
  `(k + 1) / 4` bound for merging a `Small k` edge set with a `Small k` or singleton edge set.
* `Cslib.Circuits.Boolean.RossmanClique.potential_ge_one_of_nonempty_small`: every nonempty
  `Small k` edge set has potential at least `1`.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph

variable {n : ℕ}

/-! ### Vertex support and clique edges -/

/-- The vertices incident to at least one edge in `A`. -/
@[expose] def verts (A : Finset (Edge n)) : Finset (Fin n) :=
  A.biUnion fun e => e.val.toFinset

/-- The empty edge set has empty vertex support. -/
@[simp] theorem verts_empty : verts (∅ : Finset (Edge n)) = ∅ := by
  simp [verts]

/-- The vertex support of a singleton edge is its pair of endpoints. -/
@[simp] theorem verts_singleton (e : Edge n) : verts {e} = e.val.toFinset := by
  simp [verts]

/-- Vertex support distributes over union. -/
@[simp] theorem verts_union (A B : Finset (Edge n)) : verts (A ∪ B) = verts A ∪ verts B :=
  Finset.union_biUnion

/-- Vertex support is monotone in the edge set. -/
theorem verts_mono {A B : Finset (Edge n)} (h : A ⊆ B) : verts A ⊆ verts B :=
  biUnion_subset_biUnion_of_subset_left _ h

/-- Every simple edge has exactly `2` endpoints. -/
@[simp] theorem card_toFinset_edge (e : Edge n) : e.val.toFinset.card = 2 := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | mk u v =>
    have huv : u ≠ v := by simpa using hz
    simp [Sym2.toFinset_mk_eq, huv]

/-- A singleton edge spans `2` vertices. -/
theorem card_verts_singleton (e : Edge n) : (verts {e}).card = 2 := by
  rw [verts_singleton, card_toFinset_edge]

/-- An edge set `A` spans at most `2 * #A` vertices. -/
theorem card_verts_le_two_mul (A : Finset (Edge n)) : (verts A).card ≤ 2 * A.card := by
  calc (verts A).card ≤ ∑ e ∈ A, e.val.toFinset.card := card_biUnion_le
    _ = ∑ _e ∈ A, 2 := sum_congr rfl fun e _ => card_toFinset_edge e
    _ = 2 * A.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Any nonempty edge set spans at least `2` vertices. -/
theorem two_le_card_verts_of_nonempty {A : Finset (Edge n)} (hA : A.Nonempty) :
    2 ≤ (verts A).card := by
  obtain ⟨e, he⟩ := hA
  have hsub : e.val.toFinset ⊆ verts A := by
    rw [← verts_singleton]
    exact verts_mono (singleton_subset_iff.mpr he)
  exact (card_toFinset_edge e).symm.trans_le (card_le_card hsub)

/-- An edge set lies in `cliqueEdges X` iff its vertex support lies in `X`. -/
theorem subset_cliqueEdges_iff {A : Finset (Edge n)} {X : Finset (Fin n)} :
    A ⊆ cliqueEdges X ↔ verts A ⊆ X := by
  simp only [verts, cliqueEdges, subset_iff, mem_filter, mem_univ, true_and, mem_biUnion]
  exact ⟨fun h x ⟨e, heA, hxe⟩ => h heA hxe, fun h e heA x hxe => h ⟨e, heA, hxe⟩⟩

/-- Every edge set is contained in the clique edges on its own vertex support. -/
theorem subset_cliqueEdges_verts (A : Finset (Edge n)) : A ⊆ cliqueEdges (verts A) :=
  subset_cliqueEdges_iff.mpr Subset.rfl

/-- `cliqueEdges` is monotone in the vertex set. -/
theorem cliqueEdges_mono {X Y : Finset (Fin n)} (h : X ⊆ Y) : cliqueEdges X ⊆ cliqueEdges Y :=
  fun _ he => mem_cliqueEdges.mpr ((mem_cliqueEdges.mp he).trans h)

/-- `cliqueEdges` of the full vertex set is all edges. -/
@[simp] theorem cliqueEdges_univ :
    cliqueEdges (univ : Finset (Fin n)) = univ := by
  ext e
  simp

/-- `cliqueEdges` commutes with binary intersection. -/
theorem cliqueEdges_inter (X Y : Finset (Fin n)) :
    cliqueEdges X ∩ cliqueEdges Y = cliqueEdges (X ∩ Y) := by
  ext e
  simp only [mem_inter, mem_cliqueEdges, subset_inter_iff]

/-- Two edges with the same 2-element vertex set are equal. -/
theorem toFinset_edge_injective :
    Function.Injective (fun e : Edge n => e.val.toFinset) := by
  rintro ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ h
  apply Subtype.ext
  induction z₁ using Sym2.ind with
  | mk u₁ v₁ =>
    induction z₂ using Sym2.ind with
    | mk u₂ v₂ =>
      simp only [Sym2.toFinset_mk_eq] at h
      have hu₁ : u₁ = u₂ ∨ u₁ = v₂ := by
        have := Finset.ext_iff.mp h u₁
        simpa using this.mp (by simp)
      have hv₁ : v₁ = u₂ ∨ v₁ = v₂ := by
        have := Finset.ext_iff.mp h v₁
        simpa using this.mp (by simp)
      have hne₁ : u₁ ≠ v₁ := by simpa using h₁
      rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
      · exact absurd rfl hne₁
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne₁

/-- There are `(#X).choose 2` possible edges inside a vertex set `X`. -/
theorem card_cliqueEdges (X : Finset (Fin n)) : (cliqueEdges X).card = X.card.choose 2 := by
  rw [← card_powersetCard]
  refine card_nbij (fun e => e.val.toFinset) ?_ ?_ ?_
  · intro e he
    simp only [mem_coe, mem_powersetCard, mem_cliqueEdges] at he ⊢
    exact ⟨he, card_toFinset_edge e⟩
  · intro e₁ _ e₂ _ h
    exact toFinset_edge_injective h
  · intro s hs
    simp only [mem_coe, mem_powersetCard] at hs
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hs.2
    refine ⟨edge huv, ?_, by simp⟩
    simpa [mem_cliqueEdges] using hs.1

/-- An edge set has at most `(#(verts A)).choose 2` edges. -/
theorem card_le_card_verts_choose_two (A : Finset (Edge n)) :
    A.card ≤ (verts A).card.choose 2 :=
  (card_le_card (subset_cliqueEdges_verts A)).trans_eq (card_cliqueEdges (verts A))

/-- Edge count of a union of two edge sets bounded via inclusion-exclusion on their vertex
supports. -/
theorem card_union_add_inter_choose_two_le (A B : Finset (Edge n)) :
    (A ∪ B).card + (verts A ∩ verts B).card.choose 2 ≤
      (verts A).card.choose 2 + (verts B).card.choose 2 := by
  have hsub : A ∪ B ⊆ cliqueEdges (verts A) ∪ cliqueEdges (verts B) :=
    union_subset_union (subset_cliqueEdges_verts A) (subset_cliqueEdges_verts B)
  have hiu := card_union_add_card_inter (cliqueEdges (verts A)) (cliqueEdges (verts B))
  rw [cliqueEdges_inter, card_cliqueEdges, card_cliqueEdges, card_cliqueEdges] at hiu
  exact (Nat.add_le_add_right (card_le_card hsub) _).trans_eq hiu

/-- Real identity `2 * (m.choose 2 : ℝ) = m * (m - 1)` valid for all `m : ℕ`, including `0`. -/
private theorem two_mul_choose_two_real (m : ℕ) :
    2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have hnat : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ (m + 1) * m := by
        simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (m + 1) |>.two_dvd
      simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' hdvd
    have hreal : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast hnat
    rw [hreal]
    push_cast
    ring

/-! ### Clique threshold potential -/

/-- The critical threshold exponent `2 / (k - 1)` for `k`-clique in `G(n, n ^ (-α))`. -/
@[expose] noncomputable def cliqueAlpha (k : ℕ) : ℝ :=
  2 / ((k : ℝ) - 1)

/-- `cliqueAlpha k` is strictly positive for `k ≥ 2`. -/
theorem cliqueAlpha_pos {k : ℕ} (hk : 2 ≤ k) : 0 < cliqueAlpha k :=
  div_pos (by norm_num) (by cast_linarith)

/-- `cliqueAlpha k ≤ 1` for `k ≥ 3`. -/
theorem cliqueAlpha_le_one {k : ℕ} (hk : 3 ≤ k) : cliqueAlpha k ≤ 1 := by
  rw [cliqueAlpha, div_le_one] <;> cast_linarith

/-- Critical threshold balance `cliqueAlpha k * (k.choose 2) = k` for `k ≥ 2`. -/
theorem cliqueAlpha_mul_choose_two (k : ℕ) (hk : 2 ≤ k) :
    cliqueAlpha k * (k.choose 2 : ℝ) = (k : ℝ) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by cast_linarith
  rw [cliqueAlpha, show 2 / ((k : ℝ) - 1) * (k.choose 2 : ℝ) =
    (2 * (k.choose 2 : ℝ)) / ((k : ℝ) - 1) by ring, two_mul_choose_two_real]
  field_simp [hk1]

/-- The threshold potential `#(verts A) - cliqueAlpha k * #A`. -/
@[expose] noncomputable def potential (k : ℕ) (A : Finset (Edge n)) : ℝ :=
  ((verts A).card : ℝ) - cliqueAlpha k * (A.card : ℝ)

/-- The empty edge set has potential `0`. -/
@[simp] theorem potential_empty (k : ℕ) : potential k (∅ : Finset (Edge n)) = 0 := by
  simp [potential]

/-- Every edge set spanning at most `k` vertices has nonnegative potential. -/
theorem potential_nonneg_of_card_verts_le {k : ℕ} (hk : 2 ≤ k) {A : Finset (Edge n)}
    (hv : (verts A).card ≤ k) : 0 ≤ potential k A := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  rw [potential, cliqueAlpha]
  have h2 := two_mul_choose_two_real (verts A).card
  rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hk1]
  cast_nlinarith [card_le_card_verts_choose_two A]

/-- An edge set is `Small k` when it spans strictly fewer than `k / 2` vertices. -/
@[expose] def Small (k : ℕ) (A : Finset (Edge n)) : Prop :=
  2 * (verts A).card < k

instance (k : ℕ) (A : Finset (Edge n)) : Decidable (Small k A) :=
  inferInstanceAs (Decidable (2 * (verts A).card < k))

/-- The empty edge set is `Small k` for every `k ≥ 1`. -/
theorem small_empty {k : ℕ} (hk : 1 ≤ k) : Small k (∅ : Finset (Edge n)) := by
  simp only [Small, verts_empty, card_empty, mul_zero]
  omega

/-- `Small k` is downward-closed under subset inclusion. -/
theorem Small.mono {k : ℕ} {A B : Finset (Edge n)} (hAB : A ⊆ B) (hB : Small k B) :
    Small k A :=
  lt_of_le_of_lt (Nat.mul_le_mul_left 2 (card_le_card (verts_mono hAB))) hB

/-- Every singleton edge is `Small k` when `k ≥ 5`. -/
theorem small_singleton_of_five_le {k : ℕ} (hk : 5 ≤ k) (e : Edge n) : Small k {e} := by
  rw [Small, card_verts_singleton]
  omega

/-- Key Rossman potential inequality: if `A` and `B` each span at most `k / 2` vertices and
`A ∪ B` spans at least `k / 2` vertices, then `potential k (A ∪ B) ≥ k² / (4 (k - 1))`. -/
theorem potential_ge_sq_div_of_union {k : ℕ} (hk : 2 ≤ k) {A B : Finset (Edge n)}
    (hA : 2 * (verts A).card ≤ k) (hB : 2 * (verts B).card ≤ k)
    (hAB : k ≤ 2 * (verts (A ∪ B)).card) :
    ((k : ℝ) ^ 2) / (4 * ((k : ℝ) - 1)) ≤ potential k (A ∪ B) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  set a : ℝ := ((verts A).card : ℝ)
  set b : ℝ := ((verts B).card : ℝ)
  set c : ℝ := ((verts A ∩ verts B).card : ℝ)
  set v : ℝ := ((verts (A ∪ B)).card : ℝ)
  have hv_eq : v + c = a + b := by
    have hnat : (verts (A ∪ B)).card + (verts A ∩ verts B).card =
        (verts A).card + (verts B).card := by
      rw [verts_union]
      exact card_union_add_card_inter (verts A) (verts B)
    have hreal : ((verts (A ∪ B)).card : ℝ) + ((verts A ∩ verts B).card : ℝ) =
        ((verts A).card : ℝ) + ((verts B).card : ℝ) := by exact_mod_cast hnat
    exact hreal
  have hedge : 2 * ((A ∪ B).card : ℝ) + c * (c - 1) ≤ a * (a - 1) + b * (b - 1) := by
    have ha2 := two_mul_choose_two_real (verts A).card
    have hb2 := two_mul_choose_two_real (verts B).card
    have hc2 := two_mul_choose_two_real (verts A ∩ verts B).card
    dsimp only [a, b, c]
    cast_linarith [card_union_add_inter_choose_two_le A B]
  have hid : 4 * (v * ((k : ℝ) - v) + 2 * (v - b) * (v - a)) =
      4 * ((k : ℝ) * v - (a ^ 2 + b ^ 2 - c ^ 2)) := by
    have hc : c = a + b - v := by linarith
    rw [hc]
    ring
  have hxy : (2 * v - (k : ℝ)) ^ 2 ≤ (2 * (v - b)) * (2 * (v - a)) := by
    dsimp only [a, b, v]
    cast_nlinarith
  have hcore : (k : ℝ) ^ 2 ≤ 4 * (((k : ℝ) - 1) * v - 2 * ((A ∪ B).card : ℝ)) := by
    nlinarith [sq_nonneg (2 * v - (k : ℝ))]
  rw [potential, cliqueAlpha, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((k : ℝ) - 1))]
  have hsimp : (v - 2 / ((k : ℝ) - 1) * ((A ∪ B).card : ℝ)) * (4 * ((k : ℝ) - 1)) =
      4 * (((k : ℝ) - 1) * v - 2 * ((A ∪ B).card : ℝ)) := by
    field_simp [hk1.ne']
  rw [hsimp]
  exact hcore

/-- Uniform `(k + 1) / 4` lower bound for merging two `Small k` edge sets into a non-`Small k`
edge set. -/
theorem potential_ge_of_small_union {k : ℕ} (hk : 2 ≤ k) {A B : Finset (Edge n)}
    (hA : Small k A) (hB : Small k B) (hAB : ¬ Small k (A ∪ B)) :
    ((k : ℝ) + 1) / 4 ≤ potential k (A ∪ B) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  have hle : ((k : ℝ) + 1) / 4 ≤ ((k : ℝ) ^ 2) / (4 * ((k : ℝ) - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  exact hle.trans (potential_ge_sq_div_of_union hk hA.le hB.le (not_lt.mp hAB))

/-- Boundary case for `k = 3, 4`: a singleton edge that is not `Small k` has potential at least
`(k + 1) / 4`. -/
theorem potential_singleton_ge_of_not_small {k : ℕ} (hk : 3 ≤ k) (e : Edge n)
    (h : ¬ Small k {e}) : ((k : ℝ) + 1) / 4 ≤ potential k {e} := by
  rw [Small, card_verts_singleton, not_lt] at h
  have hk_cases : k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl <;>
    simp only [potential, card_verts_singleton, card_singleton, cliqueAlpha] <;> norm_num

/-- Uniform `(k + 1) / 4` lower bound when a `Small k` intersection `A ∩ E_X` merges with either a
`Small k` intersection `B ∩ E_X` or a singleton edge `{e}` into a non-`Small k` intersection
`(A ∪ B) ∩ E_X`. -/
theorem potential_ge_of_small_union_or_singleton {k : ℕ} (hk : 3 ≤ k)
    {A B E_X : Finset (Edge n)}
    (hA : Small k (A ∩ E_X))
    (hB : Small k (B ∩ E_X) ∨ ∃ e : Edge n, B = {e})
    (hnot : ¬ Small k ((A ∪ B) ∩ E_X)) :
    ((k : ℝ) + 1) / 4 ≤ potential k ((A ∪ B) ∩ E_X) := by
  rcases hB with hBsm | ⟨e, rfl⟩
  · rw [union_inter_distrib_right] at hnot ⊢
    exact potential_ge_of_small_union (by omega) hA hBsm hnot
  · by_cases he : Small k ({e} ∩ E_X)
    · rw [union_inter_distrib_right] at hnot ⊢
      exact potential_ge_of_small_union (by omega) hA he hnot
    · have he_eq : {e} ∩ E_X = {e} := by
        by_cases hm : e ∈ E_X
        · ext u; simp [hm]
        · exfalso
          have hemp : {e} ∩ E_X = ∅ := by ext u; simp [hm]
          exact he (hemp ▸ small_empty (by omega))
      have hA_emp : A ∩ E_X = ∅ := by
        by_contra hne
        have h2 := two_le_card_verts_of_nonempty (ne_empty_iff_nonempty.mp hne)
        have h4 : ¬ 2 * (verts ({e} : Finset (Edge n))).card < k := he_eq ▸ he
        rw [card_verts_singleton] at h4
        have : 2 * (verts (A ∩ E_X)).card < k := hA
        omega
      rw [union_inter_distrib_right, hA_emp, empty_union, he_eq]
      exact potential_singleton_ge_of_not_small hk e (he_eq ▸ he)

/-- Any nonempty `Small k` edge set (possible for `k ≥ 5`) has potential at least `1`. -/
theorem potential_ge_one_of_nonempty_small {k : ℕ} (hk : 3 ≤ k) {A : Finset (Edge n)}
    (hA : A.Nonempty) (hsmall : Small k A) : 1 ≤ potential k A := by
  have hv2 : 2 ≤ (verts A).card := two_le_card_verts_of_nonempty hA
  have hvk : 2 * (verts A).card < k := hsmall
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  have h2 := two_mul_choose_two_real (verts A).card
  set v : ℝ := ((verts A).card : ℝ)
  rw [potential, cliqueAlpha]
  have hmul : (k : ℝ) - 1 ≤ ((k : ℝ) - 1) * v - 2 * (A.card : ℝ) := by
    dsimp only [v]
    cast_nlinarith [card_le_card_verts_choose_two A]
  have hgoal : (v - 2 / ((k : ℝ) - 1) * (A.card : ℝ)) * ((k : ℝ) - 1) =
      ((k : ℝ) - 1) * v - 2 * (A.card : ℝ) := by
    field_simp [hk1.ne']
  exact le_of_mul_le_mul_right (by linarith) hk1

end Cslib.Circuits.Boolean.RossmanClique
