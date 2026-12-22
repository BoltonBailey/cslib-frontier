/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.VertexCover.Matching
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.FinRange

/-!
# Weighted Perfect-Matching Duality and Odd-Cut Certificates

This module formalizes Edmonds' odd-cut linear-programming dual for minimum-weight perfect matching
on complete graphs (`[Edmonds1965]`; `[KorteVygen2018]`, Section 11.3; `[Schrijver2003]`,
Chapter 25), together with the effective-potential parity decomposition used by integer-scaled
primal-dual blossom algorithms and the induced-sublist bridge to `Cslib.Algorithms.Lean.TSP`.

This is an intermediate milestone toward polynomial-time weighted blossom matching and
polynomial-time Christofides `3/2`-approximation for metric TSP (tracked in `#20970`); it proves
weak duality and complementary slackness for odd-cut dual certificates, not the polynomial-time
algorithm itself.

## Model

A perfect matching on `Fin n` is a list `M : List (Fin n × Fin n)` whose endpoints
(`Cslib.Algorithms.Lean.VertexCover.endpoints M`) form a permutation of `List.finRange n`,
matching the representation used in `CslibFrontier.Algorithms.Lean.TSP.PerfectMatching`.

An odd-cut dual `d : OddSetDual n` consists of integer vertex potentials `d.vertexPot : Fin n → ℤ`
and a list `d.oddSets : List (OddSet n)` of odd-cardinality vertex subsets with nonnegative
integer dual weights `B.weight : ℕ`. For an edge `e = (u, v)`, its dual lower bound is

`d.edgeDual (u, v) = y u + y v + ∑_{B ∈ oddSets, e ∈ δ(B)} z_B`,

and the dual objective value is `d.value = ∑_v y v + ∑_B z_B`. Working with `2 * δ` scaled integer
costs keeps all vertex and odd-cut duals integral throughout Edmonds' primal-dual algorithm via
`OddSetDual.edgeDual_eq_effPot_add_sub` and `OddSetDual.even_edgeDual_iff_effPot_parity`.

## Main definitions

* `Cslib.Algorithms.Lean.Matching.crossesCut`: whether an edge has exactly one endpoint in `B`.
* `Cslib.Algorithms.Lean.Matching.insideSet`: whether an edge has both endpoints in `B`.
* `Cslib.Algorithms.Lean.Matching.OddSet`: an odd-cardinality subset of `Fin n` with a nonnegative
  dual weight.
* `Cslib.Algorithms.Lean.Matching.OddSetDual`: vertex potentials and odd-cut dual weights.
* `Cslib.Algorithms.Lean.Matching.OddSetDual.edgeDual`: dual lower bound on an edge.
* `Cslib.Algorithms.Lean.Matching.OddSetDual.effPot`: effective potential `y v + ∑_{B ∋ v} z_B`.
* `Cslib.Algorithms.Lean.Matching.OddSetDual.value`: dual objective value `∑_v y v + ∑_B z_B`.
* `Cslib.Algorithms.Lean.Matching.OddSetDual.IsFeasible`: dual feasibility on all distinct pairs.
* `Cslib.Algorithms.Lean.Matching.matchingCostInt`: total integer cost of an edge list.
* `Cslib.Algorithms.Lean.Matching.inducedCost`, `Cslib.Algorithms.Lean.Matching.liftEdges`:
  pullback of a cost function and pushforward of a matching along a vertex list `O`.

## Main results

* `card_eq_two_mul_inside_add_cut`, `one_le_countP_crossesCut`, `countP_crossesCut_eq_one_iff`:
  every perfect matching crosses every odd cut an odd number of times (at least once), and crosses
  it once iff the matching is full inside the odd set.
* `OddSetDual.edgeDual_eq_effPot_add_sub`, `OddSetDual.even_edgeDual_iff_effPot_parity`:
  effective-potential identity and mod-2 parity characterization of `edgeDual`.
* `OddSetDual.value_le_matchingCostInt`: **weak duality** for odd-cut duals.
* `OddSetDual.value_eq_matchingCostInt_iff`: **complementary slackness**.
* `OddSetDual.matchingCostInt_le_of_complementarySlackness`, `OddSetDual.sum_le_of_scaledDual`:
  optimality of a perfect matching certified by a tight feasible (or `2 * δ`-scaled) odd-cut dual.
* `endpoints_liftEdges_perm`, `exists_finMatching_of_perm`, `sum_liftEdges_le`:
  lifting optimality on `Fin O.length` to any duplicate-free vertex list `O`.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Section 11.3.
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003],
  Chapter 25.
-/

public section

namespace Cslib.Algorithms.Lean.Matching

open Cslib.Algorithms.Lean.VertexCover

/-! ### Cut and interior-edge predicates -/

section CutCounting

variable {α : Type*} [DecidableEq α]

/-- Whether an edge `e = (u, v)` crosses the cut `δ(B)` (has exactly one endpoint in `B`). -/
@[expose] def crossesCut (B : Finset α) (e : α × α) : Bool :=
  (decide (e.1 ∈ B)) != (decide (e.2 ∈ B))

/-- Whether an edge `e = (u, v)` has both endpoints inside `B`. -/
@[expose] def insideSet (B : Finset α) (e : α × α) : Bool :=
  (decide (e.1 ∈ B)) && (decide (e.2 ∈ B))

theorem crossesCut_swap (B : Finset α) (u v : α) :
    crossesCut B (v, u) = crossesCut B (u, v) := by
  simp only [crossesCut]
  by_cases hu : u ∈ B <;> by_cases hv : v ∈ B <;> simp [hu, hv]

theorem insideSet_swap (B : Finset α) (u v : α) :
    insideSet B (v, u) = insideSet B (u, v) := by
  simp only [insideSet]
  by_cases hu : u ∈ B <;> by_cases hv : v ∈ B <;> simp [hu, hv]

theorem crossesCut_eq_true_iff (B : Finset α) (e : α × α) :
    crossesCut B e = true ↔ (e.1 ∈ B ∧ e.2 ∉ B) ∨ (e.1 ∉ B ∧ e.2 ∈ B) := by
  simp only [crossesCut]
  by_cases h1 : e.1 ∈ B <;> by_cases h2 : e.2 ∈ B <;> simp [h1, h2]

theorem insideSet_eq_true_iff (B : Finset α) (e : α × α) :
    insideSet B e = true ↔ e.1 ∈ B ∧ e.2 ∈ B := by
  simp [insideSet]

/-- Counting occurrences in `B` among the endpoints of `M` splits into twice the interior edges
plus the cut edges. -/
theorem countP_endpoints_eq_two_mul_inside_add_cut (B : Finset α) (M : List (α × α)) :
    (endpoints M).countP (fun v => decide (v ∈ B)) =
      2 * M.countP (insideSet B) + M.countP (crossesCut B) := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    simp only [endpoints, List.countP_cons, ih, insideSet, crossesCut]
    by_cases h1 : e.1 ∈ B <;> by_cases h2 : e.2 ∈ B <;> simp [h1, h2] <;> omega

omit [DecidableEq α] in
/-- Every edge of a matching whose endpoints are duplicate-free has distinct endpoints. -/
theorem ne_of_mem_of_nodup_endpoints {M : List (α × α)} (hnd : (endpoints M).Nodup)
    {e : α × α} (he : e ∈ M) : e.1 ≠ e.2 := by
  induction M with
  | nil => cases he
  | cons f M ih =>
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases List.mem_cons.mp he with rfl | he
    · exact hnd.1.1
    · exact ih hnd.2.2 he

variable {n : ℕ}

private theorem countP_finRange_mem (B : Finset (Fin n)) :
    (List.finRange n).countP (fun v => decide (v ∈ B)) = B.card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext v
  simp

/-- Exact vertex-incidence identity for a perfect matching `M` on `Fin n` and any vertex set `B`:
`|B| = 2 · |M ∩ E(B)| + |M ∩ δ(B)|`. -/
theorem card_eq_two_mul_inside_add_cut {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) (B : Finset (Fin n)) :
    B.card = 2 * M.countP (insideSet B) + M.countP (crossesCut B) := by
  rw [← countP_finRange_mem, ← hM.countP_eq, countP_endpoints_eq_two_mul_inside_add_cut]

/-- Every perfect matching on `Fin n` crosses an odd vertex set an odd number of times. -/
theorem odd_countP_crossesCut {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) {B : Finset (Fin n)} (hodd : Odd B.card) :
    Odd (M.countP (crossesCut B)) := by
  have h := card_eq_two_mul_inside_add_cut hM B
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k - M.countP (insideSet B), by omega⟩

/-- Every perfect matching on `Fin n` crosses every odd cut at least once. -/
theorem one_le_countP_crossesCut {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) {B : Finset (Fin n)} (hodd : Odd B.card) :
    1 ≤ M.countP (crossesCut B) := by
  obtain ⟨k, hk⟩ := odd_countP_crossesCut hM hodd
  omega

/-- A perfect matching crosses an odd set `B` exactly once iff it is full inside `B`
(`2 · |M ∩ E(B)| + 1 = |B|`). -/
theorem countP_crossesCut_eq_one_iff {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) (B : Finset (Fin n)) :
    M.countP (crossesCut B) = 1 ↔ 2 * M.countP (insideSet B) + 1 = B.card := by
  have h := card_eq_two_mul_inside_add_cut hM B
  omega

end CutCounting

/-! ### Odd-cut duals, weak duality and complementary slackness -/

section OddSetDuals

/-- A weighted odd vertex subset for Edmonds' odd-cut matching dual. -/
structure OddSet (n : ℕ) where
  /-- Vertices contained in the odd set. -/
  verts : Finset (Fin n)
  /-- Nonnegative dual weight assigned to the odd cut `δ(verts)`. -/
  weight : ℕ
  /-- The vertex set has odd cardinality. -/
  odd_card : Odd verts.card
  deriving DecidableEq

/-- An odd-cut dual solution for minimum-weight perfect matching on `Fin n`, consisting of
integer vertex potentials and a list of weighted odd cuts. -/
structure OddSetDual (n : ℕ) where
  /-- Integer vertex potentials. -/
  vertexPot : Fin n → ℤ
  /-- Odd-cardinality cuts with nonnegative integer dual weights. -/
  oddSets : List (OddSet n)

variable {n : ℕ}

/-- Total integer cost of an edge list `M` under cost function `c`. -/
@[expose] def matchingCostInt {α : Type*} (c : α → α → ℤ) (M : List (α × α)) : ℤ :=
  (M.map fun e => c e.1 e.2).sum

namespace OddSetDual

/-- Dual lower bound on edge `e = (u, v)`:
`y u + y v + ∑_{B ∈ oddSets, e ∈ δ(B)} z_B`. -/
@[expose] def edgeDual (d : OddSetDual n) (e : Fin n × Fin n) : ℤ :=
  d.vertexPot e.1 + d.vertexPot e.2 +
    ((d.oddSets.filter fun B => crossesCut B.verts e).map fun B => (B.weight : ℤ)).sum

/-- Effective potential of a vertex `v`: `y v + ∑_{B ∈ oddSets, v ∈ B} z_B`. -/
@[expose] def effPot (d : OddSetDual n) (v : Fin n) : ℤ :=
  d.vertexPot v +
    ((d.oddSets.filter fun B => decide (v ∈ B.verts)).map fun B => (B.weight : ℤ)).sum

/-- Objective value of an odd-cut dual: `∑_v y v + ∑_B z_B`. -/
@[expose] def value (d : OddSetDual n) : ℤ :=
  (∑ v : Fin n, d.vertexPot v) + (d.oddSets.map fun B => (B.weight : ℤ)).sum

/-- `d` is dual-feasible for `c` when `d.edgeDual (u, v) ≤ c u v` for every pair of distinct
vertices `u ≠ v`. -/
def IsFeasible (d : OddSetDual n) (c : Fin n → Fin n → ℤ) : Prop :=
  ∀ u v : Fin n, u ≠ v → d.edgeDual (u, v) ≤ c u v

theorem edgeDual_swap (d : OddSetDual n) (u v : Fin n) :
    d.edgeDual (v, u) = d.edgeDual (u, v) := by
  simp only [edgeDual, crossesCut_swap]
  omega

/-- The odd-cut sum on `(u, v)` equals the sum of membership contributions at `u` and `v` minus
twice the odd sets containing both `u` and `v`. -/
private theorem sum_filter_crossesCut_eq (Bs : List (OddSet n)) (u v : Fin n) :
    ((Bs.filter fun B => crossesCut B.verts (u, v)).map fun B => (B.weight : ℤ)).sum =
      ((Bs.filter fun B => decide (u ∈ B.verts)).map fun B => (B.weight : ℤ)).sum +
        ((Bs.filter fun B => decide (v ∈ B.verts)).map fun B => (B.weight : ℤ)).sum -
        2 * ((Bs.filter fun B => insideSet B.verts (u, v)).map fun B => (B.weight : ℤ)).sum := by
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.filter_cons]
    by_cases hu : u ∈ B.verts <;> by_cases hv : v ∈ B.verts
    · have hc : crossesCut B.verts (u, v) = false := by simp [crossesCut, hu, hv]
      have hi : insideSet B.verts (u, v) = true := by simp [insideSet, hu, hv]
      simp only [hc, hi, hu, hv, decide_true, ↓reduceIte, Bool.false_eq_true, List.map_cons,
        List.sum_cons]
      omega
    · have hc : crossesCut B.verts (u, v) = true := by simp [crossesCut, hu, hv]
      have hi : insideSet B.verts (u, v) = false := by simp [insideSet, hu, hv]
      simp only [hc, hi, hu, hv, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        List.map_cons, List.sum_cons]
      omega
    · have hc : crossesCut B.verts (u, v) = true := by simp [crossesCut, hu, hv]
      have hi : insideSet B.verts (u, v) = false := by simp [insideSet, hu, hv]
      simp only [hc, hi, hu, hv, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        List.map_cons, List.sum_cons]
      omega
    · have hc : crossesCut B.verts (u, v) = false := by simp [crossesCut, hu, hv]
      have hi : insideSet B.verts (u, v) = false := by simp [insideSet, hu, hv]
      simp only [hc, hi, hu, hv, decide_false, ↓reduceIte, Bool.false_eq_true]
      exact ih

/-- **Effective-potential decomposition**:
`edgeDual d (u, v) = effPot d u + effPot d v - 2 · ∑_{B ∋ u, v} z_B`. -/
theorem edgeDual_eq_effPot_add_sub (d : OddSetDual n) (u v : Fin n) :
    d.edgeDual (u, v) =
      d.effPot u + d.effPot v -
        2 * ((d.oddSets.filter fun B => insideSet B.verts (u, v)).map
          fun B => (B.weight : ℤ)).sum := by
  simp only [edgeDual, effPot, sum_filter_crossesCut_eq]
  omega

/-- **Parity characterization**: `edgeDual d (u, v)` is even iff `effPot d u` and `effPot d v` have
the same parity, regardless of the parities of `z_B`. -/
theorem even_edgeDual_iff_effPot_parity (d : OddSetDual n) (u v : Fin n) :
    Even (d.edgeDual (u, v)) ↔ (Even (d.effPot u) ↔ Even (d.effPot v)) := by
  rw [edgeDual_eq_effPot_add_sub]
  simp only [Int.even_iff]
  omega

private theorem sum_map_vertexPot_eq (y : Fin n → ℤ) (M : List (Fin n × Fin n)) :
    (M.map fun e => y e.1 + y e.2).sum = ((endpoints M).map y).sum := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    simp only [endpoints, List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_map_finRange_eq_sum (f : Fin n → ℤ) :
    ((List.finRange n).map f).sum = ∑ v : Fin n, f v := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]

private theorem sum_filter_map_cut_swap (Bs : List (OddSet n)) (M : List (Fin n × Fin n)) :
    (M.map fun e =>
        ((Bs.filter fun B => crossesCut B.verts e).map fun B => (B.weight : ℤ)).sum).sum =
      (Bs.map fun B => (M.countP (crossesCut B.verts) : ℤ) * (B.weight : ℤ)).sum := by
  induction M with
  | nil => simp
  | cons e M ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    clear ih
    induction Bs with
    | nil => simp
    | cons B Bs ihBs =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases h : crossesCut B.verts e
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]
        have hhead : ((M.countP (crossesCut B.verts) + 1 : ℕ) : ℤ) * (B.weight : ℤ) =
            (M.countP (crossesCut B.verts) : ℤ) * (B.weight : ℤ) + (B.weight : ℤ) := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        omega

/-- Expanding the sum of `edgeDual` over any perfect matching `M` on `Fin n`. -/
theorem sum_edgeDual_eq (d : OddSetDual n) {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) :
    (M.map d.edgeDual).sum =
      (∑ v : Fin n, d.vertexPot v) +
        (d.oddSets.map fun B => (M.countP (crossesCut B.verts) : ℤ) * (B.weight : ℤ)).sum := by
  have hsplit : (M.map d.edgeDual).sum =
      (M.map fun e => d.vertexPot e.1 + d.vertexPot e.2).sum +
        (M.map fun e =>
          ((d.oddSets.filter fun B => crossesCut B.verts e).map
            fun B => (B.weight : ℤ)).sum).sum := by
    clear hM
    induction M with
    | nil => rfl
    | cons e M ih =>
      simp only [List.map_cons, List.sum_cons, edgeDual, ih]
      omega
  rw [hsplit, sum_map_vertexPot_eq, (hM.map d.vertexPot).sum_eq, sum_map_finRange_eq_sum,
    sum_filter_map_cut_swap]

private theorem sum_oddSets_le_cut_sum (Bs : List (OddSet n)) {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) :
    (Bs.map fun B => (B.weight : ℤ)).sum ≤
      (Bs.map fun B => (M.countP (crossesCut B.verts) : ℤ) * (B.weight : ℤ)).sum := by
  induction Bs with
  | nil => exact le_rfl
  | cons B Bs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hle : (B.weight : ℤ) ≤ (M.countP (crossesCut B.verts) : ℤ) * (B.weight : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left B.weight (one_le_countP_crossesCut hM B.odd_card)
    omega

private theorem sum_oddSets_eq_cut_sum_iff (Bs : List (OddSet n)) {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) :
    (Bs.map fun B => (B.weight : ℤ)).sum =
        (Bs.map fun B => (M.countP (crossesCut B.verts) : ℤ) * (B.weight : ℤ)).sum ↔
      ∀ B ∈ Bs, 0 < B.weight → M.countP (crossesCut B.verts) = 1 := by
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    have h1 : 1 ≤ M.countP (crossesCut B.verts) := one_le_countP_crossesCut hM B.odd_card
    have hhead : (B.weight : ℤ) ≤ (M.countP (crossesCut B.verts) : ℤ) * (B.weight : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left B.weight h1
    have htail := sum_oddSets_le_cut_sum Bs hM
    constructor
    · intro heq
      have hhead_eq : (B.weight : ℤ) = (M.countP (crossesCut B.verts) : ℤ) * (B.weight : ℤ) := by
        omega
      have htail_eq : (Bs.map fun B => (B.weight : ℤ)).sum =
          (Bs.map fun B => (M.countP (crossesCut B.verts) : ℤ) * (B.weight : ℤ)).sum := by
        omega
      refine ⟨fun hw => ?_, ih.mp htail_eq⟩
      have hnat : B.weight = M.countP (crossesCut B.verts) * B.weight := by
        exact_mod_cast hhead_eq
      have hmul : 1 * B.weight = M.countP (crossesCut B.verts) * B.weight := by
        simpa only [one_mul] using hnat
      exact (Nat.eq_of_mul_eq_mul_right hw hmul).symm
    · rintro ⟨hB, hBs⟩
      have htail_eq := ih.mpr hBs
      by_cases hw : 0 < B.weight
      · rw [hB hw]; simp [htail_eq]
      · have hw0 : B.weight = 0 := Nat.eq_zero_of_not_pos hw
        simp [hw0, htail_eq]

private theorem sum_map_le_of_forall_le {α : Type*} {l : List α} {f g : α → ℤ}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hl := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

private theorem sum_map_eq_iff_of_forall_le {α : Type*} {l : List α} {f g : α → ℤ}
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum = (l.map g).sum ↔ ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    have hx := h x List.mem_cons_self
    have hl_all : ∀ y ∈ l, f y ≤ g y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hl := sum_map_le_of_forall_le hl_all
    constructor
    · intro heq
      exact ⟨by omega, (ih hl_all).mp (by omega)⟩
    · rintro ⟨hxe, hle⟩
      rw [hxe, (ih hl_all).mpr hle]

/-- **Weak duality** for Edmonds' odd-cut matching dual (`[KorteVygen2018]`, Section 11.3):
any feasible odd-cut dual has objective value at most the cost of any perfect matching. -/
theorem value_le_matchingCostInt {d : OddSetDual n} {c : Fin n → Fin n → ℤ}
    (hfeas : d.IsFeasible c) {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) :
    d.value ≤ matchingCostInt c M := by
  have hnd : (endpoints M).Nodup := hM.nodup_iff.mpr (List.nodup_finRange n)
  have h1 : d.value ≤ (M.map d.edgeDual).sum := by
    rw [value, sum_edgeDual_eq d hM]
    have := sum_oddSets_le_cut_sum d.oddSets hM
    omega
  have h2 : (M.map d.edgeDual).sum ≤ matchingCostInt c M :=
    sum_map_le_of_forall_le fun e he => hfeas e.1 e.2 (ne_of_mem_of_nodup_endpoints hnd he)
  exact h1.trans h2

/-- **Complementary slackness**: a feasible odd-cut dual achieves equality with a perfect matching
`M` iff every edge of `M` is tight and every odd set with positive dual weight is crossed by `M`
exactly once. -/
theorem value_eq_matchingCostInt_iff {d : OddSetDual n} {c : Fin n → Fin n → ℤ}
    (hfeas : d.IsFeasible c) {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) :
    d.value = matchingCostInt c M ↔
      (∀ e ∈ M, d.edgeDual e = c e.1 e.2) ∧
        ∀ B ∈ d.oddSets, 0 < B.weight → M.countP (crossesCut B.verts) = 1 := by
  have hnd : (endpoints M).Nodup := hM.nodup_iff.mpr (List.nodup_finRange n)
  have hedge_le : ∀ e ∈ M, d.edgeDual e ≤ c e.1 e.2 :=
    fun e he => hfeas e.1 e.2 (ne_of_mem_of_nodup_endpoints hnd he)
  have h1 : d.value ≤ (M.map d.edgeDual).sum := by
    rw [value, sum_edgeDual_eq d hM]
    have := sum_oddSets_le_cut_sum d.oddSets hM
    omega
  have h2 : (M.map d.edgeDual).sum ≤ matchingCostInt c M := sum_map_le_of_forall_le hedge_le
  constructor
  · intro heq
    have heq1 : d.value = (M.map d.edgeDual).sum := by omega
    have heq2 : (M.map d.edgeDual).sum = matchingCostInt c M := by omega
    rw [value, sum_edgeDual_eq d hM] at heq1
    refine ⟨(sum_map_eq_iff_of_forall_le hedge_le).mp heq2,
      (sum_oddSets_eq_cut_sum_iff d.oddSets hM).mp (by omega)⟩
  · rintro ⟨htight, hfull⟩
    have heq2 := (sum_map_eq_iff_of_forall_le hedge_le).mpr htight
    have heq1 := (sum_oddSets_eq_cut_sum_iff d.oddSets hM).mpr hfull
    rw [value, sum_edgeDual_eq d hM] at *
    unfold matchingCostInt at *
    omega

/-- **Optimality certificate**: a perfect matching `M` satisfying complementary slackness with a
feasible odd-cut dual `d` has minimum cost over all perfect matchings on `Fin n`. -/
theorem matchingCostInt_le_of_complementarySlackness {d : OddSetDual n} {c : Fin n → Fin n → ℤ}
    (hfeas : d.IsFeasible c) {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n))
    (htight : ∀ e ∈ M, d.edgeDual e = c e.1 e.2)
    (hfull : ∀ B ∈ d.oddSets, 0 < B.weight → M.countP (crossesCut B.verts) = 1)
    {M' : List (Fin n × Fin n)} (hM' : (endpoints M').Perm (List.finRange n)) :
    matchingCostInt c M ≤ matchingCostInt c M' := by
  rw [← (value_eq_matchingCostInt_iff hfeas hM).mpr ⟨htight, hfull⟩]
  exact value_le_matchingCostInt hfeas hM'

private theorem matchingCostInt_two_mul_nat (δ : Fin n → Fin n → ℕ) (M : List (Fin n × Fin n)) :
    matchingCostInt (fun u v => 2 * (δ u v : ℤ)) M =
      2 * ((M.map fun e => δ e.1 e.2).sum : ℤ) := by
  induction M with
  | nil => simp [matchingCostInt]
  | cons e M ih =>
    simp only [matchingCostInt, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    omega

/-- **2×-scaled optimality certificate** for natural-number costs `δ`: a tight feasible odd-cut
dual for the doubled integer cost `2 * δ` certifies that `M` has minimum `δ`-weight over all
perfect matchings on `Fin n`. -/
theorem sum_le_of_scaledDual {δ : Fin n → Fin n → ℕ} {d : OddSetDual n}
    (hfeas : d.IsFeasible fun u v => 2 * (δ u v : ℤ)) {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n))
    (htight : ∀ e ∈ M, d.edgeDual e = 2 * (δ e.1 e.2 : ℤ))
    (hfull : ∀ B ∈ d.oddSets, 0 < B.weight → M.countP (crossesCut B.verts) = 1)
    {M' : List (Fin n × Fin n)} (hM' : (endpoints M').Perm (List.finRange n)) :
    (M.map fun e => δ e.1 e.2).sum ≤ (M'.map fun e => δ e.1 e.2).sum := by
  have hle := matchingCostInt_le_of_complementarySlackness hfeas hM htight hfull hM'
  rw [matchingCostInt_two_mul_nat, matchingCostInt_two_mul_nat] at hle
  omega

end OddSetDual

end OddSetDuals

/-! ### Induced-sublist bridge to `Cslib.Algorithms.Lean.TSP` -/

section SublistBridge

variable {α : Type*}

/-- Cost function induced on `Fin O.length` by indexing into a vertex list `O`. -/
@[expose] def inducedCost (O : List α) (δ : α → α → ℕ) (i j : Fin O.length) : ℕ :=
  δ O[i] O[j]

/-- Push a matching on `Fin O.length` forward to edges over `α` by indexing into `O`. -/
@[expose] def liftEdges (O : List α) (M : List (Fin O.length × Fin O.length)) : List (α × α) :=
  M.map fun e => (O[e.1], O[e.2])

theorem endpoints_liftEdges (O : List α) (M : List (Fin O.length × Fin O.length)) :
    endpoints (liftEdges O M) = (endpoints M).map fun i => O[i] := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    simp only [liftEdges, List.map_cons, endpoints]
    rw [← liftEdges, ih]

/-- Pushing forward a perfect matching on `Fin O.length` produces a perfect matching on `O`. -/
theorem endpoints_liftEdges_perm {O : List α} {M : List (Fin O.length × Fin O.length)}
    (hM : (endpoints M).Perm (List.finRange O.length)) :
    (endpoints (liftEdges O M)).Perm O := by
  rw [endpoints_liftEdges]
  have hofFn : ((List.finRange O.length).map fun i => O[i]) = O := by
    rw [List.ext_getElem_iff]
    simp
  exact (hM.map fun i => O[i]).trans (List.Perm.of_eq hofFn)

/-- Pushing forward a matching preserves total edge weight under `inducedCost`. -/
theorem sum_liftEdges (O : List α) (δ : α → α → ℕ)
    (M : List (Fin O.length × Fin O.length)) :
    ((liftEdges O M).map fun e => δ e.1 e.2).sum =
      (M.map fun e => inducedCost O δ e.1 e.2).sum := by
  simp only [liftEdges, List.map_map, Function.comp_def, inducedCost]

/-- Every perfect matching on a duplicate-free list `O` pulls back to a perfect matching on
`Fin O.length` with the same `inducedCost` weight. -/
theorem exists_finMatching_of_perm {O : List α} (hnd : O.Nodup)
    (δ : α → α → ℕ) {M : List (α × α)} (hM : (endpoints M).Perm O) :
    ∃ M₀ : List (Fin O.length × Fin O.length),
      (endpoints M₀).Perm (List.finRange O.length) ∧
      (M₀.map fun e => inducedCost O δ e.1 e.2).sum = (M.map fun e => δ e.1 e.2).sum := by
  classical
  have hsub : ∀ v ∈ endpoints M, v ∈ O := fun v hv => hM.subset hv
  have hattach : ∀ (L : List (α × α)), (∀ v ∈ endpoints L, v ∈ O) →
      ∃ L₀ : List (Fin O.length × Fin O.length), liftEdges O L₀ = L := by
    intro L
    induction L with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons e L ih =>
      intro hL
      have h1 : e.1 ∈ O := hL e.1 (by simp [endpoints])
      have h2 : e.2 ∈ O := hL e.2 (by simp [endpoints])
      have h1' : O.idxOf e.1 < O.length := List.idxOf_lt_length_iff.mpr h1
      have h2' : O.idxOf e.2 < O.length := List.idxOf_lt_length_iff.mpr h2
      obtain ⟨L₀, hL₀⟩ := ih fun v hv => hL v (by simp [endpoints, hv])
      refine ⟨(⟨O.idxOf e.1, h1'⟩, ⟨O.idxOf e.2, h2'⟩) :: L₀, ?_⟩
      change (O[O.idxOf e.1], O[O.idxOf e.2]) :: liftEdges O L₀ = e :: L
      rw [List.getElem_idxOf, List.getElem_idxOf, hL₀]
  obtain ⟨M₀, hM₀⟩ := hattach M hsub
  have hmap_perm : ((endpoints M₀).map fun i => O[i]).Perm
      ((List.finRange O.length).map fun i => O[i]) := by
    have hofFn : ((List.finRange O.length).map fun i => O[i]) = O := by
      rw [List.ext_getElem_iff]; simp
    rw [← endpoints_liftEdges, hM₀, hofFn]
    exact hM
  have hinj : Function.Injective (fun i : Fin O.length => O[i]) := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  have hperm₀ : (endpoints M₀).Perm (List.finRange O.length) := by
    rw [List.perm_iff_count]
    intro i
    have hc := hmap_perm.count_eq O[i]
    rw [List.count_map_of_injective _ _ hinj, List.count_map_of_injective _ _ hinj] at hc
    exact hc
  refine ⟨M₀, hperm₀, ?_⟩
  rw [← sum_liftEdges, hM₀]

/-- **Optimality transfer**: if `M` minimizes `inducedCost O δ` among perfect matchings on
`Fin O.length` and `O` is duplicate-free, then `liftEdges O M` minimizes `δ` among all perfect
matchings on `O`. -/
theorem sum_liftEdges_le {O : List α} (hnd : O.Nodup) {δ : α → α → ℕ}
    {M : List (Fin O.length × Fin O.length)}
    (hmin : ∀ M' : List (Fin O.length × Fin O.length),
      (endpoints M').Perm (List.finRange O.length) →
      (M.map fun e => inducedCost O δ e.1 e.2).sum ≤
        (M'.map fun e => inducedCost O δ e.1 e.2).sum)
    {M' : List (α × α)} (hM' : (endpoints M').Perm O) :
    ((liftEdges O M).map fun e => δ e.1 e.2).sum ≤ (M'.map fun e => δ e.1 e.2).sum := by
  obtain ⟨M₀, hM₀, hsum⟩ := exists_finMatching_of_perm hnd δ hM'
  rw [sum_liftEdges, ← hsum]
  exact hmin M₀ hM₀

end SublistBridge

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

/-- Witness 1 (`K_4`): vertex potentials alone certify optimality of `[(0, 1), (2, 3)]`. -/
private example :
    let δ : Fin 4 → Fin 4 → ℕ := fun i j =>
      if (i.val + j.val = 1) ∨ (i.val + j.val = 5) then 1 else 3
    let M : List (Fin 4 × Fin 4) := [(0, 1), (2, 3)]
    ∀ M' : List (Fin 4 × Fin 4), (endpoints M').Perm (List.finRange 4) →
      (M.map fun e => δ e.1 e.2).sum ≤ (M'.map fun e => δ e.1 e.2).sum := by
  intro δ M M' hM'
  let d : OddSetDual 4 := ⟨fun _ => 1, []⟩
  refine OddSetDual.sum_le_of_scaledDual (d := d) ?_ ?_ ?_ ?_ hM'
  · change ∀ u v : Fin 4, u ≠ v → d.edgeDual (u, v) ≤ 2 * (δ u v : ℤ)
    decide
  · decide
  · intro e he
    simp only [M, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  · intro B hB; cases hB

/-- Witness 2 (`K_6` two-triangle blossom): vertices `{0, 1, 2}` and `{3, 4, 5}` form weight-1
triangles joined by a bridge `(2, 3)` of weight `2` (all other cross edges weight `4`). Any pure
vertex-potential dual on `2 * δ` has value at most `6 < 8`, while adding the odd cut `{0, 1, 2}`
of weight `2` achieves `8 = 2 * 4` and certifies optimality of `[(0, 1), (2, 3), (4, 5)]`. -/
private example :
    let δ : Fin 6 → Fin 6 → ℕ := fun i j =>
      if i = j then 0
      else if (i.val < 3 ∧ j.val < 3) ∨ (3 ≤ i.val ∧ 3 ≤ j.val) then 1
      else if (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 2
      else 4
    let M : List (Fin 6 × Fin 6) := [(0, 1), (2, 3), (4, 5)]
    (∀ y : Fin 6 → ℤ,
      (OddSetDual.mk y []).IsFeasible (fun u v => 2 * (δ u v : ℤ)) →
      (OddSetDual.mk y []).value ≤ 6) ∧
    (∀ M' : List (Fin 6 × Fin 6), (endpoints M').Perm (List.finRange 6) →
      (M.map fun e => δ e.1 e.2).sum ≤ (M'.map fun e => δ e.1 e.2).sum) := by
  intro δ M
  constructor
  · intro y hfeas
    have h01 : y 0 + y 1 + 0 ≤ 2 := hfeas 0 1 (by decide)
    have h12 : y 1 + y 2 + 0 ≤ 2 := hfeas 1 2 (by decide)
    have h02 : y 0 + y 2 + 0 ≤ 2 := hfeas 0 2 (by decide)
    have h34 : y 3 + y 4 + 0 ≤ 2 := hfeas 3 4 (by decide)
    have h45 : y 4 + y 5 + 0 ≤ 2 := hfeas 4 5 (by decide)
    have h35 : y 3 + y 5 + 0 ≤ 2 := hfeas 3 5 (by decide)
    rw [OddSetDual.value, ← OddSetDual.sum_map_finRange_eq_sum]
    change y 0 + (y 1 + (y 2 + (y 3 + (y 4 + (y 5 + 0))))) + 0 ≤ 6
    omega
  · intro M' hM'
    let B : OddSet 6 := ⟨{0, 1, 2}, 2, by decide⟩
    let d : OddSetDual 6 := ⟨fun _ => 1, [B]⟩
    refine OddSetDual.sum_le_of_scaledDual (d := d) ?_ ?_ ?_ ?_ hM'
    · change ∀ u v : Fin 6, u ≠ v → d.edgeDual (u, v) ≤ 2 * (δ u v : ℤ)
      decide
    · decide
    · intro e he
      simp only [M, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> decide
    · intro C hC _
      simp only [d, List.mem_singleton] at hC
      subst hC
      decide

end Witnesses

end Cslib.Algorithms.Lean.Matching
