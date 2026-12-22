/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.VertexCover.Matching
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.List.Perm
import CslibFrontier.Foundations.Data.List.SumBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.FinRange

/-!
# Weighted Perfect-Matching Duality and Odd-Cut Certificates

This module formalizes Edmonds' odd-cut linear-programming dual for minimum-weight perfect matching
on complete graphs ([Edmonds1965]; [KorteVygen2018], Section 11.2; [Schrijver2003], Chapter 25),
together with the effective-potential parity decomposition used by integer-scaled primal-dual
blossom algorithms and the induced-sublist bridge to `Cslib.Algorithms.Lean.TSP`.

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
  lifting optimality on `Fin O.length` to any vertex list `O`.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Section 11.2.
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003],
  Chapter 25.
-/

public section

namespace Cslib.Algorithms.Lean.Matching

open Cslib.Algorithms.Lean.VertexCover

/-! ### Cut and interior-edge predicates -/

section CutCounting

variable {α : Type*} [DecidableEq α]

/-- Whether an edge `e = (u, v)` has both endpoints inside `B`. -/
@[expose] def insideSet (B : Finset α) (e : α × α) : Bool :=
  (decide (e.1 ∈ B)) && (decide (e.2 ∈ B))

theorem insideSet_swap (B : Finset α) (u v : α) :
    insideSet B (v, u) = insideSet B (u, v) := by
  simp only [insideSet]
  by_cases hu : u ∈ B <;> by_cases hv : v ∈ B <;> simp [hu, hv]

theorem insideSet_eq_true_iff (B : Finset α) (e : α × α) :
    insideSet B e = true ↔ e.1 ∈ B ∧ e.2 ∈ B := by
  simp [insideSet]

/-- Counting occurrences in `B` among the endpoints of `M` splits into twice the interior edges
plus the cut edges. -/
private theorem countP_endpoints_eq_two_mul_inside_add_cut (B : Finset α) (M : List (α × α)) :
    (endpoints M).countP (fun v => decide (v ∈ B)) =
      2 * M.countP (insideSet B) + M.countP (fun e => SimpleGraph.crossesCut B s(e.1, e.2)) := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    simp only [endpoints, List.countP_cons, ih, insideSet, SimpleGraph.crossesCut, Sym2.lift_mk]
    by_cases h1 : e.1 ∈ B <;> by_cases h2 : e.2 ∈ B <;> simp [h1, h2] <;> omega

omit [DecidableEq α] in
/-- Every edge of a matching whose endpoints are duplicate-free has distinct endpoints. -/
private theorem ne_of_mem_of_nodup_endpoints {M : List (α × α)} (hnd : (endpoints M).Nodup)
    {e : α × α} (he : e ∈ M) : e.1 ≠ e.2 := by
  induction M with
  | nil => cases he
  | cons f M ih =>
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases List.mem_cons.mp he with rfl | he
    · exact hnd.1.1
    · exact ih hnd.2.2 he

variable {n : ℕ}

/-- Exact vertex-incidence identity for a perfect matching `M` on `Fin n` and any vertex set `B`:
`|B| = 2 · |M ∩ E(B)| + |M ∩ δ(B)|`. -/
theorem card_eq_two_mul_inside_add_cut {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) (B : Finset (Fin n)) :
    B.card = 2 * M.countP (insideSet B) +
      M.countP (fun e => SimpleGraph.crossesCut B s(e.1, e.2)) := by
  have hcard : (List.finRange n).countP (fun v => decide (v ∈ B)) = B.card := by
    rw [List.countP_eq_length_filter]
    exact ((List.nodup_finRange n).filter _).length_eq_card_of_mem_iff fun v => by simp
  rw [← hcard, ← hM.countP_eq, countP_endpoints_eq_two_mul_inside_add_cut]

/-- Every perfect matching on `Fin n` crosses an odd vertex set an odd number of times. -/
theorem odd_countP_crossesCut {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) {B : Finset (Fin n)} (hodd : Odd B.card) :
    Odd (M.countP (fun e => SimpleGraph.crossesCut B s(e.1, e.2))) := by
  have h := card_eq_two_mul_inside_add_cut hM B
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k - M.countP (insideSet B), by omega⟩

/-- Every perfect matching on `Fin n` crosses every odd cut at least once. -/
theorem one_le_countP_crossesCut {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) {B : Finset (Fin n)} (hodd : Odd B.card) :
    1 ≤ M.countP (fun e => SimpleGraph.crossesCut B s(e.1, e.2)) := by
  obtain ⟨k, hk⟩ := odd_countP_crossesCut hM hodd
  omega

/-- A perfect matching crosses an odd set `B` exactly once iff it is full inside `B`
(`2 · |M ∩ E(B)| + 1 = |B|`). -/
theorem countP_crossesCut_eq_one_iff {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) (B : Finset (Fin n)) :
    M.countP (fun e => SimpleGraph.crossesCut B s(e.1, e.2)) = 1 ↔
      2 * M.countP (insideSet B) + 1 = B.card := by
  have h := card_eq_two_mul_inside_add_cut hM B
  omega

end CutCounting

/-! ### Odd-cut duals, weak duality and complementary slackness -/

section OddSetDuals

/-- A weighted odd vertex subset for Edmonds' odd-cut matching dual. -/
@[ext]
structure OddSet (n : ℕ) where
  /-- Vertices contained in the odd set. -/
  verts : Finset (Fin n)
  /-- Nonnegative dual weight assigned to the odd cut `δ(verts)`. -/
  weight : ℕ
  /-- The vertex set has odd cardinality. -/
  odd_card : Odd verts.card
  deriving DecidableEq

/-- An odd-cut dual solution for minimum-weight perfect matching on `Fin n`, consisting of
integer vertex potentials and a list of weighted odd cuts. Singletons, repeated odd sets, and
(when `n` is odd) the full vertex set are permitted in `oddSets`. -/
@[ext]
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
    ((d.oddSets.filter fun B => SimpleGraph.crossesCut B.verts s(e.1, e.2)).map
      fun B => (B.weight : ℤ)).sum

/-- Effective potential of a vertex `v`: `y v + ∑_{B ∈ oddSets, v ∈ B} z_B`. -/
@[expose] def effPot (d : OddSetDual n) (v : Fin n) : ℤ :=
  d.vertexPot v +
    ((d.oddSets.filter fun B => decide (v ∈ B.verts)).map fun B => (B.weight : ℤ)).sum

/-- Objective value of an odd-cut dual: `∑_v y v + ∑_B z_B`. -/
@[expose] def value (d : OddSetDual n) : ℤ :=
  (∑ v : Fin n, d.vertexPot v) + (d.oddSets.map fun B => (B.weight : ℤ)).sum

/-- `d` is dual-feasible for `c` when `d.edgeDual (u, v) ≤ c u v` for every pair of distinct
vertices `u ≠ v`. -/
@[expose] def IsFeasible (d : OddSetDual n) (c : Fin n → Fin n → ℤ) : Prop :=
  ∀ u v : Fin n, u ≠ v → d.edgeDual (u, v) ≤ c u v

theorem edgeDual_swap (d : OddSetDual n) (u v : Fin n) :
    d.edgeDual (v, u) = d.edgeDual (u, v) := by
  simp only [edgeDual, Sym2.eq_swap]
  omega

/-- The odd-cut sum on `(u, v)` equals the sum of membership contributions at `u` and `v` minus
twice the odd sets containing both `u` and `v`. -/
private theorem sum_filter_crossesCut_eq (Bs : List (OddSet n)) (u v : Fin n) :
    ((Bs.filter fun B => SimpleGraph.crossesCut B.verts s(u, v)).map fun B => (B.weight : ℤ)).sum =
      ((Bs.filter fun B => decide (u ∈ B.verts)).map fun B => (B.weight : ℤ)).sum +
        ((Bs.filter fun B => decide (v ∈ B.verts)).map fun B => (B.weight : ℤ)).sum -
        2 * ((Bs.filter fun B => insideSet B.verts (u, v)).map fun B => (B.weight : ℤ)).sum := by
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.filter_cons]
    have hstep :
        (if SimpleGraph.crossesCut B.verts s(u, v) = true then (B.weight : ℤ) else 0) =
          (if decide (u ∈ B.verts) = true then (B.weight : ℤ) else 0) +
          (if decide (v ∈ B.verts) = true then (B.weight : ℤ) else 0) -
          2 * (if insideSet B.verts (u, v) = true then (B.weight : ℤ) else 0) := by
      by_cases hu : u ∈ B.verts <;> by_cases hv : v ∈ B.verts <;>
        simp [SimpleGraph.crossesCut, insideSet, hu, hv]
      omega
    split_ifs at hstep ⊢ <;> (try simp only [List.map_cons, List.sum_cons]) <;> omega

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

private theorem sum_filter_map_cut_swap (Bs : List (OddSet n)) (M : List (Fin n × Fin n)) :
    (M.map fun e =>
        ((Bs.filter fun B => SimpleGraph.crossesCut B.verts s(e.1, e.2)).map
          fun B => (B.weight : ℤ)).sum).sum =
      (Bs.map fun B =>
        (M.countP (fun e => SimpleGraph.crossesCut B.verts s(e.1, e.2)) : ℤ) *
          (B.weight : ℤ)).sum := by
  induction M with
  | nil => simp
  | cons e M ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    clear ih
    induction Bs with
    | nil => simp
    | cons B Bs ihBs =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases h : SimpleGraph.crossesCut B.verts s(e.1, e.2)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]
        have hhead :
            ((M.countP (fun e => SimpleGraph.crossesCut B.verts s(e.1, e.2)) + 1 : ℕ) : ℤ) *
                (B.weight : ℤ) =
              (M.countP (fun e => SimpleGraph.crossesCut B.verts s(e.1, e.2)) : ℤ) *
                (B.weight : ℤ) + (B.weight : ℤ) := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        omega

/-- Expanding the sum of `edgeDual` over any perfect matching `M` on `Fin n`. -/
private theorem sum_edgeDual_eq (d : OddSetDual n) {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) :
    (M.map d.edgeDual).sum =
      (∑ v : Fin n, d.vertexPot v) +
        (d.oddSets.map fun B =>
          (M.countP (fun e => SimpleGraph.crossesCut B.verts s(e.1, e.2)) : ℤ) *
            (B.weight : ℤ)).sum := by
  have hsplit : (M.map d.edgeDual).sum =
      (M.map fun e => d.vertexPot e.1 + d.vertexPot e.2).sum +
        (M.map fun e =>
          ((d.oddSets.filter fun B => SimpleGraph.crossesCut B.verts s(e.1, e.2)).map
            fun B => (B.weight : ℤ)).sum).sum := by
    clear hM
    induction M with
    | nil => rfl
    | cons e M ih =>
      simp only [List.map_cons, List.sum_cons, edgeDual, ih]
      omega
  have hfin : ((List.finRange n).map d.vertexPot).sum = ∑ v : Fin n, d.vertexPot v :=
    (List.nodup_finRange n).sum_map_eq_sum_of_mem_iff fun v => by simp
  rw [hsplit, sum_map_vertexPot_eq, (hM.map d.vertexPot).sum_eq, hfin, sum_filter_map_cut_swap]

private theorem oddSet_weight_le_cut_mul {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) (B : OddSet n) :
    (B.weight : ℤ) ≤
      (M.countP (fun e => SimpleGraph.crossesCut B.verts s(e.1, e.2)) : ℤ) * (B.weight : ℤ) := by
  exact_mod_cast Nat.le_mul_of_pos_left B.weight (one_le_countP_crossesCut hM B.odd_card)

private theorem sum_oddSets_le_cut_sum (Bs : List (OddSet n)) {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) :
    (Bs.map fun B => (B.weight : ℤ)).sum ≤
      (Bs.map fun B =>
        (M.countP (fun e => SimpleGraph.crossesCut B.verts s(e.1, e.2)) : ℤ) *
          (B.weight : ℤ)).sum :=
  List.sum_le_sum fun B _ => oddSet_weight_le_cut_mul hM B

private theorem sum_oddSets_eq_cut_sum_iff (Bs : List (OddSet n)) {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) :
    (Bs.map fun B => (B.weight : ℤ)).sum =
        (Bs.map fun B =>
          (M.countP (fun e => SimpleGraph.crossesCut B.verts s(e.1, e.2)) : ℤ) *
            (B.weight : ℤ)).sum ↔
      ∀ B ∈ Bs, 0 < B.weight →
        M.countP (fun e => SimpleGraph.crossesCut B.verts s(e.1, e.2)) = 1 := by
  rw [Cslib.ForMathlib.List.sum_map_eq_sum_map_iff_of_le fun B _ => oddSet_weight_le_cut_mul hM B]
  refine forall₂_congr fun B _ => ⟨fun heq hw => ?_, fun h => ?_⟩
  · have hnat : 1 * B.weight =
        M.countP (fun e => SimpleGraph.crossesCut B.verts s(e.1, e.2)) * B.weight := by
      have heq' : B.weight =
          M.countP (fun e => SimpleGraph.crossesCut B.verts s(e.1, e.2)) * B.weight := by
        exact_mod_cast heq
      simpa only [one_mul] using heq'
    exact (Nat.eq_of_mul_eq_mul_right hw hnat).symm
  · by_cases hw : 0 < B.weight
    · rw [h hw]; simp
    · simp [Nat.eq_zero_of_not_pos hw]

/-- **Weak duality** for Edmonds' odd-cut matching dual ([KorteVygen2018], Section 11.2):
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
    List.sum_le_sum fun e he => hfeas e.1 e.2 (ne_of_mem_of_nodup_endpoints hnd he)
  exact h1.trans h2

/-- **Complementary slackness**: a feasible odd-cut dual achieves equality with a perfect matching
`M` iff every edge of `M` is tight and every odd set with positive dual weight is crossed by `M`
exactly once. -/
theorem value_eq_matchingCostInt_iff {d : OddSetDual n} {c : Fin n → Fin n → ℤ}
    (hfeas : d.IsFeasible c) {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) :
    d.value = matchingCostInt c M ↔
      (∀ e ∈ M, d.edgeDual e = c e.1 e.2) ∧
        ∀ B ∈ d.oddSets, 0 < B.weight →
          M.countP (fun e => SimpleGraph.crossesCut B.verts s(e.1, e.2)) = 1 := by
  have hnd : (endpoints M).Nodup := hM.nodup_iff.mpr (List.nodup_finRange n)
  have hedge_le : ∀ e ∈ M, d.edgeDual e ≤ c e.1 e.2 :=
    fun e he => hfeas e.1 e.2 (ne_of_mem_of_nodup_endpoints hnd he)
  have h1 : d.value ≤ (M.map d.edgeDual).sum := by
    rw [value, sum_edgeDual_eq d hM]
    have := sum_oddSets_le_cut_sum d.oddSets hM
    omega
  have h2 : (M.map d.edgeDual).sum ≤ matchingCostInt c M := List.sum_le_sum hedge_le
  constructor
  · intro heq
    have heq1 : d.value = (M.map d.edgeDual).sum := by omega
    have heq2 : (M.map d.edgeDual).sum = matchingCostInt c M := by omega
    rw [value, sum_edgeDual_eq d hM] at heq1
    refine ⟨(Cslib.ForMathlib.List.sum_map_eq_sum_map_iff_of_le hedge_le).mp heq2,
      (sum_oddSets_eq_cut_sum_iff d.oddSets hM).mp (by omega)⟩
  · rintro ⟨htight, hfull⟩
    have heq2 := (Cslib.ForMathlib.List.sum_map_eq_sum_map_iff_of_le hedge_le).mpr htight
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
    (hfull : ∀ B ∈ d.oddSets, 0 < B.weight →
      M.countP (fun e => SimpleGraph.crossesCut B.verts s(e.1, e.2)) = 1)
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
    (hfull : ∀ B ∈ d.oddSets, 0 < B.weight →
      M.countP (fun e => SimpleGraph.crossesCut B.verts s(e.1, e.2)) = 1)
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
  exact (hM.map fun i => O[i]).trans (List.Perm.of_eq (List.map_getElem_finRange O))

/-- Pushing forward a matching preserves total edge weight under `inducedCost`. -/
theorem sum_liftEdges (O : List α) (δ : α → α → ℕ)
    (M : List (Fin O.length × Fin O.length)) :
    ((liftEdges O M).map fun e => δ e.1 e.2).sum =
      (M.map fun e => inducedCost O δ e.1 e.2).sum := by
  simp only [liftEdges, List.map_map, Function.comp_def, inducedCost]

private theorem exists_finMatching_of_map_eq {O : List α} :
    ∀ {M : List (α × α)} {idxs : List (Fin O.length)},
      (idxs.map fun i => O[i]) = endpoints M →
      ∃ M₀ : List (Fin O.length × Fin O.length),
        endpoints M₀ = idxs ∧ liftEdges O M₀ = M
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h => by simp [endpoints] at h
  | _ :: _, [], h => by simp [endpoints] at h
  | _ :: _, [_], h => by simp [endpoints] at h
  | e :: M, i :: j :: idxs, h => by
    simp only [List.map_cons, endpoints, List.cons.injEq] at h
    obtain ⟨h1, h2, hrest⟩ := h
    obtain ⟨M₀, he, hl⟩ := exists_finMatching_of_map_eq hrest
    refine ⟨(i, j) :: M₀, ?_, ?_⟩
    · simp only [endpoints, he]
    · simp only [liftEdges, List.map_cons, h1, h2]
      exact congrArg (e :: ·) hl

/-- Every perfect matching on a list `O` pulls back to a perfect matching on `Fin O.length` whose
pushforward via `liftEdges O` equals `M` (requiring no duplicate-freeness of `O`). -/
theorem exists_finMatching_of_perm {O : List α} {M : List (α × α)} (hM : (endpoints M).Perm O) :
    ∃ M₀ : List (Fin O.length × Fin O.length),
      (endpoints M₀).Perm (List.finRange O.length) ∧ liftEdges O M₀ = M := by
  obtain ⟨idxs, hperm, hmap⟩ :=
    List.Perm.exists_perm_map_eq ((List.map_getElem_finRange O).symm ▸ hM)
  obtain ⟨M₀, he, hl⟩ := exists_finMatching_of_map_eq hmap
  exact ⟨M₀, he.symm ▸ hperm, hl⟩

/-- **Optimality transfer**: if `M` minimizes `inducedCost O δ` among perfect matchings on
`Fin O.length`, then `liftEdges O M` minimizes `δ` among all perfect matchings on `O`. -/
theorem sum_liftEdges_le {O : List α} {δ : α → α → ℕ}
    {M : List (Fin O.length × Fin O.length)}
    (hmin : ∀ M' : List (Fin O.length × Fin O.length),
      (endpoints M').Perm (List.finRange O.length) →
      (M.map fun e => inducedCost O δ e.1 e.2).sum ≤
        (M'.map fun e => inducedCost O δ e.1 e.2).sum)
    {M' : List (α × α)} (hM' : (endpoints M').Perm O) :
    ((liftEdges O M).map fun e => δ e.1 e.2).sum ≤ (M'.map fun e => δ e.1 e.2).sum := by
  obtain ⟨M₀, hM₀, hlift⟩ := exists_finMatching_of_perm hM'
  rw [sum_liftEdges, ← hlift, sum_liftEdges]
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
    have hsum : ((List.finRange 6).map y).sum = ∑ v : Fin 6, y v :=
      (List.nodup_finRange 6).sum_map_eq_sum_of_mem_iff fun v => by simp
    rw [OddSetDual.value, ← hsum]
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
