/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.IndependentSet
public import CslibFrontier.GameTheory.InterdomainRouting.StablePaths
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Constant-Factor Inapproximability of Interdomain Routing Welfare Maximization

This module formalizes Exercise 14.8 of [FeigenbaumSchapiraShenker2007] (Chapter 14, p. 384):
when no structural restrictions (such as policy consistency) are placed on AS route valuations,
finding a destination-based confluent routing tree `T_d` whose social welfare comes within any
constant factor of the maximum social welfare is NP-hard.

## Model and reduction

An encoded routing welfare instance `RoutingWelfareInstance` consists of an undirected AS graph
`graph : Cslib.Complexity.Graph`, a destination AS `dest : ℕ`, a list of sparse route valuation
entries `RouteValuationEntry` `(source, path, weight)` (representing arbitrary nonnegative integer
valuations on simple routes from `source` to `dest`), and a target welfare `target : ℕ`. A route
allocation `π : ℕ → Option (List ℕ)` is a valid destination-based confluent routing tree
(`IsConfluentRouting`) when `π dest = some [dest]`, every assigned route `π u = some p` is a
simple path in `graph` from `u` to `dest` on declared vertices, and every suffix along an assigned
route agrees with `π` (single next-hop forwarding).

Given an `IndependentSetInstance` `(G, m)`, the polynomial-time reduction `independentSetToRouting`
builds an AS graph `H_G` on `1 + |V| + 3 |E|` nodes with destination `0`:

- For each distinct declared vertex `v` of `G`, a source AS `routingVertexNode v = 4 v + 1`.
- For each valid undirected edge `e_i = (u, w)` (`u ≠ w`) at index `i`, an edge AS
  `routingEdgeNode i = 4 i + 2` and two private exit ASes `routingExitLeft i = 8 i + 3` and
  `routingExitRight i = 8 i + 7`.
- Each vertex AS `routingVertexNode v` values a single desired simple path `vertexDesiredPath G v`
  at weight `1` (and all other paths at `0`), threading sequentially through `[routingEdgeNode i,
  routingExitLeft i]` for edges with `e_i.1 = v` and `[routingEdgeNode i, routingExitRight i]` for
  edges with `e_i.2 = v`, terminating at destination `0`.

Because destination-based forwarding assigns each edge AS `routingEdgeNode i` a unique next hop,
no confluent tree can simultaneously satisfy both endpoints of an edge `e_i` (their desired paths
require distinct next hops `routingExitLeft i ≠ routingExitRight i`). Conversely, for any
independent set `S` of `G`, the desired paths of `{v ∈ S}` are pairwise vertex-disjoint outside
destination `0`, forming a valid confluent tree of social welfare `|S|`. Hence
`(independentSetToRouting x).maxWelfare = x.graph.indepNum` (`maxWelfare_independentSetToRouting`).

Combining this exact gap-preserving polynomial-time reduction
(`polyTimeReducible_GapIndependentSet_GapRoutingWelfare`) with
`Cslib.Complexity.GapIndependentSet_npHard` establishes that for **every** constant `0 < s < 1`,
approximating maximum interdomain-routing social welfare within factor `s` is NP-hard
(`GapRoutingWelfare_npHard`) and outside `PromiseP` unless `P = NP`
(`GapRoutingWelfare_notMem_PromiseP`).

## Main definitions

* `Cslib.GameTheory.InterdomainRouting.RouteValuationEntry`,
  `Cslib.GameTheory.InterdomainRouting.encRouteValuationEntry`: sparse nonnegative route valuation
  entry `(source, path, weight)` and its binary encoding.
* `Cslib.GameTheory.InterdomainRouting.RoutingWelfareInstance`,
  `Cslib.GameTheory.InterdomainRouting.encRoutingWelfareInstance`: encoded interdomain-routing
  welfare maximization instance.
* `Cslib.GameTheory.InterdomainRouting.RoutingWelfareInstance.IsConfluentRouting`,
  `Cslib.GameTheory.InterdomainRouting.RoutingWelfareInstance.welfare`,
  `Cslib.GameTheory.InterdomainRouting.RoutingWelfareInstance.maxWelfare`: confluent routing trees,
  social welfare, and optimal welfare.
* `Cslib.GameTheory.InterdomainRouting.GapRoutingWelfare`: gap promise problem for constant-factor
  approximation of maximum interdomain-routing social welfare.
* `Cslib.GameTheory.InterdomainRouting.independentSetToRouting`: exact gap-preserving polytime
  reduction from `IndependentSetInstance`.

## Main results

* `Cslib.GameTheory.InterdomainRouting.maxWelfare_independentSetToRouting`:
  `(independentSetToRouting x).maxWelfare = x.graph.indepNum`.
* `Cslib.GameTheory.InterdomainRouting.computableInPolyTime_independentSetToRouting`: the reduction
  is computable in polynomial time.
* `Cslib.GameTheory.InterdomainRouting.polyTimeReducible_GapIndependentSet_GapRoutingWelfare`,
  `Cslib.GameTheory.InterdomainRouting.GapRoutingWelfare_npHard`,
  `Cslib.GameTheory.InterdomainRouting.GapRoutingWelfare_notMem_PromiseP`: **Exercise 14.8**
  ([FeigenbaumSchapiraShenker2007], p. 384) — constant-factor inapproximability of interdomain
  routing social welfare for every `0 < s < 1`.

## References

* [J. Feigenbaum, M. Schapira, S. Shenker, *Distributed Algorithmic Mechanism
  Design*][FeigenbaumSchapiraShenker2007]
-/

public section

namespace Cslib.GameTheory.InterdomainRouting

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ## 1. Encoded interdomain-routing welfare maximization problem -/

/-- A single sparse route-valuation entry `(source, path, weight)`: AS `source` derives nonnegative
weight `weight` when allocated route `path`. -/
@[ext]
structure RouteValuationEntry where
  /-- Owning source AS. -/
  source : ℕ
  /-- Simple path from `source` to the destination. -/
  path : List ℕ
  /-- Nonnegative integer valuation of `path` to `source`. -/
  weight : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `RouteValuationEntry`: framed `source` (`encNat`), framed `path`
(`encList encNat`), and `weight` (`encNat`). -/
enc_structure encRouteValuationEntry : RouteValuationEntry where
  source : encNat,
  path : (encList encNat),
  weight : encNat

attribute [fun_prop] encRouteValuationEntry_source_polyTime encRouteValuationEntry_path_polyTime
  encRouteValuationEntry_weight_polyTime encRouteValuationEntry_mk_polyTime

/-- An encoded instance of **interdomain-routing social-welfare maximization**
([FeigenbaumSchapiraShenker2007], §14.3.2, p. 375, and Exercise 14.8, p. 384): an undirected AS
graph `graph`, a destination AS `dest`, unrestricted nonnegative route valuations `valuations`, and
a welfare target `target`. -/
@[ext]
structure RoutingWelfareInstance where
  /-- The undirected AS graph. -/
  graph : Graph
  /-- The distinguished destination AS. -/
  dest : ℕ
  /-- Sparse list of nonnegative route valuation entries. -/
  valuations : List RouteValuationEntry
  /-- Target total social welfare. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `RoutingWelfareInstance`: framed `graph` (`encGraph`), framed `dest`
(`encNat`), framed `valuations` (`encList encRouteValuationEntry`), and `target` (`encNat`). -/
enc_structure encRoutingWelfareInstance : RoutingWelfareInstance where
  graph : encGraph,
  dest : encNat,
  valuations : (encList encRouteValuationEntry),
  target : encNat

attribute [fun_prop] encRoutingWelfareInstance_graph_polyTime
  encRoutingWelfareInstance_dest_polyTime encRoutingWelfareInstance_valuations_polyTime
  encRoutingWelfareInstance_target_polyTime encRoutingWelfareInstance_mk_polyTime

namespace RoutingWelfareInstance

/-- A route assignment `π : ℕ → Option (List ℕ)` is a valid **destination-based confluent routing
tree** ([FeigenbaumSchapiraShenker2007], §14.3.1, p. 371) for `inst` if:
1. `π inst.dest = some [inst.dest]`;
2. every assigned route `π u = some p` is a simple path in `inst.graph.toSimpleGraph` from `u` to
   `inst.dest` using only declared vertices of `inst.graph`;
3. forwarding is destination-based (confluent): every nonempty suffix `x :: t` of any assigned path
   satisfies `π x = some (x :: t)`. -/
@[expose] def IsConfluentRouting (inst : RoutingWelfareInstance)
    (π : ℕ → Option (List ℕ)) : Prop :=
  π inst.dest = some [inst.dest] ∧
  (∀ u p, π u = some p →
    IsSimplePath inst.graph.toSimpleGraph u inst.dest p ∧ ∀ x ∈ p, x ∈ inst.graph.vertices) ∧
  (∀ u p q x t, π u = some p → p = q ++ x :: t → π x = some (x :: t))

/-- Valuation derived by AS `u` from allocated route `o` under `inst.valuations`. -/
def entryValue (inst : RoutingWelfareInstance) (u : ℕ) (o : Option (List ℕ)) : ℕ :=
  match o with
  | none => 0
  | some p =>
    (inst.valuations.filter fun e => decide (e.source = u ∧ e.path = p)).foldr
      (fun e acc => e.weight + acc) 0

/-- Total social welfare `∑ u, v_u(π u)` summed over the distinct declared ASes of `inst.graph`. -/
def welfare (inst : RoutingWelfareInstance) (π : ℕ → Option (List ℕ)) : ℕ :=
  ∑ u ∈ inst.graph.vertices.toFinset, inst.entryValue u (π u)

private theorem sum_entryValue_le_foldr (S : Finset ℕ) (π : ℕ → Option (List ℕ)) :
    ∀ l : List RouteValuationEntry,
      (∑ u ∈ S,
        match π u with
        | none => 0
        | some p =>
          (l.filter fun e => decide (e.source = u ∧ e.path = p)).foldr
            (fun e acc => e.weight + acc) 0) ≤
      l.foldr (fun e acc => e.weight + acc) 0
  | [] => by
    simp only [List.filter_nil, List.foldr_nil]
    have h0 : ∀ u ∈ S, (match π u with | none => 0 | some _ => 0) = 0 := fun u _ => by
      cases π u <;> rfl
    rw [Finset.sum_eq_zero h0]
  | e :: rest => by
    have ih := sum_entryValue_le_foldr S π rest
    have hstep : ∀ u ∈ S,
        (match π u with
        | none => 0
        | some p =>
          ((e :: rest).filter fun e' => decide (e'.source = u ∧ e'.path = p)).foldr
            (fun e' acc => e'.weight + acc) 0) =
        (if u = e.source ∧ π u = some e.path then e.weight else 0) +
        (match π u with
        | none => 0
        | some p =>
          (rest.filter fun e' => decide (e'.source = u ∧ e'.path = p)).foldr
            (fun e' acc => e'.weight + acc) 0) := by
      intro u _
      cases hπ : π u with
      | none => simp
      | some p =>
        simp only [List.filter_cons]
        by_cases hmatch : e.source = u ∧ e.path = p
        · have hleft : (if u = e.source ∧ some p = some e.path then e.weight else 0) = e.weight :=
            ite_eq_left ⟨hmatch.1.symm, congrArg some hmatch.2.symm⟩
          rw [hleft, ite_eq_left (decide_eq_true hmatch), List.foldr_cons]
        · have hnot : ¬ (u = e.source ∧ some p = some e.path) := fun ⟨hu, hp⟩ =>
            hmatch ⟨hu.symm, (Option.some.inj hp).symm⟩
          have hleft : (if u = e.source ∧ some p = some e.path then e.weight else 0) = 0 :=
            ite_eq_right hnot
          rw [hleft, zero_add, ite_eq_right (by simp [decide_eq_false hmatch])]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hsingle : (∑ u ∈ S, if u = e.source ∧ π u = some e.path then e.weight else 0) ≤
        e.weight := by
      by_cases hmem : e.source ∈ S
      · rw [Finset.sum_eq_single e.source
          (fun u _ hne => by simp [hne])
          (fun h => absurd hmem h)]
        split_ifs <;> omega
      · rw [Finset.sum_eq_zero fun u hu => by
          have hne : u ≠ e.source := fun h => hmem (h ▸ hu)
          simp [hne]]
        exact Nat.zero_le _
    simp only [List.foldr_cons]
    omega

theorem welfare_le_sum_weights (inst : RoutingWelfareInstance) (π : ℕ → Option (List ℕ)) :
    inst.welfare π ≤ inst.valuations.foldr (fun e acc => e.weight + acc) 0 :=
  sum_entryValue_le_foldr inst.graph.vertices.toFinset π inst.valuations

/-- Maximum social welfare achievable by a valid confluent routing tree for `inst`. -/
noncomputable def maxWelfare (inst : RoutingWelfareInstance) : ℕ :=
  sSup {w : ℕ | ∃ π, inst.IsConfluentRouting π ∧ inst.welfare π = w}

theorem bddAbove_welfareSet (inst : RoutingWelfareInstance) :
    BddAbove {w : ℕ | ∃ π, inst.IsConfluentRouting π ∧ inst.welfare π = w} :=
  ⟨inst.valuations.foldr (fun e acc => e.weight + acc) 0, by
    rintro w ⟨π, _, rfl⟩
    exact inst.welfare_le_sum_weights π⟩

theorem welfare_le_maxWelfare {inst : RoutingWelfareInstance} {π : ℕ → Option (List ℕ)}
    (hπ : inst.IsConfluentRouting π) : inst.welfare π ≤ inst.maxWelfare :=
  le_csSup inst.bddAbove_welfareSet ⟨π, hπ, rfl⟩

theorem maxWelfare_le_of_forall {inst : RoutingWelfareInstance} {B : ℕ}
    (hB : ∀ π, inst.IsConfluentRouting π → inst.welfare π ≤ B) : inst.maxWelfare ≤ B := by
  rcases Set.eq_empty_or_nonempty
      {w : ℕ | ∃ π, inst.IsConfluentRouting π ∧ inst.welfare π = w} with hemp | hne
  · simp [maxWelfare, hemp]
  · exact csSup_le hne fun _ ⟨π, hπ, hw⟩ => hw ▸ hB π hπ

end RoutingWelfareInstance

/-- The **gap promise problem for interdomain-routing social welfare maximization** with soundness
`s`: yes-instances have a confluent routing tree achieving welfare at least `x.target`, and
no-instances have no confluent routing tree achieving welfare strictly greater than
`s * x.target` ([FeigenbaumSchapiraShenker2007], Exercise 14.8, p. 384). -/
noncomputable def GapRoutingWelfare (s : ℝ) : PromiseProblem RoutingWelfareInstance :=
  PromiseProblem.gapMax (fun x => x.maxWelfare) (fun x => x.target) (fun x => s * x.target)

/-! ## 2. Exact gap-preserving reduction from `IndependentSet` -/

/-- Node ID (`4 v + 1`) assigned to declared vertex `v` of `G`. -/
@[expose] def routingVertexNode (v : ℕ) : ℕ := 4 * v + 1

/-- Node ID (`4 i + 2`) assigned to the `i`-th valid edge of `G`. -/
@[expose] def routingEdgeNode (i : ℕ) : ℕ := 4 * i + 2

/-- Private exit node ID (`8 i + 3`) used by the first endpoint `e.1` after traversing edge `i`. -/
@[expose] def routingExitLeft (i : ℕ) : ℕ := 8 * i + 3

/-- Private exit node ID (`8 i + 7`) used by the second endpoint `e.2` after traversing edge `i`. -/
@[expose] def routingExitRight (i : ℕ) : ℕ := 8 * i + 7

/-- Edges of `G` with distinct endpoints both lying in `G.vertices`. -/
def validEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter fun e => decide (e.1 ≠ e.2) && decide (e.1 ∈ G.vertices) &&
    decide (e.2 ∈ G.vertices)

/-- Indexed valid edges `[(e₀, 0), (e₁, 1), …]` of `G`. -/
def indexedValidEdges (G : Graph) : List ((ℕ × ℕ) × ℕ) :=
  (validEdges G).zip (List.range (validEdges G).length)

/-- Path segment contributed by an indexed valid edge `((u, w), i)` to AS `v`'s desired path. -/
private def edgeSegment (v : ℕ) : ((ℕ × ℕ) × ℕ) → List ℕ
  | ((u, w), i) =>
    if u = v then [routingEdgeNode i, routingExitLeft i]
    else if w = v then [routingEdgeNode i, routingExitRight i]
    else []

/-- Desired simple path `vertexDesiredPath G v` from `routingVertexNode v` to destination `0`:
threads sequentially through `[routingEdgeNode i, routingExitLeft i]` for every indexed valid edge
`((u, w), i)` with `u = v`, and `[routingEdgeNode i, routingExitRight i]` for every indexed valid
edge with `w = v`, ending at destination `0`. -/
def vertexDesiredPath (G : Graph) (v : ℕ) : List ℕ :=
  routingVertexNode v :: ((indexedValidEdges G).flatMap (edgeSegment v) ++ [0])

/-- Consecutive vertex pairs along a path `p`, emitted as undirected edges. -/
def pathEdges (p : List ℕ) : List (ℕ × ℕ) :=
  p.zip p.tail

private def routingVertices (G : Graph) : List ℕ :=
  0 :: (G.distinctVertices.map routingVertexNode ++
    (List.range (validEdges G).length).flatMap fun i =>
      [routingEdgeNode i, routingExitLeft i, routingExitRight i])

private def routingEdges (G : Graph) : List (ℕ × ℕ) :=
  G.distinctVertices.flatMap fun v => pathEdges (vertexDesiredPath G v)

private def routingValuations (G : Graph) : List RouteValuationEntry :=
  G.distinctVertices.map fun v => ⟨routingVertexNode v, vertexDesiredPath G v, 1⟩

/-- **Polynomial-time gap-preserving reduction** from `IndependentSetInstance` to
`RoutingWelfareInstance` ([FeigenbaumSchapiraShenker2007], Exercise 14.8, p. 384). -/
def independentSetToRouting (x : IndependentSetInstance) : RoutingWelfareInstance :=
  ⟨⟨routingVertices x.graph, routingEdges x.graph⟩, 0, routingValuations x.graph, x.m⟩

/-! ### Structural properties of `vertexDesiredPath` and `independentSetToRouting` -/

private theorem mem_validEdges_iff {G : Graph} {e : ℕ × ℕ} :
    e ∈ validEdges G ↔ e ∈ G.edges ∧ e.1 ≠ e.2 ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices := by
  simp only [validEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  tauto

private theorem mem_indexedValidEdges_iff {G : Graph} {e : ℕ × ℕ} {i : ℕ} :
    (e, i) ∈ indexedValidEdges G ↔ ∃ hi : i < (validEdges G).length, (validEdges G)[i] = e := by
  unfold indexedValidEdges
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, hget⟩
    have hlen : (validEdges G).length = (List.range (validEdges G).length).length := by simp
    simp only [List.length_zip, List.length_range, min_self] at hk
    simp only [List.getElem_zip, List.getElem_range] at hget
    obtain ⟨he, hi⟩ := Prod.mk.inj hget
    exact ⟨hi ▸ hk, by simpa [hi] using he⟩
  · rintro ⟨hi, rfl⟩
    refine ⟨i, by simp [hi], by simp⟩

private theorem mem_path_mid_iff {G : Graph} {v x : ℕ} :
    x ∈ (indexedValidEdges G).flatMap (edgeSegment v) ↔
    ∃ e i, (e, i) ∈ indexedValidEdges G ∧
      ((e.1 = v ∧ (x = routingEdgeNode i ∨ x = routingExitLeft i)) ∨
       (e.1 ≠ v ∧ e.2 = v ∧ (x = routingEdgeNode i ∨ x = routingExitRight i))) := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨u, w⟩, i⟩, hmem, hx⟩
    dsimp only [edgeSegment] at hx
    by_cases h1 : u = v
    · simp only [h1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
      exact ⟨(u, w), i, hmem, Or.inl ⟨h1, hx⟩⟩
    · by_cases h2 : w = v
      · simp only [h1, h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        exact ⟨(u, w), i, hmem, Or.inr ⟨h1, h2, hx⟩⟩
      · simp [h1, h2] at hx
  · rintro ⟨⟨u, w⟩, i, hmem, ⟨h1, hx⟩ | ⟨h1, h2, hx⟩⟩
    · dsimp only at h1
      refine ⟨((u, w), i), hmem, ?_⟩
      simp [edgeSegment, h1, hx]
    · dsimp only at h1 h2
      refine ⟨((u, w), i), hmem, ?_⟩
      simp [edgeSegment, h1, h2, hx]

private theorem nodup_flatMap_indexed {α : Type*} (f : ((ℕ × ℕ) × ℕ) → List α)
    (hstep : ∀ p, (f p).Nodup)
    (hdisj : ∀ p₁ p₂, p₁.2 ≠ p₂.2 → List.Disjoint (f p₁) (f p₂)) :
    ∀ l : List ((ℕ × ℕ) × ℕ), (l.map Prod.snd).Nodup → (l.flatMap f).Nodup
  | [], _ => by simp
  | p :: rest, hnd => by
    rw [List.flatMap_cons, List.nodup_append]
    rw [List.map_cons, List.nodup_cons] at hnd
    refine ⟨hstep p, nodup_flatMap_indexed f hstep hdisj rest hnd.2, fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨q, hq, haq⟩ := List.mem_flatMap.mp hb
    have hne : p.2 ≠ q.2 := fun heq => hnd.1 (List.mem_map.mpr ⟨q, hq, heq.symm⟩)
    exact hdisj p q hne ha haq

private theorem nodup_vertexDesiredPath (G : Graph) (v : ℕ) : (vertexDesiredPath G v).Nodup := by
  have hmid_nd : ((indexedValidEdges G).flatMap (edgeSegment v)).Nodup := by
    refine nodup_flatMap_indexed (edgeSegment v) ?_ ?_ (indexedValidEdges G) ?_
    · rintro ⟨⟨u, w⟩, i⟩
      dsimp only [edgeSegment]
      split_ifs <;> simp [routingEdgeNode, routingExitLeft, routingExitRight] <;> omega
    · rintro ⟨⟨u₁, w₁⟩, i₁⟩ ⟨⟨u₂, w₂⟩, i₂⟩ hne a ha₁ ha₂
      dsimp only [edgeSegment] at ha₁ ha₂
      split_ifs at ha₁ <;> split_ifs at ha₂ <;>
        simp [routingEdgeNode, routingExitLeft, routingExitRight] at ha₁ ha₂ <;> omega
    · have hmap : (indexedValidEdges G).map Prod.snd = List.range (validEdges G).length := by
        unfold indexedValidEdges
        rw [List.map_snd_zip (by simp)]
      rw [hmap]
      exact List.nodup_range
  have hnot_v : routingVertexNode v ∉ (indexedValidEdges G).flatMap (edgeSegment v) ++ [0] := by
    intro hmem
    rcases List.mem_append.mp hmem with hm | h0
    · obtain ⟨e, i, _, ⟨_, h⟩ | ⟨_, _, h⟩⟩ := mem_path_mid_iff.mp hm <;>
        rcases h with h | h <;>
        simp [routingVertexNode, routingEdgeNode, routingExitLeft, routingExitRight] at h <;> omega
    · simp [routingVertexNode] at h0
  have hnot_0 : (0 : ℕ) ∉ (indexedValidEdges G).flatMap (edgeSegment v) := by
    intro hm
    obtain ⟨e, i, _, ⟨_, h⟩ | ⟨_, _, h⟩⟩ := mem_path_mid_iff.mp hm <;>
      rcases h with h | h <;>
      simp [routingEdgeNode, routingExitLeft, routingExitRight] at h
  unfold vertexDesiredPath
  rw [List.nodup_cons]
  refine ⟨hnot_v, List.nodup_append.mpr ⟨hmid_nd, List.nodup_singleton 0, ?_⟩⟩
  intro a ha b hb hab
  subst hab
  exact hnot_0 (List.mem_singleton.mp hb ▸ ha)

private theorem isChain_of_pathEdges_subset {E : List (ℕ × ℕ)} {p : List ℕ}
    (hnd : p.Nodup) (hsub : ∀ e ∈ pathEdges p, e ∈ E) :
    p.IsChain (SimpleGraph.fromRel fun u v => (u, v) ∈ E).Adj := by
  induction p with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b r =>
      have hab_ne : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      have hab_mem : (a, b) ∈ E := hsub (a, b) (by simp [pathEdges])
      refine List.isChain_cons_cons.mpr
        ⟨(SimpleGraph.fromRel_adj _ _ _).mpr ⟨hab_ne, Or.inl hab_mem⟩,
        ih (List.nodup_cons.mp hnd).2 fun e he => hsub e ?_⟩
      simpa [pathEdges] using List.mem_cons_of_mem (a, b) he

private theorem vertexDesiredPath_isSimplePath {x : IndependentSetInstance} {v : ℕ}
    (hv : v ∈ x.graph.vertices) :
    IsSimplePath (independentSetToRouting x).graph.toSimpleGraph (routingVertexNode v) 0
      (vertexDesiredPath x.graph v) ∧
    ∀ z ∈ vertexDesiredPath x.graph v, z ∈ (independentSetToRouting x).graph.vertices := by
  have hv_dist : v ∈ x.graph.distinctVertices := Graph.mem_distinctVertices.mpr hv
  have hnd := nodup_vertexDesiredPath x.graph v
  refine ⟨⟨rfl, ?_, ?_, hnd⟩, ?_⟩
  · unfold vertexDesiredPath
    rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil 0 [])]
    rfl
  · refine isChain_of_pathEdges_subset hnd fun e he => ?_
    exact List.mem_flatMap.mpr ⟨v, hv_dist, he⟩
  · intro z hz
    unfold vertexDesiredPath at hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · refine List.mem_cons_of_mem 0 (List.mem_append_left _ ?_)
      exact List.mem_map.mpr ⟨v, hv_dist, rfl⟩
    · rcases List.mem_append.mp hz' with hm | h0
      · obtain ⟨e, i, hmem, hcase⟩ := mem_path_mid_iff.mp hm
        obtain ⟨hi, _⟩ := mem_indexedValidEdges_iff.mp hmem
        refine List.mem_cons_of_mem 0 (List.mem_append_right _ ?_)
        refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
        rcases hcase with ⟨_, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩ <;> simp
      · obtain rfl := List.mem_singleton.mp h0
        exact List.mem_cons_self

private theorem split_of_mem_indexedValidEdges {G : Graph} {v : ℕ} {e : ℕ × ℕ} {i : ℕ}
    (hmem : (e, i) ∈ indexedValidEdges G) :
    (e.1 = v → ∃ q t, vertexDesiredPath G v = q ++ routingEdgeNode i :: routingExitLeft i :: t) ∧
    (e.1 ≠ v → e.2 = v →
      ∃ q t, vertexDesiredPath G v = q ++ routingEdgeNode i :: routingExitRight i :: t) := by
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hmem
  rcases e with ⟨a, b⟩
  constructor
  · intro h1
    dsimp only at h1
    refine ⟨routingVertexNode v :: l₁.flatMap (edgeSegment v),
      l₂.flatMap (edgeSegment v) ++ [0], ?_⟩
    unfold vertexDesiredPath
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    simp [edgeSegment, h1, List.append_assoc]
  · intro h1 h2
    dsimp only at h1 h2
    refine ⟨routingVertexNode v :: l₁.flatMap (edgeSegment v),
      l₂.flatMap (edgeSegment v) ++ [0], ?_⟩
    unfold vertexDesiredPath
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    simp [edgeSegment, h1, h2, List.append_assoc]

private theorem welfare_independentSetToRouting_eq_card (x : IndependentSetInstance)
    (π : ℕ → Option (List ℕ)) :
    (independentSetToRouting x).welfare π =
      (x.graph.distinctVertices.toFinset.filter fun v =>
        π (routingVertexNode v) = some (vertexDesiredPath x.graph v)).card := by
  set inst := independentSetToRouting x
  set V₀ := x.graph.distinctVertices
  have hval_eval : ∀ u : ℕ, inst.entryValue u (π u) =
      if ∃ v ∈ V₀, u = routingVertexNode v ∧ π u = some (vertexDesiredPath x.graph v)
      then 1 else 0 := by
    intro u
    unfold RoutingWelfareInstance.entryValue
    cases hπ : π u with
    | none => simp
    | some p =>
      have hflt : ∀ l : List ℕ, l.Nodup →
          ((l.map fun v => (⟨routingVertexNode v, vertexDesiredPath x.graph v, 1⟩ :
              RouteValuationEntry)).filter fun e => decide (e.source = u ∧ e.path = p)).foldr
            (fun e acc => e.weight + acc) 0 =
          if ∃ v ∈ l, u = routingVertexNode v ∧ p = vertexDesiredPath x.graph v then 1 else 0 := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a r ih =>
          intro hnd
          obtain ⟨ha_not, hr_nd⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, List.filter_cons]
          by_cases hmatch : routingVertexNode a = u ∧ vertexDesiredPath x.graph a = p
          · have hrest0 : ((r.map fun v => (⟨routingVertexNode v, vertexDesiredPath x.graph v, 1⟩ :
                RouteValuationEntry)).filter fun e => decide (e.source = u ∧ e.path = p)).foldr
                (fun e acc => e.weight + acc) 0 = 0 := by
              rw [ih hr_nd]
              split_ifs with hex
              · exfalso
                obtain ⟨v, hv, huv, _⟩ := hex
                have hva : v = a := by
                  have : 4 * v + 1 = 4 * a + 1 := huv.symm.trans hmatch.1.symm
                  omega
                exact ha_not (hva ▸ hv)
              · rfl
            simp only [hmatch, and_self, decide_true, ↓reduceIte, List.foldr_cons, hrest0, add_zero]
            have hex : ∃ v ∈ a :: r, u = routingVertexNode v ∧ p = vertexDesiredPath x.graph v :=
              ⟨a, List.mem_cons_self, hmatch.1.symm, hmatch.2.symm⟩
            rw [ite_eq_left hex]
          · simp only [decide_eq_false hmatch, Bool.false_eq_true, ↓reduceIte, ih hr_nd]
            have hiff : (∃ v ∈ a :: r, u = routingVertexNode v ∧ p = vertexDesiredPath x.graph v) ↔
                ∃ v ∈ r, u = routingVertexNode v ∧ p = vertexDesiredPath x.graph v := by
              constructor
              · rintro ⟨v, hv, huv, hvp⟩
                rcases List.mem_cons.mp hv with rfl | hvr
                · exact (hmatch ⟨huv.symm, hvp.symm⟩).elim
                · exact ⟨v, hvr, huv, hvp⟩
              · rintro ⟨v, hvr, huv, hvp⟩
                exact ⟨v, List.mem_cons_of_mem a hvr, huv, hvp⟩
            simp only [hiff]
      simpa only [inst, independentSetToRouting, routingValuations, V₀, Option.some.injEq] using
        hflt V₀ x.graph.nodup_distinctVertices
  unfold RoutingWelfareInstance.welfare
  rw [Finset.sum_congr rfl fun u _ => hval_eval u]
  let S := V₀.toFinset.filter fun v => π (routingVertexNode v) = some (vertexDesiredPath x.graph v)
  let emb : ℕ ↪ ℕ := ⟨routingVertexNode, fun a b h => by unfold routingVertexNode at h; omega⟩
  have hsub : S.map emb ⊆ inst.graph.vertices.toFinset := by
    intro u hu
    obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp hu
    have hv₀ : v ∈ V₀ := List.mem_toFinset.mp (Finset.mem_filter.mp hvS).1
    exact List.mem_toFinset.mpr
      (List.mem_cons_of_mem 0 (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv₀, rfl⟩)))
  have hsum_eq : ∑ u ∈ inst.graph.vertices.toFinset,
      (if ∃ v ∈ V₀, u = routingVertexNode v ∧
          π u = some (vertexDesiredPath x.graph v) then 1 else 0) =
      ∑ u ∈ S.map emb, 1 := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp hu
      have hv_mem := Finset.mem_filter.mp hvS
      have hex : ∃ w ∈ V₀, emb v = routingVertexNode w ∧
          π (emb v) = some (vertexDesiredPath x.graph w) :=
        ⟨v, List.mem_toFinset.mp hv_mem.1, rfl, hv_mem.2⟩
      rw [ite_eq_left hex]
    · intro u _ hnot
      have hno : ¬ ∃ v ∈ V₀, u = routingVertexNode v ∧
          π u = some (vertexDesiredPath x.graph v) := by
        rintro ⟨v, hv₀, rfl, hπv⟩
        exact hnot (Finset.mem_map.mpr
          ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv₀, hπv⟩, rfl⟩)
      rw [ite_eq_right hno]
  rw [hsum_eq, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_map]

private theorem conflict_of_valid_edge {x : IndependentSetInstance} {π : ℕ → Option (List ℕ)}
    (hπ : (independentSetToRouting x).IsConfluentRouting π) {a b : ℕ}
    (hab_ne : a ≠ b) (hab_edge : (a, b) ∈ x.graph.edges)
    (haV : a ∈ x.graph.vertices) (hbV : b ∈ x.graph.vertices)
    (hπa : π (routingVertexNode a) = some (vertexDesiredPath x.graph a))
    (hπb : π (routingVertexNode b) = some (vertexDesiredPath x.graph b)) : False := by
  have hval : (a, b) ∈ validEdges x.graph := mem_validEdges_iff.mpr ⟨hab_edge, hab_ne, haV, hbV⟩
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hval
  have hidx : ((a, b), i) ∈ indexedValidEdges x.graph := mem_indexedValidEdges_iff.mpr ⟨hi, hget⟩
  obtain ⟨q₁, t₁, hsp₁⟩ := (split_of_mem_indexedValidEdges hidx).1 rfl
  obtain ⟨q₂, t₂, hsp₂⟩ := (split_of_mem_indexedValidEdges hidx).2 hab_ne rfl
  have h1 := hπ.2.2 _ _ q₁ (routingEdgeNode i) (routingExitLeft i :: t₁) hπa hsp₁
  have h2 := hπ.2.2 _ _ q₂ (routingEdgeNode i) (routingExitRight i :: t₂) hπb hsp₂
  have heq := (List.cons.inj (List.cons.inj (Option.some.inj (h1.symm.trans h2))).2).1
  simp only [routingExitLeft, routingExitRight] at heq
  omega

/-- **Exact welfare-independence identity**: the maximum confluent-routing social welfare of
`independentSetToRouting x` equals the independence number `x.graph.indepNum` of `x.graph`. -/
theorem maxWelfare_independentSetToRouting (x : IndependentSetInstance) :
    (independentSetToRouting x).maxWelfare = x.graph.indepNum := by
  refine le_antisymm ?_ ?_
  · refine RoutingWelfareInstance.maxWelfare_le_of_forall fun π hπ => ?_
    rw [welfare_independentSetToRouting_eq_card]
    let S := x.graph.distinctVertices.toFinset.filter fun v =>
      π (routingVertexNode v) = some (vertexDesiredPath x.graph v)
    refine (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mpr ⟨S, ?_, ?_, rfl⟩
    · intro v hvS
      exact Graph.mem_distinctVertices.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hvS).1)
    · intro u huS w hwS hne hadj
      have huV : u ∈ x.graph.vertices :=
        Graph.mem_distinctVertices.mp (List.mem_toFinset.mp (Finset.mem_filter.mp huS).1)
      have hwV : w ∈ x.graph.vertices :=
        Graph.mem_distinctVertices.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hwS).1)
      have hπu : π (routingVertexNode u) = some (vertexDesiredPath x.graph u) :=
        (Finset.mem_filter.mp huS).2
      have hπw : π (routingVertexNode w) = some (vertexDesiredPath x.graph w) :=
        (Finset.mem_filter.mp hwS).2
      obtain ⟨_, hedge⟩ := Graph.toSimpleGraph_adj.mp hadj
      rcases hedge with huw | hwu
      · exact conflict_of_valid_edge hπ hne huw huV hwV hπu hπw
      · exact conflict_of_valid_edge hπ hne.symm hwu hwV huV hπw hπu
  · -- Lower bound: any independent set `S` of size `indepNum` induces a confluent tree of
    -- welfare `≥ |S|`.
    classical
    obtain ⟨S, hSV, hSind, hScard⟩ :=
      (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mp (le_refl x.graph.indepNum)
    -- Non-destination vertices of desired paths of distinct members of `S` are disjoint.
    have hdisj_paths : ∀ {u w z : ℕ}, u ∈ S → w ∈ S → z ≠ 0 →
        z ∈ vertexDesiredPath x.graph u → z ∈ vertexDesiredPath x.graph w → u = w := by
      intro u w z huS hwS hz0 hzu hzw
      by_contra hne
      have hnot_adj : ¬ x.graph.toSimpleGraph.Adj u w := hSind huS hwS hne
      unfold vertexDesiredPath at hzu hzw
      rcases List.mem_cons.mp hzu with rfl | hzu'
      · rcases List.mem_cons.mp hzw with heq | hzw'
        · unfold routingVertexNode at heq; omega
        · rcases List.mem_append.mp hzw' with hm | h0
          · obtain ⟨_, i, _, ⟨_, h⟩ | ⟨_, _, h⟩⟩ := mem_path_mid_iff.mp hm <;>
              rcases h with h | h <;>
              simp [routingVertexNode, routingEdgeNode, routingExitLeft, routingExitRight] at h <;>
              omega
          · simp [routingVertexNode] at h0
      · rcases List.mem_append.mp hzu' with hmu | h0
        · rcases List.mem_cons.mp hzw with rfl | hzw'
          · obtain ⟨_, i, _, ⟨_, h⟩ | ⟨_, _, h⟩⟩ := mem_path_mid_iff.mp hmu <;>
              rcases h with h | h <;>
              simp [routingVertexNode, routingEdgeNode, routingExitLeft, routingExitRight] at h <;>
              omega
          · rcases List.mem_append.mp hzw' with hmw | h0'
            · obtain ⟨e₁, i₁, hm₁, hc₁⟩ := mem_path_mid_iff.mp hmu
              obtain ⟨e₂, i₂, hm₂, hc₂⟩ := mem_path_mid_iff.mp hmw
              have hi_eq : i₁ = i₂ := by
                rcases hc₁ with ⟨_, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩ <;>
                  rcases hc₂ with ⟨_, h | h⟩ | ⟨_, _, h | h⟩ <;>
                  simp [routingEdgeNode, routingExitLeft, routingExitRight] at h <;> omega
              subst hi_eq
              obtain ⟨hi₁, hg₁⟩ := mem_indexedValidEdges_iff.mp hm₁
              obtain ⟨_, hg₂⟩ := mem_indexedValidEdges_iff.mp hm₂
              have he_eq : e₁ = e₂ := hg₁.symm.trans hg₂
              subst he_eq
              have he_mem : e₁ ∈ x.graph.edges :=
                (mem_validEdges_iff.mp (List.getElem_mem hi₁ |> (hg₁ ▸ ·))).1
              rcases hc₁ with ⟨h1u, _⟩ | ⟨_, h2u, _⟩ <;> rcases hc₂ with ⟨h1w, _⟩ | ⟨_, h2w, _⟩
              · exact hne (h1u.symm.trans h1w)
              · exact hnot_adj (Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl (by
                  rw [← h1u, ← h2w]; exact he_mem)⟩)
              · exact hnot_adj (Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inr (by
                  rw [← h1w, ← h2u]; exact he_mem)⟩)
              · exact hne (h2u.symm.trans h2w)
            · exact hz0 (List.mem_singleton.mp h0')
        · exact hz0 (List.mem_singleton.mp h0)
    let π : ℕ → Option (List ℕ) := fun z =>
      if z = 0 then some [0]
      else if h : ∃ v ∈ S, z ∈ vertexDesiredPath x.graph v then
        some ((vertexDesiredPath x.graph h.choose).dropWhile (· ≠ z))
      else none
    have hdrop_eq : ∀ {p q : List ℕ} {z : ℕ} {t : List ℕ},
        p.Nodup → p = q ++ z :: t → p.dropWhile (· ≠ z) = z :: t := by
      intro p q z t hnd hsplit
      subst hsplit
      induction q with
      | nil => simp
      | cons a q' ih =>
        have haz : a ≠ z := fun h =>
          (List.nodup_cons.mp hnd).1 (List.mem_append_right q' (h ▸ List.mem_cons_self))
        rw [List.cons_append, List.dropWhile_cons, decide_eq_true haz]
        exact ih (List.nodup_cons.mp hnd).2
    have hπ_along : ∀ {v : ℕ}, v ∈ S → ∀ {q : List ℕ} {z : ℕ} {t : List ℕ},
        vertexDesiredPath x.graph v = q ++ z :: t → π z = some (z :: t) := by
      intro v hvS q z t hsplit
      by_cases hz0 : z = 0
      · subst hz0
        have ht_nil : t = [] := by
          have hlast : (vertexDesiredPath x.graph v).getLast? = some 0 :=
            (vertexDesiredPath_isSimplePath (hSV v hvS)).1.2.1
          have hnd := nodup_vertexDesiredPath x.graph v
          rw [hsplit] at hnd hlast
          cases t with
          | nil => rfl
          | cons b r =>
            have hmem0 : 0 ∈ b :: r := List.mem_of_getLast? (by
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil 0 (b :: r))] at hlast
              simpa using hlast)
            exact ((List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 hmem0).elim
        subst ht_nil
        simp [π]
      · have hex : ∃ w ∈ S, z ∈ vertexDesiredPath x.graph w :=
          ⟨v, hvS, hsplit ▸ List.mem_append_right q List.mem_cons_self⟩
        have hch_eq : hex.choose = v :=
          hdisj_paths hex.choose_spec.1 hvS hz0 hex.choose_spec.2
            (hsplit ▸ List.mem_append_right q List.mem_cons_self)
        simp only [π, hz0, ↓reduceIte, hex, ↓reduceDIte, hch_eq]
        rw [hdrop_eq (nodup_vertexDesiredPath x.graph v) hsplit]
    have hπ_valid : (independentSetToRouting x).IsConfluentRouting π := by
      refine ⟨by simp [π, independentSetToRouting], ?_, ?_⟩
      · intro z r hπz
        by_cases hz0 : z = 0
        · subst hz0
          simp only [π, ↓reduceIte, Option.some.injEq] at hπz
          subst hπz
          exact ⟨⟨rfl, rfl, List.isChain_singleton _, List.nodup_singleton _⟩,
            fun y hy => (List.mem_singleton.mp hy) ▸ List.mem_cons_self⟩
        · simp only [π, hz0, ↓reduceIte] at hπz
          split_ifs at hπz with hex
          obtain rfl := Option.some.inj hπz
          obtain ⟨q, t, hsplit⟩ := List.append_of_mem hex.choose_spec.2
          have hdrop := hdrop_eq (nodup_vertexDesiredPath x.graph hex.choose) hsplit
          rw [hdrop]
          obtain ⟨⟨_, hlast, hchain, hnd⟩, hverts⟩ :=
            vertexDesiredPath_isSimplePath (x := x) (hSV hex.choose hex.choose_spec.1)
          rw [hsplit] at hlast hchain hnd
          refine ⟨⟨rfl, ?_, hchain.right_of_append, (List.nodup_append.mp hnd).2.1⟩,
            fun y hy => hverts y (hsplit ▸ List.mem_append_right q hy)⟩
          rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z t)] at hlast
      · intro z r q y t hπz hsplit
        by_cases hz0 : z = 0
        · subst hz0
          simp only [π, ↓reduceIte, Option.some.injEq] at hπz
          subst hπz
          cases q with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hsplit
            rcases hsplit with ⟨rfl, rfl⟩
            simp [π]
          | cons a q' =>
            have := congrArg List.length hsplit
            simp at this
        · simp only [π, hz0, ↓reduceIte] at hπz
          split_ifs at hπz with hex
          obtain rfl := Option.some.inj hπz
          obtain ⟨q₀, t₀, hsp₀⟩ := List.append_of_mem hex.choose_spec.2
          have hdrop := hdrop_eq (nodup_vertexDesiredPath x.graph hex.choose) hsp₀
          rw [hdrop] at hsplit
          have hfull : vertexDesiredPath x.graph hex.choose = (q₀ ++ q) ++ y :: t := by
            rw [hsp₀, hsplit, List.append_assoc]
          exact hπ_along hex.choose_spec.1 hfull
    have hwel_ge : S.card ≤ (independentSetToRouting x).welfare π := by
      rw [welfare_independentSetToRouting_eq_card]
      refine Finset.card_le_card fun v hvS => Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr (hSV v hvS)), ?_⟩
      exact hπ_along hvS (q := []) rfl
    exact (hScard ▸ hwel_ge).trans (RoutingWelfareInstance.welfare_le_maxWelfare hπ_valid)

/-! ## 3. Polynomial-time computability and constant-factor NP-hardness (Exercise 14.8) -/

private theorem computableInPolyTime_routingVertexNode :
    ComputableInPolyTime routingVertexNode encNat encNat := by
  unfold routingVertexNode
  fun_prop

private theorem computableInPolyTime_routingEdgeNode :
    ComputableInPolyTime routingEdgeNode encNat encNat := by
  unfold routingEdgeNode
  fun_prop

private theorem computableInPolyTime_routingExitLeft :
    ComputableInPolyTime routingExitLeft encNat encNat := by
  unfold routingExitLeft
  fun_prop

private theorem computableInPolyTime_routingExitRight :
    ComputableInPolyTime routingExitRight encNat encNat := by
  unfold routingExitRight
  fun_prop

private theorem computableInPolyTime_validEdges :
    ComputableInPolyTime validEdges encGraph encEdgeList := by
  unfold validEdges
  fun_prop

private theorem computableInPolyTime_validEdgesRange :
    ComputableInPolyTime (fun G : Graph => List.range (validEdges G).length)
      encGraph (encList encNat) :=
  ComputableInPolyTime.range_binary.comp
    ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp
      computableInPolyTime_validEdges)

private theorem computableInPolyTime_indexedValidEdges :
    ComputableInPolyTime indexedValidEdges encGraph
      (encList (encPair (encPair encNat encNat) encNat)) := by
  unfold indexedValidEdges
  have hve := computableInPolyTime_validEdges
  have hrng := computableInPolyTime_validEdgesRange
  fun_prop

private theorem computableInPolyTime_edgeSegment :
    ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℕ) => edgeSegment p.1 p.2)
      (encPair encNat (encPair (encPair encNat encNat) encNat)) (encList encNat) := by
  have hen := computableInPolyTime_routingEdgeNode
  have hl := computableInPolyTime_routingExitLeft
  have hr := computableInPolyTime_routingExitRight
  have heq : (fun p : ℕ × ((ℕ × ℕ) × ℕ) => edgeSegment p.1 p.2) =
      fun p => if p.2.1.1 = p.1 then [routingEdgeNode p.2.2, routingExitLeft p.2.2]
        else if p.2.1.2 = p.1 then [routingEdgeNode p.2.2, routingExitRight p.2.2]
        else [] := by
    funext ⟨v, ⟨u, w⟩, i⟩; rfl
  rw [heq]
  fun_prop

private theorem computableInPolyTime_vertexDesiredPath :
    ComputableInPolyTime (fun p : Graph × ℕ => vertexDesiredPath p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  have hvn := computableInPolyTime_routingVertexNode
  have hive := computableInPolyTime_indexedValidEdges
  have hseg := computableInPolyTime_edgeSegment
  unfold vertexDesiredPath
  fun_prop

private theorem computableInPolyTime_pathEdges :
    ComputableInPolyTime pathEdges (encList encNat) encEdgeList := by
  unfold pathEdges
  fun_prop

private theorem computableInPolyTime_routingVertices :
    ComputableInPolyTime routingVertices encGraph (encList encNat) := by
  unfold routingVertices
  have hvn := computableInPolyTime_routingVertexNode
  have hen := computableInPolyTime_routingEdgeNode
  have hl := computableInPolyTime_routingExitLeft
  have hr := computableInPolyTime_routingExitRight
  have hrng := computableInPolyTime_validEdgesRange
  have hflat : ComputableInPolyTime
      (fun G : Graph =>
        (List.range (validEdges G).length).flatMap fun i =>
          [routingEdgeNode i, routingExitLeft i, routingExitRight i])
      encGraph (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hrng (by fun_prop)
  have hmap : ComputableInPolyTime (fun G : Graph => G.distinctVertices.map routingVertexNode)
      encGraph (encList encNat) := by
    fun_prop
  have happ : ComputableInPolyTime
      (fun G : Graph =>
        G.distinctVertices.map routingVertexNode ++
          (List.range (validEdges G).length).flatMap fun i =>
            [routingEdgeNode i, routingExitLeft i, routingExitRight i])
      encGraph (encList encNat) := by
    fun_prop
  have hzero : ComputableInPolyTime (fun _ : Graph => (0 : ℕ)) encGraph encNat :=
    ComputableInPolyTime.const (0 : ℕ)
  fun_prop

private theorem computableInPolyTime_routingEdges :
    ComputableInPolyTime routingEdges encGraph encEdgeList := by
  unfold routingEdges
  have hdp := computableInPolyTime_vertexDesiredPath
  have hpe := computableInPolyTime_pathEdges
  fun_prop

private theorem computableInPolyTime_routingValuations :
    ComputableInPolyTime routingValuations encGraph (encList encRouteValuationEntry) := by
  unfold routingValuations
  have hvn := computableInPolyTime_routingVertexNode
  have hdp := computableInPolyTime_vertexDesiredPath
  fun_prop

/-- The reduction `independentSetToRouting` is computable in polynomial time. -/
theorem computableInPolyTime_independentSetToRouting :
    ComputableInPolyTime independentSetToRouting encIndependentSetInstance
      encRoutingWelfareInstance := by
  have hv := computableInPolyTime_routingVertices
  have he := computableInPolyTime_routingEdges
  have hval := computableInPolyTime_routingValuations
  have hzero : ComputableInPolyTime (fun _ : IndependentSetInstance => (0 : ℕ))
      encIndependentSetInstance encNat := ComputableInPolyTime.const (0 : ℕ)
  unfold independentSetToRouting
  fun_prop

/-- **Gap-preserving polynomial-time reduction from `GapIndependentSet s` to
`GapRoutingWelfare s`** ([FeigenbaumSchapiraShenker2007], Exercise 14.8, p. 384). -/
theorem polyTimeReducible_GapIndependentSet_GapRoutingWelfare (s : ℝ) :
    PromiseProblem.PolyTimeReducible encIndependentSetInstance encRoutingWelfareInstance
      (GapIndependentSet s) (GapRoutingWelfare s) :=
  ⟨independentSetToRouting, computableInPolyTime_independentSetToRouting,
    fun x hx => by
      have htar : (independentSetToRouting x).target = x.m := rfl
      simpa only [GapIndependentSet, GapRoutingWelfare, PromiseProblem.mem_yes_gapMax,
        maxWelfare_independentSetToRouting, htar] using hx,
    fun x hx => by
      have htar : (independentSetToRouting x).target = x.m := rfl
      simpa only [GapIndependentSet, GapRoutingWelfare, PromiseProblem.mem_no_gapMax,
        maxWelfare_independentSetToRouting, htar] using hx⟩

/-- **Exercise 14.8 (constant-factor NP-hardness of interdomain-routing social welfare)**
([FeigenbaumSchapiraShenker2007], p. 384): without structural restrictions on AS route valuations,
for every constant `0 < s < 1`, distinguishing instances with a confluent routing tree of social
welfare at least `k` from instances with maximum welfare at most `s * k` is NP-hard. -/
theorem GapRoutingWelfare_npHard {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    PromiseProblem.NPHard encRoutingWelfareInstance (GapRoutingWelfare s) :=
  (GapIndependentSet_npHard hs0 hs1).trans
    (polyTimeReducible_GapIndependentSet_GapRoutingWelfare s)

/-- Unless `P = NP`, for every constant `0 < s < 1`, no polynomial-time algorithm approximates
maximum interdomain-routing social welfare within factor `s`. -/
theorem GapRoutingWelfare_notMem_PromiseP {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {β : Type} {enc : β ↪ List Bool} (h : P enc ≠ NP enc) :
    GapRoutingWelfare s ∉ PromiseP encRoutingWelfareInstance :=
  (GapRoutingWelfare_npHard hs0 hs1).notMem_PromiseP h

end Cslib.GameTheory.InterdomainRouting
