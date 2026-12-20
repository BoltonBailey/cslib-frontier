/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.BipartiteMatching
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Circuit.Monotone.DepthHierarchy
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching
public import CslibFrontier.Foundations.Data.BitString.Graph
public import Mathlib.Combinatorics.SimpleGraph.Matching

import CslibFrontier.Computability.Circuit.Monotone.BipartiteMatching
import CslibFrontier.Computability.Circuit.Monotone.Spira
import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Ring

/-!
# Raz–Wigderson linear monotone depth and exponential formula bounds for matching

**Raz and Wigderson** proved that monotone circuits deciding whether a graph has a perfect matching
require linear depth `Ω(n)` and monotone formulas require exponential size `2 ^ Ω(n)`
[RazWigderson1992], [KushilevitzNisan1997]. Building on the bipartite perfect matching monotone
Karchmer–Wigderson bound (`Cslib.Circuits.le_mul_ecomplexity_bipartitePerfectMatching_add` in
`CslibFrontier.Computability.Circuit.Monotone.BipartiteMatching`), this module extends
Raz–Wigderson's theorem to **general undirected simple graphs**, to **`k`-matchings**, to
**monotone circuit depth** and **exponential monotone formula leaf and gate size**, and to an
unconditional language separation **`P ⊄ mNC`**.

## Overview

1. **General-graph and bipartite matching functions (`perfectMatching`, `kMatching`,
   `bipartiteKMatching`):**
   * `Cslib.Circuits.Matching.HasMatchingOfSize G k` asserts that a simple graph `G` has a
     matching subgraph (`SimpleGraph.Subgraph.IsMatching`) covering at least `2 * k` vertices,
     shown equivalent on finite vertex types to the existence of `k` pairwise vertex-disjoint edges
     (`Matching.hasMatchingOfSize_iff_exists_edgeFinset`) and, at `|V| = 2 * n`, to having a
     perfect matching (`Matching.hasMatchingOfSize_half_iff_exists_isPerfectMatching`).
   * `Cslib.Circuits.perfectMatching n` and `Cslib.Circuits.kMatching n k` encode general-graph
     perfect matching and `k`-matching on `BitString.Graph.graph x` (`n.choose 2` edge bits), and
     `Cslib.Circuits.bipartiteKMatching n k` encodes `k`-matching on `K_{n,n}` (`n * n` bits).
2. **Monotone projection, circuit-depth, and Spira-balancing reductions:** using the shared
   projection, unfolding, and Spira-balancing bridges in `Monotone.KarchmerWigderson` and
   `Monotone.Spira` [Spira1971], [Wegener1983], embedding `K_{k,k}` on vertices `{0, …, 2 * k - 1}`
   of `Fin N` with all intra-part and unused edges fixed to `false` reduces
   `bipartitePerfectMatching k` to `kMatching N k` (for `2 * k ≤ N`) and in particular to
   `perfectMatching (2 * n)`.
3. **Linear monotone depth and `2 ^ Ω(n)` monotone formula size lower bounds:**
   * **General-graph perfect matching** (`perfectMatching (2 * n)`): `Ω(n)` monotone
     Karchmer–Wigderson communication (`le_mul_ecomplexity_perfectMatching_add`), `Ω(n)` monotone
     formula depth (`Monotone.le_mul_eformulaDepth_perfectMatching_add`), `Ω(n)` monotone circuit
     depth (`Monotone.le_mul_depth_circuit_perfectMatching_add`), and `2 ^ Ω(n)` monotone formula
     leaf and gate size (`Monotone.two_pow_lt_leafSize_perfectMatching`,
     `Monotone.two_pow_le_size_perfectMatching`).
   * **General-graph `k`-matching** (`kMatching N k`, `2 * k ≤ N`, covering odd `N` as well):
     `Ω(k)` monotone KW, formula depth, and circuit depth, and `2 ^ Ω(k)` monotone formula leaf
     size.
   * **Bipartite perfect matching & `k`-matching** (`bipartitePerfectMatching n`,
     `bipartiteKMatching n k`, `k ≤ n`): lifts the existing `eformulaDepth` bound to `Ω(n)` /
     `Ω(k)` monotone circuit depth and `2 ^ Ω(n)` / `2 ^ Ω(k)` monotone formula leaf size.
4. **Unconditional separation `P ⊄ mNC` (`Complexity.exists_monotone_mem_P_notMem_MonotoneNCAll`):**
   combining `Complexity.BipartitePerfectMatching.mem_P` with the `Ω(n) = Ω(√(n * n))` monotone
   circuit depth lower bound proves `BipartitePerfectMatching ∉ MonotoneNCAll`, separating
   polynomial time from the entire non-uniform monotone polylogarithmic-depth hierarchy `mNC`.

## Main definitions

* `Cslib.Circuits.Matching.HasMatchingOfSize`: existence of a matching of at least `k` edges in a
  simple graph.
* `Cslib.Circuits.perfectMatching`: general-graph perfect matching on `n` vertices (`n.choose 2`
  edge bits).
* `Cslib.Circuits.kMatching`: general-graph `k`-matching on `n` vertices (`n.choose 2` edge bits).
* `Cslib.Circuits.bipartiteKMatching`: bipartite `k`-matching on `K_{n,n}` (`n * n` edge bits).

## Main results

* `Cslib.Circuits.Matching.hasMatchingOfSize_iff_exists_edgeFinset`,
  `Cslib.Circuits.Matching.hasMatchingOfSize_half_iff_exists_isPerfectMatching`: combinatorial
  characterizations of `HasMatchingOfSize`.
* `Cslib.Circuits.monotone_perfectMatching`, `Cslib.Circuits.monotone_kMatching`,
  `Cslib.Circuits.monotone_bipartiteKMatching`: monotonicity of matching functions.
* `Cslib.Circuits.le_mul_ecomplexity_perfectMatching_add`,
  `Cslib.Circuits.Monotone.le_mul_eformulaDepth_perfectMatching_add`,
  `Cslib.Circuits.Monotone.le_mul_depth_circuit_perfectMatching_add`,
  `Cslib.Circuits.Monotone.two_pow_lt_leafSize_perfectMatching`,
  `Cslib.Circuits.Monotone.two_pow_le_size_perfectMatching`: Raz–Wigderson `Ω(n)` monotone depth
  and `2 ^ Ω(n)` monotone formula size lower bounds for general-graph perfect matching.
* `Cslib.Circuits.le_mul_ecomplexity_kMatching_add`,
  `Cslib.Circuits.Monotone.le_mul_eformulaDepth_kMatching_add`,
  `Cslib.Circuits.Monotone.le_mul_depth_circuit_kMatching_add`,
  `Cslib.Circuits.Monotone.two_pow_lt_leafSize_kMatching`: `Ω(k)` monotone depth and `2 ^ Ω(k)`
  monotone formula leaf-size lower bounds for general-graph `k`-matching (`2 * k ≤ N`).
* `Cslib.Circuits.Monotone.le_mul_depth_circuit_bipartitePerfectMatching_add`,
  `Cslib.Circuits.Monotone.two_pow_lt_leafSize_bipartitePerfectMatching`,
  `Cslib.Circuits.Monotone.le_mul_eformulaDepth_bipartiteKMatching_add`,
  `Cslib.Circuits.Monotone.le_mul_depth_circuit_bipartiteKMatching_add`,
  `Cslib.Circuits.Monotone.two_pow_lt_leafSize_bipartiteKMatching`: monotone circuit depth and
  exponential formula leaf-size lower bounds for bipartite perfect matching and `k`-matching.
* `Cslib.Complexity.BipartitePerfectMatching.notMem_MonotoneNC`,
  `Cslib.Complexity.BipartitePerfectMatching.notMem_MonotoneNCAll`,
  `Cslib.Complexity.exists_monotone_mem_P_notMem_MonotoneNCAll`: unconditional separation
  `P ⊄ mNC`.

## References

* [R. Raz and A. Wigderson, *Monotone circuits for matching require linear
  depth*][RazWigderson1992]
* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
* [I. Wegener, *Relating monotone formula size and monotone depth of Boolean
  functions*][Wegener1983]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
-/

public section

namespace Cslib.Circuits

open Cslib Cslib.BitString Cslib.BitString.Graph Cslib.Communication Finset
open Cslib.ForMathlib.SimpleGraph.Subgraph (IsMatching.ncard_verts_eq_two_mul)

/-! ### General-graph and bipartite matching functions -/

namespace Matching

variable {V : Type*}

/-- A simple graph `G` has a matching of size at least `k` when some matching subgraph covers at
least `2 * k` vertices (equivalently, contains at least `k` pairwise vertex-disjoint edges). -/
@[expose] def HasMatchingOfSize (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ M : G.Subgraph, M.IsMatching ∧ 2 * k ≤ M.verts.ncard

/-- Adding edges preserves `HasMatchingOfSize`. -/
theorem HasMatchingOfSize.mono {G G' : SimpleGraph V} {k : ℕ} (h : HasMatchingOfSize G k)
    (hle : G ≤ G') : HasMatchingOfSize G' k := by
  obtain ⟨M, hM, hcard⟩ := h
  refine ⟨M.map (SimpleGraph.Hom.ofLE hle), hM.map_ofLE hle, ?_⟩
  simpa [SimpleGraph.Subgraph.map_verts] using hcard

/-- Every graph has a matching of size `0` (the empty subgraph `⊥`). -/
theorem hasMatchingOfSize_zero (G : SimpleGraph V) : HasMatchingOfSize G 0 :=
  ⟨⊥, fun _ hv => False.elim hv, by simp⟩

/-- On a finite vertex type, `HasMatchingOfSize G k` holds if and only if `G` contains a finset of
`k` pairwise vertex-disjoint edges. -/
theorem hasMatchingOfSize_iff_exists_edgeFinset [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    HasMatchingOfSize G k ↔
      ∃ E : Finset (Sym2 V), E.card = k ∧ (∀ e ∈ E, e ∈ G.edgeSet) ∧
        (E : Set (Sym2 V)).Pairwise fun e₁ e₂ => ∀ v, v ∈ e₁ → v ∉ e₂ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨M, hM, hcard⟩
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq (show k ≤ M.edgeSet.toFinset.card by
      have := IsMatching.ncard_verts_eq_two_mul hM
      rw [← Set.ncard_eq_toFinset_card']
      omega)
    refine ⟨E, hEcard, fun e he => M.edgeSet_subset (Set.mem_toFinset.mp (hEsub he)),
      fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ => ?_⟩
    obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
    obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
    exact hne (congrArg (s(v, ·))
      (hM.eq_of_adj_left (Set.mem_toFinset.mp (hEsub he₁)) (Set.mem_toFinset.mp (hEsub he₂))))
  · rintro ⟨E, hEcard, hEsub, hEdisj⟩
    let M : G.Subgraph :=
      { verts := {v | ∃ e ∈ E, v ∈ e}
        Adj := fun u v => s(u, v) ∈ E
        adj_sub := fun h => hEsub _ h
        edge_vert := fun h => ⟨s(_, _), h, Sym2.mem_mk_left _ _⟩
        symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩ }
    have hM : M.IsMatching := by
      rintro v ⟨e, he, hv⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact ⟨w, he, fun u hu => by_contra fun hne => hEdisj hu he
        (fun heq => (Sym2.eq_iff.mp heq).elim (fun h => hne h.2)
          fun h => G.loopless.irrefl v (h.2 ▸ hEsub s(v, u) hu))
        v (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)⟩
    have hedge : M.edgeSet = (E : Set (Sym2 V)) := Set.ext fun e => e.ind fun _ _ => Iff.rfl
    exact ⟨M, hM, by rw [IsMatching.ncard_verts_eq_two_mul hM, hedge, Set.ncard_coe_finset, hEcard]⟩

/-- On a vertex type of size `2 * n`, having a matching of size `n` is equivalent to having a
perfect matching. -/
theorem hasMatchingOfSize_half_iff_exists_isPerfectMatching [Fintype V] {n : ℕ}
    (hV : Fintype.card V = 2 * n) (G : SimpleGraph V) :
    HasMatchingOfSize G n ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  exact ⟨fun ⟨M, hM, hcard⟩ => ⟨M, hM, fun v =>
      (Set.eq_of_subset_of_ncard_le (Set.subset_univ M.verts)
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hV]; exact hcard)
        Set.finite_univ).symm ▸ Set.mem_univ v⟩,
    fun ⟨M, hM, hspan⟩ =>
      ⟨M, hM, by rw [hspan.verts_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card, hV]⟩⟩

end Matching

private theorem monotone_of_eq_true {n : ℕ} {f : BooleanFunction n}
    (h : ∀ ⦃x y : BitString n⦄, x ≤ y → f x = true → f y = true) : Monotone f := by
  intro x y hxy
  cases hx : f x
  · exact Bool.false_le _
  · rw [h hxy hx]

/-- **General-graph perfect matching** on `n` labelled vertices: given `n.choose 2` edge bits,
returns `true` iff `BitString.Graph.graph x` has a perfect matching. -/
noncomputable def perfectMatching (n : ℕ) : BooleanFunction (edgeCount n) :=
  fun x => @decide (∃ M : (graph x).Subgraph, M.IsPerfectMatching) (Classical.propDecidable _)

/-- `perfectMatching n x = true` iff `graph x` has a perfect matching. -/
theorem perfectMatching_eq_true_iff {n : ℕ} (x : BitString (edgeCount n)) :
    perfectMatching n x = true ↔ ∃ M : (graph x).Subgraph, M.IsPerfectMatching := by
  simp [perfectMatching]

/-- General-graph perfect matching is monotone: adding edges keeps a perfect matching. -/
theorem monotone_perfectMatching (n : ℕ) : Monotone (perfectMatching n) :=
  monotone_of_eq_true fun _ _ hxy hx =>
    let ⟨M, hM, hspan⟩ := (perfectMatching_eq_true_iff _).mp hx
    let hle := graph_mono fun i hi => Bool.eq_true_of_true_le (hi ▸ hxy i)
    (perfectMatching_eq_true_iff _).mpr ⟨M.map (SimpleGraph.Hom.ofLE hle), hM.map_ofLE hle,
      fun v => by simpa [SimpleGraph.Subgraph.map_verts] using hspan v⟩

/-- No graph on an odd number of vertices has a perfect matching. -/
theorem perfectMatching_eq_false_of_odd {n : ℕ} (hn : Odd n) (x : BitString (edgeCount n)) :
    perfectMatching n x = false :=
  Bool.eq_false_iff.mpr fun h => by
    obtain ⟨M, hM⟩ := (perfectMatching_eq_true_iff x).mp h
    exact Nat.not_even_iff_odd.mpr hn (by simpa only [Fintype.card_fin] using hM.even_card)

/-- **General-graph `k`-matching** on `n` labelled vertices: given `n.choose 2` edge bits, returns
`true` iff `BitString.Graph.graph x` has a matching of at least `k` edges. -/
noncomputable def kMatching (n k : ℕ) : BooleanFunction (edgeCount n) :=
  fun x => @decide (Matching.HasMatchingOfSize (graph x) k) (Classical.propDecidable _)

/-- `kMatching n k x = true` iff `graph x` has a matching of at least `k` edges. -/
theorem kMatching_eq_true_iff {n k : ℕ} (x : BitString (edgeCount n)) :
    kMatching n k x = true ↔ Matching.HasMatchingOfSize (graph x) k := by
  simp [kMatching]

/-- General-graph `k`-matching is monotone. -/
theorem monotone_kMatching (n k : ℕ) : Monotone (kMatching n k) :=
  monotone_of_eq_true fun _ _ hxy hx =>
    (kMatching_eq_true_iff _).mpr <|
      ((kMatching_eq_true_iff _).mp hx).mono
        (graph_mono fun i hi => Bool.eq_true_of_true_le (hi ▸ hxy i))

/-- On `2 * n` vertices, `n`-matching coincides with perfect matching. -/
theorem kMatching_two_mul_eq_perfectMatching (n : ℕ) :
    kMatching (2 * n) n = perfectMatching (2 * n) := by
  funext x
  rw [Bool.eq_iff_iff, kMatching_eq_true_iff, perfectMatching_eq_true_iff]
  exact Matching.hasMatchingOfSize_half_iff_exists_isPerfectMatching (Fintype.card_fin (2 * n)) _

/-- Every graph has a `0`-matching. -/
theorem kMatching_zero_eq_true (n : ℕ) (x : BitString (edgeCount n)) :
    kMatching n 0 x = true :=
  (kMatching_eq_true_iff x).mpr (Matching.hasMatchingOfSize_zero _)

/-- No `n`-vertex graph has a `k`-matching when `n < 2 * k`. -/
theorem kMatching_eq_false_of_lt {n k : ℕ} (h : n < 2 * k) (x : BitString (edgeCount n)) :
    kMatching n k x = false :=
  Bool.eq_false_iff.mpr fun hx => by
    obtain ⟨M, -, hcard⟩ := (kMatching_eq_true_iff x).mp hx
    have hle : M.verts.ncard ≤ n := by
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ M.verts)
    omega

/-- **Bipartite `k`-matching** on `K_{n,n}`: given `n * n` edge bits, returns `true` iff the
bipartite graph contains a matching of `k` edges. -/
@[expose] def bipartiteKMatching (n k : ℕ) : BooleanFunction (n * n) :=
  fun x => decide (∃ E : Finset (Fin n × Fin n),
    E.card = k ∧ BipartiteMatching.IsMatching E ∧ BipartiteMatching.Contains x E)

/-- `bipartiteKMatching n k x = true` iff `x` contains a matching of `k` edges. -/
theorem bipartiteKMatching_eq_true_iff {n k : ℕ} (x : BitString (n * n)) :
    bipartiteKMatching n k x = true ↔
      ∃ E : Finset (Fin n × Fin n),
        E.card = k ∧ BipartiteMatching.IsMatching E ∧ BipartiteMatching.Contains x E := by
  simp [bipartiteKMatching]

/-- Bipartite `k`-matching is monotone. -/
theorem monotone_bipartiteKMatching (n k : ℕ) : Monotone (bipartiteKMatching n k) :=
  monotone_of_eq_true fun _ _ hxy hx =>
    let ⟨E, hcard, hmatch, hcont⟩ := (bipartiteKMatching_eq_true_iff _).mp hx
    (bipartiteKMatching_eq_true_iff _).mpr
      ⟨E, hcard, hmatch, fun e he => Bool.eq_true_of_true_le (hcont e he ▸ hxy _)⟩

/-- On `K_{n,n}`, `n`-matching coincides with `bipartitePerfectMatching n`. -/
theorem bipartiteKMatching_self (n : ℕ) :
    bipartiteKMatching n n = bipartitePerfectMatching n := by
  funext x
  rw [Bool.eq_iff_iff, bipartiteKMatching_eq_true_iff, bipartitePerfectMatching, decide_eq_true_iff]
  constructor
  · rintro ⟨E, hcard, hmatch, hcont⟩
    have himg : E.image Prod.fst = Finset.univ := Finset.eq_univ_of_card _ <| by
      rw [Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ h => hmatch e₁ h₁ e₂ h₂ (Or.inl h), hcard,
        Fintype.card_fin]
    have hex : ∀ u : Fin n, ∃ v : Fin n, (u, v) ∈ E := fun u => by
      obtain ⟨⟨_, v⟩, huv, hv⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_univ u)
      exact ⟨v, hv ▸ huv⟩
    choose f hf using hex
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun u₁ u₂ heq =>
        (Prod.mk.inj (hmatch _ (hf u₁) _ (hf u₂) (Or.inr heq))).1),
      fun u => hcont (u, f u) (hf u)⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨Finset.univ.image fun u : Fin n => (u, σ u),
      by rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ,
        Fintype.card_fin], fun _ h₁ _ h₂ h => ?_, fun _ he => ?_⟩
    · rcases Finset.mem_image.mp h₁, Finset.mem_image.mp h₂ with ⟨⟨u₁, -, rfl⟩, ⟨u₂, -, rfl⟩⟩
      exact congrArg (fun u => (u, σ u)) (h.elim id fun h2 => σ.injective h2)
    · rcases Finset.mem_image.mp he with ⟨u, -, rfl⟩
      exact hσ u

/-! ### Embedding `K_{k,k}` into general graphs and larger bipartite graphs -/

/-- Coordinate map embedding `K_{k,k}` onto vertices `{0, …, k - 1}` (left) and
`{k, …, 2 * k - 1}` (right) of a general graph on `N` vertices (`2 * k ≤ N`). Intra-part edges and
edges incident to vertices `≥ 2 * k` map to `none` (filled with `false`). -/
private noncomputable def bipartiteEmbedMap (N k : ℕ) :
    Fin (edgeCount N) → Option (Fin (k * k)) := fun idx =>
  Sym2.lift
    ⟨fun u v : Fin N =>
      if h : u.val < k ∧ k ≤ v.val ∧ v.val < 2 * k then
        some (finProdFinEquiv (⟨u.val, h.1⟩, ⟨v.val - k, by omega⟩))
      else if h' : v.val < k ∧ k ≤ u.val ∧ u.val < 2 * k then
        some (finProdFinEquiv (⟨v.val, h'.1⟩, ⟨u.val - k, by omega⟩))
      else none,
      fun u v => by
        by_cases h₁ : u.val < k ∧ k ≤ v.val ∧ v.val < 2 * k
        · simp [h₁, show ¬(v.val < k ∧ k ≤ u.val ∧ u.val < 2 * k) by omega]
        · by_cases h₂ : v.val < k ∧ k ≤ u.val ∧ u.val < 2 * k <;> simp [h₁, h₂]⟩
    ((edgeEquiv N).symm idx).val

/-- Embedding of `x : BitString (k * k)` as a general simple graph on `N` vertices (`2 * k ≤ N`). -/
private noncomputable def bipartiteEmbedK (N k : ℕ)
    (x : BitString (k * k)) : BitString (edgeCount N) :=
  fun j => match bipartiteEmbedMap N k j with | some i => x i | none => false

/-- Adjacency characterization of `graph (bipartiteEmbedK N k x)`. -/
private theorem graph_bipartiteEmbedK_adj {N k : ℕ}
    (x : BitString (k * k)) (u v : Fin N) :
    (graph (bipartiteEmbedK N k x)).Adj u v ↔
      (∃ (hu : u.val < k) (hv₁ : k ≤ v.val) (hv₂ : v.val < 2 * k),
        BipartiteMatching.graph x (⟨u.val, hu⟩, ⟨v.val - k, by omega⟩) = true) ∨
      (∃ (hv : v.val < k) (hu₁ : k ≤ u.val) (hu₂ : u.val < 2 * k),
        BipartiteMatching.graph x (⟨v.val, hv⟩, ⟨u.val - k, by omega⟩) = true) := by
  by_cases huv : u = v
  · subst huv
    simp only [SimpleGraph.irrefl, false_iff, not_or, not_exists]
    exact ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega⟩
  · rw [graph_adj huv]
    simp only [bipartiteEmbedK, bipartiteEmbedMap, Equiv.symm_apply_apply, edge, Sym2.lift_mk]
    split_ifs with h₁ h₂
    · exact ⟨fun hx => .inl ⟨h₁.1, h₁.2.1, h₁.2.2, hx⟩,
        fun h => h.elim (fun ⟨_, _, _, hx⟩ => hx) fun ⟨_, _, _, _⟩ => by omega⟩
    · exact ⟨fun hx => .inr ⟨h₂.1, h₂.2.1, h₂.2.2, hx⟩,
        fun h => h.elim (fun ⟨a, b, c, _⟩ => (h₁ ⟨a, b, c⟩).elim) fun ⟨_, _, _, hx⟩ => hx⟩
    · exact ⟨False.elim,
        fun h => h.elim (fun ⟨a, b, c, _⟩ => h₁ ⟨a, b, c⟩) fun ⟨a, b, c, _⟩ => h₂ ⟨a, b, c⟩⟩

private theorem hasPerfectMatching_of_hasMatchingOfSize_bipartiteEmbedK {N k : ℕ} (hk : 2 * k ≤ N)
    {x : BitString (k * k)} (h : Matching.HasMatchingOfSize (graph (bipartiteEmbedK N k x)) k) :
    BipartiteMatching.HasPerfectMatching (BipartiteMatching.graph x) := by
  obtain ⟨M, hM, hcard⟩ := h
  have hsub : M.verts ⊆ Set.range (Fin.castLE hk) := fun v hv => by
    obtain ⟨w, hvw, -⟩ := hM hv
    rcases (graph_bipartiteEmbedK_adj x v w).mp (M.adj_sub hvw) with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
      exact ⟨⟨v.val, by omega⟩, Fin.ext rfl⟩
  have hverts : M.verts = Set.range (Fin.castLE hk) := Set.eq_of_subset_of_ncard_le hsub <| by
    rw [Set.ncard_range_of_injective (Fin.castLE_injective hk), Nat.card_fin]
    exact hcard
  have hex : ∀ i : Fin k, ∃ j : Fin k,
      M.Adj ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ ∧ BipartiteMatching.graph x (i, j) = true :=
    fun i => by
      obtain ⟨w, hvw, -⟩ := hM (by rw [hverts]; exact ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩)
      rcases (graph_bipartiteEmbedK_adj x ⟨i.val, by omega⟩ w).mp (M.adj_sub hvw) with
        ⟨_, hw₁, hw₂, hx⟩ | ⟨_, hu₁, _, _⟩
      · exact ⟨⟨w.val - k, by omega⟩, by rwa [show (⟨k + (w.val - k), by omega⟩ : Fin N) = w from
          Fin.ext (by dsimp only; omega)], hx⟩
      · exact absurd hu₁ (not_le.mpr i.isLt)
  choose f hfM hfx using hex
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i₁ i₂ heq =>
      Fin.ext (Fin.mk.inj (hM.eq_of_adj_right (by simpa only [heq] using hfM i₁) (hfM i₂)))), hfx⟩

private theorem hasMatchingOfSize_bipartiteEmbedK_of_hasPerfectMatching {N k : ℕ} (hk : 2 * k ≤ N)
    {x : BitString (k * k)} (h : BipartiteMatching.HasPerfectMatching (BipartiteMatching.graph x)) :
    Matching.HasMatchingOfSize (graph (bipartiteEmbedK N k x)) k := by
  obtain ⟨σ, hσ⟩ := h
  rw [Matching.hasMatchingOfSize_iff_exists_edgeFinset]
  let mkE (i : Fin k) : Sym2 (Fin N) := s(⟨i.val, by omega⟩, ⟨k + (σ i).val, by omega⟩)
  refine ⟨Finset.univ.image mkE,
    by rw [Finset.card_image_of_injective _ fun i₁ i₂ heq => (Sym2.eq_iff.mp heq).elim
        (fun h => Fin.ext (Fin.mk.inj h.1)) fun h => by have := Fin.mk.inj h.1; omega,
      Finset.card_univ, Fintype.card_fin],
    fun _ he => ?_, fun _ h₁ _ h₂ hne v hv₁ hv₂ => ?_⟩
  · rcases Finset.mem_image.mp he with ⟨i, -, rfl⟩
    rw [SimpleGraph.mem_edgeSet, graph_bipartiteEmbedK_adj]
    exact Or.inl ⟨i.isLt, by dsimp only; omega, by dsimp only; omega,
      by simpa only [Nat.add_sub_cancel_left, Fin.eta] using hσ i⟩
  · rcases Finset.mem_image.mp h₁, Finset.mem_image.mp h₂ with ⟨⟨i₁, -, rfl⟩, ⟨i₂, -, rfl⟩⟩
    simp only [mkE, Sym2.mem_iff] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h' | h'
    · exact hne (congrArg mkE (Fin.ext (Fin.mk.inj h')))
    · exact absurd (Fin.mk.inj h') (by omega)
    · exact absurd (Fin.mk.inj h') (by omega)
    · exact hne (congrArg mkE (σ.injective (Fin.ext (by have := Fin.mk.inj h'; omega))))

/-- The general-graph `k`-matching function on `bipartiteEmbedK N k x` equals
`bipartitePerfectMatching k x`. -/
private theorem kMatching_bipartiteEmbedK {N k : ℕ} (hk : 2 * k ≤ N)
    (x : BitString (k * k)) :
    kMatching N k (bipartiteEmbedK N k x) = bipartitePerfectMatching k x := by
  rw [Bool.eq_iff_iff, kMatching_eq_true_iff, bipartitePerfectMatching, decide_eq_true_iff]
  exact ⟨hasPerfectMatching_of_hasMatchingOfSize_bipartiteEmbedK hk,
    hasMatchingOfSize_bipartiteEmbedK_of_hasPerfectMatching hk⟩

/-- Coordinate map embedding `K_{k,k}` into the top-left `k × k` block of `K_{n,n}` (`k ≤ n`). -/
private def bipartiteEmbedSquareMap (n k : ℕ) :
    Fin (n * n) → Option (Fin (k * k)) := fun idx =>
  let p := finProdFinEquiv.symm idx
  if h : p.1.val < k ∧ p.2.val < k then
    some (finProdFinEquiv (⟨p.1.val, h.1⟩, ⟨p.2.val, h.2⟩))
  else none

private def bipartiteEmbedSquare (n k : ℕ) (x : BitString (k * k)) : BitString (n * n) :=
  fun j => match bipartiteEmbedSquareMap n k j with | some i => x i | none => false

private theorem bipartiteEmbedSquare_eq_true_iff {n k : ℕ} (x : BitString (k * k)) (u v : Fin n) :
    bipartiteEmbedSquare n k x (finProdFinEquiv (u, v)) = true ↔
      ∃ (hu : u.val < k) (hv : v.val < k),
        BipartiteMatching.graph x (⟨u.val, hu⟩, ⟨v.val, hv⟩) = true := by
  simp only [bipartiteEmbedSquare, bipartiteEmbedSquareMap, Equiv.symm_apply_apply,
    BipartiteMatching.graph]
  by_cases h : u.val < k ∧ v.val < k
  · simp [h]
  · simp only [h, ↓reduceDIte, Bool.false_eq_true, false_iff, not_exists]
    exact fun hu hv _ => h ⟨hu, hv⟩

private theorem hasPerfectMatching_of_bipartiteKMatching_embedSquare {n k : ℕ}
    {x : BitString (k * k)} (h : bipartiteKMatching n k (bipartiteEmbedSquare n k x) = true) :
    bipartitePerfectMatching k x = true := by
  obtain ⟨E, hcard, hmatch, hcont⟩ := (bipartiteKMatching_eq_true_iff _).mp h
  have hlt (e : {e // e ∈ E}) : e.val.1.val < k ∧ e.val.2.val < k := by
    obtain ⟨hu, hv, _⟩ :=
      (bipartiteEmbedSquare_eq_true_iff x e.val.1 e.val.2).mp (hcont e.val e.property)
    exact ⟨hu, hv⟩
  let toK (e : {e // e ∈ E}) : Fin k × Fin k := (⟨e.val.1.val, (hlt e).1⟩, ⟨e.val.2.val, (hlt e).2⟩)
  rw [← bipartiteKMatching_self k, bipartiteKMatching_eq_true_iff]
  refine ⟨E.attach.image toK,
    by rw [Finset.card_image_of_injective _ fun ⟨⟨u₁, v₁⟩, _⟩ ⟨⟨u₂, v₂⟩, _⟩ heq => by
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Subtype.ext (Prod.ext (Fin.ext (Fin.mk.inj h1)) (Fin.ext (Fin.mk.inj h2))),
      Finset.card_attach, hcard],
    fun _ he₁ _ he₂ heq => ?_, fun _ he => ?_⟩
  · rcases Finset.mem_image.mp he₁, Finset.mem_image.mp he₂ with
      ⟨⟨⟨⟨u₁, v₁⟩, h₁⟩, -, rfl⟩, ⟨⟨⟨u₂, v₂⟩, h₂⟩, -, rfl⟩⟩
    rcases Prod.mk.inj (hmatch _ h₁ _ h₂
      (heq.imp (fun h => Fin.ext (Fin.mk.inj h)) fun h => Fin.ext (Fin.mk.inj h))) with ⟨rfl, rfl⟩
    rfl
  · rcases Finset.mem_image.mp he with ⟨⟨⟨u, v⟩, hmem⟩, -, rfl⟩
    obtain ⟨_, _, hx⟩ := (bipartiteEmbedSquare_eq_true_iff x u v).mp (hcont (u, v) hmem)
    exact hx

/-- The bipartite `k`-matching function on the top-left `k × k` embedding equals
`bipartitePerfectMatching k x`. -/
private theorem bipartiteKMatching_bipartiteEmbedSquare {n k : ℕ} (hk : k ≤ n)
    (x : BitString (k * k)) :
    bipartiteKMatching n k (bipartiteEmbedSquare n k x) = bipartitePerfectMatching k x := by
  rw [Bool.eq_iff_iff]
  refine ⟨hasPerfectMatching_of_bipartiteKMatching_embedSquare, fun hx => ?_⟩
  obtain ⟨σ, hσ⟩ := (by simpa only [bipartitePerfectMatching, decide_eq_true_iff] using hx :
    BipartiteMatching.HasPerfectMatching (BipartiteMatching.graph x))
  rw [bipartiteKMatching_eq_true_iff]
  refine ⟨Finset.univ.image fun i : Fin k => (⟨i.val, by omega⟩, ⟨(σ i).val, by omega⟩),
    by rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (Fin.mk.inj (Prod.mk.inj h).1)),
      Finset.card_univ, Fintype.card_fin],
    fun _ h₁ _ h₂ h => ?_, fun _ he => ?_⟩
  · rcases Finset.mem_image.mp h₁, Finset.mem_image.mp h₂ with ⟨⟨i₁, -, rfl⟩, ⟨i₂, -, rfl⟩⟩
    rw [h.elim (fun h1 => Fin.ext (Fin.mk.inj h1)) fun h2 => σ.injective (Fin.ext (Fin.mk.inj h2))]
  · rcases Finset.mem_image.mp he with ⟨i, -, rfl⟩
    exact (bipartiteEmbedSquare_eq_true_iff x _ _).mpr ⟨i.isLt, (σ i).isLt, hσ i⟩

/-! ### Raz–Wigderson lower bounds for general-graph `k`-matching and perfect matching -/

private theorem proj_false_apply {m N : ℕ} {g : BooleanFunction N} {f : BooleanFunction m}
    (π : Fin N → Option (Fin m)) (e : BitString m → BitString N)
    (he : ∀ x j, e x j = (π j).elim false x) (hg : ∀ x, g (e x) = f x) (x : BitString m) :
    g (fun j => match π j with | some i => x i | none => (fun _ => false) j) = f x := by
  convert hg x using 2
  funext j
  rw [he x j]
  cases π j <;> rfl

private theorem bipartitePerfectMatching_eformulaDepth_of_proj {m k : ℕ} {g : BooleanFunction m}
    (π : Fin m → Option (Fin (k * k))) (e : BitString (k * k) → BitString m)
    (he : ∀ x j, e x j = (π j).elim false x) (hg : ∀ x, g (e x) = bipartitePerfectMatching k x) :
    (k : ℕ∞) ≤ 2 ^ 13 * Monotone.eformulaDepth g + 2 ^ 14 :=
  (Monotone.le_mul_eformulaDepth_bipartitePerfectMatching_add k).trans
    (add_le_add (mul_le_mul_right
      (Monotone.eformulaDepth_le_of_projection π (fun _ => false) (proj_false_apply π e he hg))
      (2 ^ 13)) le_rfl)

/-- **Raz–Wigderson monotone Karchmer–Wigderson lower bound for general-graph `k`-matching**
[RazWigderson1992]: on an `N`-vertex simple graph with `2 * k ≤ N`, the monotone Karchmer–Wigderson
game of `kMatching N k` needs at least `(k - 2 ^ 14) / 2 ^ 13` bits. -/
theorem le_mul_ecomplexity_kMatching_add {N k : ℕ} (hk : 2 * k ≤ N) :
    (k : ℕ∞) ≤ 2 ^ 13 * Protocol.ecomplexity ExceedsAt {x | kMatching N k x = true}
      {y | kMatching N k y = false} + 2 ^ 14 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  have : NeZero (k * k) := ⟨Nat.mul_ne_zero hkpos.ne' hkpos.ne'⟩
  exact (le_mul_ecomplexity_bipartitePerfectMatching_add k).trans
    (add_le_add (mul_le_mul_right
      (ecomplexity_kw_le_of_projection (bipartiteEmbedMap N k) (fun _ => false)
        (proj_false_apply (bipartiteEmbedMap N k) (bipartiteEmbedK N k)
          (fun x j => by cases h : bipartiteEmbedMap N k j <;> simp [bipartiteEmbedK, h])
          (kMatching_bipartiteEmbedK hk))) (2 ^ 13)) le_rfl)

/-- **Raz–Wigderson monotone Karchmer–Wigderson lower bound for general-graph perfect matching**
[RazWigderson1992]: on `2 * n` vertices, the monotone Karchmer–Wigderson game of
`perfectMatching (2 * n)` needs at least `(n - 2 ^ 14) / 2 ^ 13` bits. -/
theorem le_mul_ecomplexity_perfectMatching_add (n : ℕ) :
    (n : ℕ∞) ≤ 2 ^ 13 * Protocol.ecomplexity ExceedsAt {x | perfectMatching (2 * n) x = true}
      {y | perfectMatching (2 * n) y = false} + 2 ^ 14 := by
  simpa only [kMatching_two_mul_eq_perfectMatching] using
    le_mul_ecomplexity_kMatching_add (N := 2 * n) (k := n) le_rfl

namespace Monotone

/-- **Raz–Wigderson monotone formula depth lower bound for general-graph `k`-matching**
[RazWigderson1992]: for `2 * k ≤ N`, every monotone formula computing `kMatching N k` has AND/OR
depth at least `(k - 2 ^ 14) / 2 ^ 13`. -/
theorem le_mul_eformulaDepth_kMatching_add {N k : ℕ} (hk : 2 * k ≤ N) :
    (k : ℕ∞) ≤ 2 ^ 13 * eformulaDepth (kMatching N k) + 2 ^ 14 :=
  bipartitePerfectMatching_eformulaDepth_of_proj (bipartiteEmbedMap N k) (bipartiteEmbedK N k)
    (fun x j => by cases h : bipartiteEmbedMap N k j <;> simp [bipartiteEmbedK, h])
    (kMatching_bipartiteEmbedK hk)

/-- **Raz–Wigderson monotone formula depth lower bound for general-graph perfect matching**
[RazWigderson1992]: on `2 * n` vertices, every monotone formula computing `perfectMatching (2 * n)`
has AND/OR depth at least `(n - 2 ^ 14) / 2 ^ 13`. -/
theorem le_mul_eformulaDepth_perfectMatching_add (n : ℕ) :
    (n : ℕ∞) ≤ 2 ^ 13 * eformulaDepth (perfectMatching (2 * n)) + 2 ^ 14 := by
  simpa only [kMatching_two_mul_eq_perfectMatching] using
    le_mul_eformulaDepth_kMatching_add (N := 2 * n) (k := n) le_rfl

/-- **Raz–Wigderson monotone circuit depth lower bound for general-graph `k`-matching**
[RazWigderson1992]: for `2 * k ≤ N`, every monotone circuit computing `kMatching N k` has depth
`C.depth` at least `(k - 2 ^ 14) / 2 ^ 13`. -/
theorem le_mul_depth_circuit_kMatching_add {N k : ℕ} (hk : 2 * k ≤ N)
    (C : Circuit signature (edgeCount N) 1)
    (hC : C.Computes interpretation (single (kMatching N k))) :
    k ≤ 2 ^ 13 * C.depth + 2 ^ 14 := by
  exact_mod_cast (le_mul_eformulaDepth_kMatching_add hk).trans
    (add_le_add (mul_le_mul_right (eformulaDepth_le_circuit_depth C hC) (2 ^ 13)) le_rfl)

/-- **Raz–Wigderson monotone circuit depth lower bound for general-graph perfect matching**
[RazWigderson1992]: every monotone circuit computing `perfectMatching (2 * n)` has depth at least
`(n - 2 ^ 14) / 2 ^ 13`. -/
theorem le_mul_depth_circuit_perfectMatching_add (n : ℕ)
    (C : Circuit signature (edgeCount (2 * n)) 1)
    (hC : C.Computes interpretation (single (perfectMatching (2 * n)))) :
    n ≤ 2 ^ 13 * C.depth + 2 ^ 14 := by
  rw [← kMatching_two_mul_eq_perfectMatching] at hC
  exact le_mul_depth_circuit_kMatching_add le_rfl C hC

/-- **Exponential `2 ^ Ω(k)` monotone formula leaf-size lower bound for general-graph `k`-matching**
[RazWigderson1992], [Spira1971], [Wegener1983]. -/
theorem two_pow_lt_leafSize_kMatching {N k : ℕ} (hk : 2 * k ≤ N) (hk' : 2 ^ 14 < k)
    {F : Formula signature (edgeCount N)} (hF : F.Computes interpretation (kMatching N k)) :
    2 ^ ((k - 2 ^ 14 - 1) / 2 ^ 15) < F.leafSize :=
  two_pow_lt_leafSize_of_eformulaDepth (le_mul_eformulaDepth_kMatching_add hk) hk' hF

/-- **Exponential `2 ^ Ω(n)` monotone formula leaf-size lower bound for general-graph perfect
matching** [RazWigderson1992], [Spira1971], [Wegener1983]: for every `n > 2 ^ 14`, every monotone
formula computing `perfectMatching (2 * n)` has more than `2 ^ ((n - 2 ^ 14 - 1) / 2 ^ 15)` input
leaves. -/
theorem two_pow_lt_leafSize_perfectMatching {n : ℕ} (hn : 2 ^ 14 < n)
    {F : Formula signature (edgeCount (2 * n))}
    (hF : F.Computes interpretation (perfectMatching (2 * n))) :
    2 ^ ((n - 2 ^ 14 - 1) / 2 ^ 15) < F.leafSize :=
  two_pow_lt_leafSize_of_eformulaDepth (le_mul_eformulaDepth_perfectMatching_add n) hn hF

/-- **Exponential `2 ^ Ω(n)` monotone formula gate-size lower bound for general-graph perfect
matching** [RazWigderson1992], [Spira1971], [Wegener1983]. -/
theorem two_pow_le_size_perfectMatching {n : ℕ} (hn : 2 ^ 14 < n)
    {F : Formula signature (edgeCount (2 * n))}
    (hF : F.Computes interpretation (perfectMatching (2 * n))) :
    2 ^ ((n - 2 ^ 14 - 1) / 2 ^ 15) ≤ F.size := by
  have := two_pow_lt_leafSize_perfectMatching hn hF
  have := Formula.leafSize_le arity_le_two F
  omega

/-! ### Bipartite perfect matching and `k`-matching circuit depth and formula size bounds -/

/-- **Raz–Wigderson monotone circuit depth lower bound for bipartite perfect matching**
[RazWigderson1992]: every monotone circuit computing `bipartitePerfectMatching n` has depth at least
`(n - 2 ^ 14) / 2 ^ 13`. -/
theorem le_mul_depth_circuit_bipartitePerfectMatching_add (n : ℕ)
    (C : Circuit signature (n * n) 1)
    (hC : C.Computes interpretation (single (bipartitePerfectMatching n))) :
    n ≤ 2 ^ 13 * C.depth + 2 ^ 14 := by
  exact_mod_cast (le_mul_eformulaDepth_bipartitePerfectMatching_add n).trans
    (add_le_add (mul_le_mul_right (eformulaDepth_le_circuit_depth C hC) (2 ^ 13)) le_rfl)

/-- **Exponential `2 ^ Ω(n)` monotone formula leaf-size lower bound for bipartite perfect matching**
[RazWigderson1992], [Spira1971], [Wegener1983]. -/
theorem two_pow_lt_leafSize_bipartitePerfectMatching {n : ℕ} (hn : 2 ^ 14 < n)
    {F : Formula signature (n * n)}
    (hF : F.Computes interpretation (bipartitePerfectMatching n)) :
    2 ^ ((n - 2 ^ 14 - 1) / 2 ^ 15) < F.leafSize :=
  two_pow_lt_leafSize_of_eformulaDepth (le_mul_eformulaDepth_bipartitePerfectMatching_add n) hn hF

/-- **Raz–Wigderson monotone formula depth lower bound for bipartite `k`-matching** (`k ≤ n`). -/
theorem le_mul_eformulaDepth_bipartiteKMatching_add {n k : ℕ} (hk : k ≤ n) :
    (k : ℕ∞) ≤ 2 ^ 13 * eformulaDepth (bipartiteKMatching n k) + 2 ^ 14 :=
  bipartitePerfectMatching_eformulaDepth_of_proj (bipartiteEmbedSquareMap n k)
    (bipartiteEmbedSquare n k)
    (fun x j => by cases h : bipartiteEmbedSquareMap n k j <;> simp [bipartiteEmbedSquare, h])
    (bipartiteKMatching_bipartiteEmbedSquare hk)

/-- **Raz–Wigderson monotone circuit depth lower bound for bipartite `k`-matching** (`k ≤ n`). -/
theorem le_mul_depth_circuit_bipartiteKMatching_add {n k : ℕ} (hk : k ≤ n)
    (C : Circuit signature (n * n) 1)
    (hC : C.Computes interpretation (single (bipartiteKMatching n k))) :
    k ≤ 2 ^ 13 * C.depth + 2 ^ 14 := by
  exact_mod_cast (le_mul_eformulaDepth_bipartiteKMatching_add hk).trans
    (add_le_add (mul_le_mul_right (eformulaDepth_le_circuit_depth C hC) (2 ^ 13)) le_rfl)

/-- **Exponential `2 ^ Ω(k)` monotone formula leaf-size lower bound for bipartite `k`-matching**
(`k ≤ n`, `2 ^ 14 < k`). -/
theorem two_pow_lt_leafSize_bipartiteKMatching {n k : ℕ} (hk : k ≤ n) (hk' : 2 ^ 14 < k)
    {F : Formula signature (n * n)}
    (hF : F.Computes interpretation (bipartiteKMatching n k)) :
    2 ^ ((k - 2 ^ 14 - 1) / 2 ^ 15) < F.leafSize :=
  two_pow_lt_leafSize_of_eformulaDepth (le_mul_eformulaDepth_bipartiteKMatching_add hk) hk' hF

end Monotone

end Cslib.Circuits

/-! ### Unconditional language separation `P ⊄ mNC` -/

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Monotone Turing.MultiTapeTM

namespace BipartitePerfectMatching

/-- **Bipartite perfect matching is outside `mNCⁱ`** for every `i : ℕ` [RazWigderson1992]: on
input length `N = n * n`, monotone circuit depth is `Ω(n) = Ω(√N)`, dominating every
polylogarithmic bound `c * (⌊log₂ N⌋ + 1) ^ i`. -/
theorem notMem_MonotoneNC (i : ℕ) : BipartitePerfectMatching ∉ MonotoneNC i := by
  intro hmem
  obtain ⟨c, _, _, hall⟩ := Boolean.PolylogDepth.mem_iff.1 hmem
  obtain ⟨t, ht⟩ := (by fun_prop : PolynomiallyBounded fun t =>
    (2 ^ 13 * c * 2 ^ i + 2 ^ 14) * (t + 1) ^ i).eventually_lt_two_pow.exists
  obtain ⟨C, hCc, hCd, _⟩ := hall (2 ^ t * 2 ^ t)
  rw [slice_mul_self] at hCc
  have hlog : Nat.log 2 (2 ^ t * 2 ^ t) = 2 * t := by
    rw [← pow_add, ← two_mul, Nat.log_pow one_lt_two]
  have hub : C.depth ≤ c * 2 ^ i * (t + 1) ^ i :=
    (hlog ▸ hCd).trans <|
      (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_left (by omega : 2 * t + 1 ≤ 2 * (t + 1)) i)).trans_eq
      (by rw [mul_pow, mul_assoc])
  have hcomb : 2 ^ t ≤ (2 ^ 13 * c * 2 ^ i + 2 ^ 14) * (t + 1) ^ i :=
    (le_mul_depth_circuit_bipartitePerfectMatching_add (2 ^ t) C hCc).trans <|
      (Nat.add_le_add (Nat.mul_le_mul_left _ hub)
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow i (t + 1) (Nat.succ_pos t)))).trans_eq (by ring)
  omega

/-- **Bipartite perfect matching is outside the entire monotone NC hierarchy `mNC = ⋃ i, mNCⁱ`**
[RazWigderson1992]. -/
theorem notMem_MonotoneNCAll : BipartitePerfectMatching ∉ MonotoneNCAll := by
  simp only [MonotoneNCAll, Set.mem_iUnion, not_exists]
  exact notMem_MonotoneNC

end BipartitePerfectMatching

/-- **Unconditional separation `P ⊄ mNC`** [RazWigderson1992]: there exists a language in `P`
(under the plain bit encoding `encBits`) whose slices are all monotone, yet which lies outside the
entire non-uniform monotone polylogarithmic-depth hierarchy `mNC = ⋃ i, mNCⁱ`, with `Ω(√N)`
monotone circuit depth and `2 ^ Ω(√N)` monotone formula leaf size on every square length `N = n^2`.
-/
theorem exists_monotone_mem_P_notMem_MonotoneNCAll :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ (∀ m, Monotone (L.slice m)) ∧
      L ∉ MonotoneNCAll :=
  ⟨BipartitePerfectMatching, BipartitePerfectMatching.mem_P,
    BipartitePerfectMatching.monotone_slice, BipartitePerfectMatching.notMem_MonotoneNCAll⟩

end Cslib.Complexity
