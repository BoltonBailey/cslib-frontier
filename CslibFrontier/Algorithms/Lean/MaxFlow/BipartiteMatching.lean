/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaxFlow.CapacitatedBipartite
public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import CslibFrontier.Computability.Circuit.BipartiteMatching
public import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Maximum Bipartite Matching and König's Theorem via Network Flows

Formalizes the reduction of **maximum bipartite matching** and **minimum bipartite vertex cover**
to integral `s`-`t` network flow ([FordFulkerson1962], Chapter II, Sections 4–5, Theorem 4.1;
[CLRS2009], Section 26.3, Lemma 26.9, Theorem 26.10 & Corollary 26.11, pp. 732–735), derives
**König's Theorem** ([Koenig1931], pp. 116–119), bridges to
`Cslib.Circuits.BipartiteMatching.HasPerfectMatching`, and provides a pure executable solver via
`edmondsKarpDense`. For the checked Word-RAM running-time bound (`O((m + r)^5)` instructions), see
`CslibFrontier.Algorithms.WordRAM.EdmondsKarp`.

## Model and source mapping

* **Bipartite graph (`G : L × R → Bool`):** edge indicator on finite left/right vertex types `L` and
  `R`, matching the convention of `Cslib.Circuits.BipartiteMatching` on `V × V → Bool`.
* **Unit-capacity flow network (`bipartiteNetwork G`):** adds `BipartiteVertex.source` and
  `BipartiteVertex.sink` with unit-capacity arcs `.source → .left u`, `.left u → .right v` whenever
  `G (u, v) = true`, and `.right v → .sink` ([CLRS2009], Section 26.3, pp. 732–733).
* **Flows ↔ matchings (`matchingToFlow`, `flowToMatching`):** every matching `M` yields an integral
  flow of value `M.card`, and every feasible integral flow `f` on `bipartiteNetwork G` induces a
  matching of cardinality `f.value.toNat` (`(M.card : ℤ) = f.value`; [CLRS2009], Lemma 26.9,
  pp. 733–734).
* **Cuts ↔ vertex covers & König's Theorem (`vertexCoverToCut`, `cutToVertexCover`,
  `exists_maxMatching_eq_minVertexCover`):** every vertex cover `C` yields an `s`-`t` cut of
  capacity `C.size`, and every `s`-`t` cut `S` yields a cover of size at most `cutCapacity S`.
  Combining with `Network.exists_maxFlow_eq_minCut` proves that maximum matching size equals minimum
  vertex cover size ([Koenig1931], pp. 116–119; [FordFulkerson1962], Chapter II, Section 4,
  Theorem 4.1).
* **Pure executable solver (`bipartiteMatching`, `decidePerfectMatching`):** transports
  `bipartiteNetwork G` onto `Fin (2 + (m + r))`, runs `edmondsKarpDense`, and extracts the
  resulting matching and König cover.

## Main definitions

* `Cslib.Algorithms.Lean.MaxFlow.IsMatching`, `IsMaxMatching`: bipartite matchings and maximum
  matchings.
* `Cslib.Algorithms.Lean.MaxFlow.VertexCover`, `IsVertexCover`, `IsMinVertexCover`: bipartite
  vertex covers and minimum vertex covers.
* `Cslib.Algorithms.Lean.MaxFlow.bipartiteNetwork`, `matchingToFlow`,
  `flowToMatching`, `vertexCoverToCut`, `cutToVertexCover`: unit-capacity flow reduction.
* `Cslib.Algorithms.Lean.MaxFlow.BipartiteOutput`, `bipartiteMatching`, `decidePerfectMatching`:
  pure executable solver for maximum bipartite matching, minimum vertex cover, and perfect
  matching decision.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.card_le_size_of_matching_vertexCover`: weak duality (`M.card ≤
  C.size`).
* `Cslib.Algorithms.Lean.MaxFlow.exists_maxMatching_eq_minVertexCover`: **König's Theorem**.
* `Cslib.Algorithms.Lean.MaxFlow.hasPerfectMatching_iff_exists_matching_card` and
  `hasPerfectMatching_iff_exists_flow_value_card`: characterizations of
  `Cslib.Circuits.BipartiteMatching.HasPerfectMatching`.
* `Cslib.Algorithms.Lean.MaxFlow.bipartiteMatching_correct` and
  `decidePerfectMatching_eq_true_iff`: correctness of the pure executable solver.

## References

* [D. König, *Gráfok és mátrixok*][Koenig1931]
* [L. R. Ford, Jr. and D. R. Fulkerson, *Flows in Networks*][FordFulkerson1962]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*][CLRS2009]
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow


/-! ### Bipartite matchings and vertex covers -/

section Definitions

variable {L R : Type*}

/-- `M` is a matching in the bipartite graph `G : L × R → Bool` if every pair in `M` is an edge of
`G` and no two edges in `M` share a left endpoint or a right endpoint. -/
@[expose] def IsMatching (G : L × R → Bool) (M : Finset (L × R)) : Prop :=
  (∀ e ∈ M, G e = true) ∧
    (∀ u v₁ v₂, (u, v₁) ∈ M → (u, v₂) ∈ M → v₁ = v₂) ∧
    (∀ u₁ u₂ v, (u₁, v) ∈ M → (u₂, v) ∈ M → u₁ = u₂)

instance instDecidableIsMatching [DecidableEq L] [DecidableEq R] (G : L × R → Bool)
    (M : Finset (L × R)) : Decidable (IsMatching G M) :=
  decidable_of_iff
    ((∀ e ∈ M, G e = true) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁.2 = e₂.2) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁.1 = e₂.1))
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun u v₁ v₂ m₁ m₂ => h2 (u, v₁) m₁ (u, v₂) m₂ rfl,
        fun u₁ u₂ v m₁ m₂ => h3 (u₁, v) m₁ (u₂, v) m₂ rfl⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1,
        fun e₁ m₁ e₂ m₂ hu => h2 e₁.1 e₁.2 e₂.2 m₁ (by rcases e₂ with ⟨_, _⟩; exact hu ▸ m₂),
        fun e₁ m₁ e₂ m₂ hv => h3 e₁.1 e₂.1 e₁.2 m₁ (by rcases e₂ with ⟨_, _⟩; exact hv ▸ m₂)⟩⟩

/-- Left-endpoint projection is injective on a matching. -/
theorem IsMatching.injOn_fst {G : L × R → Bool} {M : Finset (L × R)} (hM : IsMatching G M) :
    Set.InjOn Prod.fst (M : Set (L × R)) :=
  fun e₁ h₁ e₂ h₂ hu => Prod.ext hu (hM.2.1 e₁.1 e₁.2 e₂.2 h₁ (hu ▸ h₂))

/-- Right-endpoint projection is injective on a matching. -/
theorem IsMatching.injOn_snd {G : L × R → Bool} {M : Finset (L × R)} (hM : IsMatching G M) :
    Set.InjOn Prod.snd (M : Set (L × R)) :=
  fun e₁ h₁ e₂ h₂ hv => Prod.ext (hM.2.2 e₁.1 e₂.1 e₁.2 h₁ (hv ▸ h₂)) hv

/-- Inserting an edge `(u, v)` of `G` into a matching `M` preserves `IsMatching` provided `M`
contains no edge matching `u` to a vertex other than `v` or `v` to a vertex other than `u`. -/
theorem IsMatching.insert [DecidableEq (L × R)] {G : L × R → Bool} {M : Finset (L × R)}
    {u : L} {v : R} (hM : IsMatching G M) (hG : G (u, v) = true)
    (hu : ∀ v', (u, v') ∈ M → v' = v) (hv : ∀ u', (u', v) ∈ M → u' = u) :
    IsMatching G (insert (u, v) M) := by
  refine ⟨fun e he => (Finset.mem_insert.mp he).elim (fun h => h ▸ hG) (hM.1 e), ?_, ?_⟩
  · intro a b₁ b₂ h₁ h₂
    rcases Finset.mem_insert.mp h₁ with ⟨rfl, rfl⟩ | h₁ <;>
      rcases Finset.mem_insert.mp h₂ with ⟨rfl, rfl⟩ | h₂
    exacts [rfl, (hu b₂ h₂).symm, hu b₁ h₁, hM.2.1 a b₁ b₂ h₁ h₂]
  · intro a₁ a₂ b h₁ h₂
    rcases Finset.mem_insert.mp h₁ with ⟨rfl, rfl⟩ | h₁ <;>
      rcases Finset.mem_insert.mp h₂ with ⟨rfl, rfl⟩ | h₂
    exacts [rfl, (hv a₂ h₂).symm, hv a₁ h₁, hM.2.2 a₁ a₂ b h₁ h₂]

/-- `M` is a maximum-cardinality matching in `G`. -/
@[expose] def IsMaxMatching (G : L × R → Bool) (M : Finset (L × R)) : Prop :=
  IsMatching G M ∧ ∀ M' : Finset (L × R), IsMatching G M' → M'.card ≤ M.card

/-- A bipartite vertex cover on `(L, R)`, consisting of chosen `left` and `right` vertex subsets. -/
structure VertexCover (L R : Type*) where
  /-- Chosen left vertices. -/
  left : Finset L
  /-- Chosen right vertices. -/
  right : Finset R

instance instDecidableEqVertexCover [DecidableEq L] [DecidableEq R] :
    DecidableEq (VertexCover L R) :=
  fun a b => decidable_of_iff (a.left = b.left ∧ a.right = b.right)
    (by cases a; cases b; simp)

/-- Total cardinality `|C.left| + |C.right|` of a bipartite vertex cover `C`. -/
@[expose] def VertexCover.size (C : VertexCover L R) : ℕ :=
  C.left.card + C.right.card

/-- `C` is a vertex cover of `G` if every edge `(u, v)` with `G (u, v) = true` has `u ∈ C.left` or
`v ∈ C.right`. -/
@[expose] def IsVertexCover (G : L × R → Bool) (C : VertexCover L R) : Prop :=
  ∀ u v, G (u, v) = true → u ∈ C.left ∨ v ∈ C.right

instance instDecidableIsVertexCover [Fintype L] [Fintype R] [DecidableEq L]
    [DecidableEq R] (G : L × R → Bool) (C : VertexCover L R) :
    Decidable (IsVertexCover G C) := by
  unfold IsVertexCover
  infer_instance

/-- `C` is a minimum-cardinality vertex cover of `G`. -/
@[expose] def IsMinVertexCover (G : L × R → Bool) (C : VertexCover L R) : Prop :=
  IsVertexCover G C ∧ ∀ C' : VertexCover L R, IsVertexCover G C' → C.size ≤ C'.size

end Definitions

/-! ### Unit-capacity flow network for a bipartite graph -/

section FlowReduction

variable {L R : Type*}

/-- Unit-capacity `s`-`t` network associated with `G : L × R → Bool` ([CLRS2009], Section 26.3,
pp. 732–733): unit arcs `.source → .left u`, `.left u → .right v` when `G (u, v) = true`, and
`.right v → .sink`. -/
abbrev bipartiteNetwork (G : L × R → Bool) : Network (BipartiteVertex L R) :=
  capacitatedBipartiteNetwork G (fun _ => 1) (fun _ => 1)

section FlowProperties

variable [Fintype L] [Fintype R] {G : L × R → Bool}

/-- Extract a bipartite matching from any feasible integral flow `f` on `bipartiteNetwork G` by
selecting pairs `(u, v)` carrying positive flow ([CLRS2009], Lemma 26.9, p. 733). -/
@[expose] def flowToMatching (f : (bipartiteNetwork G).Flow) : Finset (L × R) :=
  Finset.univ.filter fun e => 0 < f (.left e.1) (.right e.2)

/-- Two positive terms of a sum of naturals that is at most `1` are the same term. Shared by the
left and right uniqueness halves of `isMatching_flowToMatching`. -/
private theorem eq_of_sum_le_one {ι : Type*} [Fintype ι] {g : ι → ℕ} (hg : ∑ i, g i ≤ 1)
    {i j : ι} (hi : 0 < g i) (hj : 0 < g j) : i = j := by
  classical
  by_contra hne
  have hsub : ∑ k ∈ ({i, j} : Finset ι), g k ≤ ∑ k, g k :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hne] at hsub
  omega

theorem isMatching_flowToMatching (f : (bipartiteNetwork G).Flow) :
    IsMatching G (flowToMatching f) := by
  classical
  simp only [IsMatching, flowToMatching, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨u, v⟩ hpos => ?_, fun u v₁ v₂ hv₁ hv₂ =>
      eq_of_sum_le_one (g := fun v => f (.left u) (.right v))
        (capacitatedBipartiteFlow_left_conserve f u ▸ f.le_cap .source (.left u)) hv₁ hv₂,
    fun u₁ u₂ v hu₁ hu₂ =>
      eq_of_sum_le_one (g := fun u => f (.left u) (.right v))
        (capacitatedBipartiteFlow_right_conserve f v ▸ f.le_cap (.right v) .sink) hu₁ hu₂⟩
  have hcap := f.le_cap (.left u) (.right v)
  cases hG : G (u, v) <;> simp_all [capacitatedBipartiteNetwork]

theorem card_flowToMatching_coe (f : (bipartiteNetwork G).Flow) :
    ((flowToMatching f).card : ℤ) = f.value := by
  have h01 (u : L) (v : R) :
      (if 0 < f (.left u) (.right v) then 1 else 0) = f (.left u) (.right v) := by
    have hcap := f.le_cap (.left u) (.right v)
    simp only [capacitatedBipartiteNetwork] at hcap
    split_ifs at hcap ⊢ <;> omega
  rw [capacitatedBipartiteFlow_value_eq_sum_left, ← Nat.cast_sum, Nat.cast_inj,
    flowToMatching, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  exact Finset.sum_congr rfl fun u _ =>
    (Finset.sum_congr rfl fun v _ => h01 u v).trans (capacitatedBipartiteFlow_left_conserve f u)

private abbrev matchingToFlowFn [DecidableEq L] [DecidableEq R] (M : Finset (L × R))
    (x y : BipartiteVertex L R) : ℕ :=
  match x, y with
  | .source, .left u => if ∃ v : R, (u, v) ∈ M then 1 else 0
  | .left u, .right v => if (u, v) ∈ M then 1 else 0
  | .right v, .sink => if ∃ u : L, (u, v) ∈ M then 1 else 0
  | _, _ => 0

private theorem matchingToFlow_le_cap [DecidableEq L] [DecidableEq R] {M : Finset (L × R)}
    (hM : IsMatching G M) (x y : BipartiteVertex L R) :
    matchingToFlowFn M x y ≤ (bipartiteNetwork G).cap x y := by
  cases x <;> cases y <;> simp only [matchingToFlowFn, capacitatedBipartiteNetwork]
  all_goals try exact Nat.zero_le _
  · split_ifs <;> omega
  · rename_i u v
    by_cases hmem : (u, v) ∈ M
    · simp [hmem, hM.1 (u, v) hmem]
    · simp [hmem]
  · split_ifs <;> omega

private theorem sum_ite_eq_ite_exists {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (huniq : ∀ a b, p a → p b → a = b) :
    (∑ i : ι, if p i then (1 : ℕ) else 0) = if ∃ i, p i then 1 else 0 := by
  split_ifs with hex
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.sum_eq_single i₀ (fun i _ hne => ite_eq_right fun hi => hne (huniq i i₀ hi hi₀))
      (fun h => absurd (Finset.mem_univ i₀) h), ite_eq_left hi₀]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => hex ⟨i, hi⟩

private theorem matchingToFlow_conserve [DecidableEq L] [DecidableEq R] {M : Finset (L × R)}
    (hM : IsMatching G M) (x : BipartiteVertex L R)
    (hxs : x ≠ (bipartiteNetwork G).s) (hxt : x ≠ (bipartiteNetwork G).t) :
    (∑ y : BipartiteVertex L R, matchingToFlowFn M y x) =
      ∑ y : BipartiteVertex L R, matchingToFlowFn M x y := by
  cases x with
  | source => exact absurd rfl hxs
  | sink => exact absurd rfl hxt
  | left u =>
    simp only [sum_bipartiteVertex, matchingToFlowFn, Nat.zero_add, Finset.sum_const_zero,
      Nat.add_zero]
    exact (sum_ite_eq_ite_exists _ (hM.2.1 u)).symm
  | right v =>
    simp only [sum_bipartiteVertex, matchingToFlowFn, Nat.zero_add, Finset.sum_const_zero,
      Nat.add_zero]
    exact sum_ite_eq_ite_exists _ (fun a b => hM.2.2 a b v)

/-- Construct a feasible unit integral flow on `bipartiteNetwork G` of value `M.card` from any
bipartite matching `M` ([CLRS2009], Lemma 26.9, p. 733). -/
@[expose] def matchingToFlow [DecidableEq L] [DecidableEq R] {M : Finset (L × R)}
    (hM : IsMatching G M) : (bipartiteNetwork G).Flow where
  toFun x y :=
    match x, y with
    | .source, .left u => if ∃ v : R, (u, v) ∈ M then 1 else 0
    | .left u, .right v => if (u, v) ∈ M then 1 else 0
    | .right v, .sink => if ∃ u : L, (u, v) ∈ M then 1 else 0
    | _, _ => 0
  le_cap x y := by exact matchingToFlow_le_cap hM x y
  conserve x hxs hxt := by exact matchingToFlow_conserve hM x hxs hxt

@[simp]
theorem value_matchingToFlow [DecidableEq L] [DecidableEq R] {M : Finset (L × R)}
    (hM : IsMatching G M) : (matchingToFlow hM).value = (M.card : ℤ) := by
  rw [capacitatedBipartiteFlow_value_eq_sum_left, ← Nat.cast_sum, Nat.cast_inj]
  calc ∑ u : L, (matchingToFlow hM) .source (.left u)
      = ∑ e : L × R, if e ∈ M then 1 else 0 := by
        rw [← Finset.univ_product_univ, Finset.sum_product]
        exact Finset.sum_congr rfl fun u _ => (capacitatedBipartiteFlow_left_conserve _ u).symm
    _ = M.card := by rw [← Finset.card_filter]; congr 1; ext; simp

end FlowProperties

/-! ### Cuts, vertex covers, and König's Theorem -/

section Koenig

variable [Fintype L] [Fintype R] {G : L × R → Bool}

/-- Boolean membership predicate for `vertexCoverToCut C`. -/
private def vertexCoverCutPred [DecidableEq L] [DecidableEq R]
    (C : VertexCover L R) : BipartiteVertex L R → Bool
  | .source => true
  | .sink => false
  | .left u => decide (u ∉ C.left)
  | .right v => decide (v ∈ C.right)

/-- Turn a bipartite vertex cover `C` into an `s`-`t` cut of `bipartiteNetwork G` of capacity
`C.size` ([FordFulkerson1962], Chapter II, Section 4, Theorem 4.1). -/
def vertexCoverToCut [DecidableEq L] [DecidableEq R]
    (C : VertexCover L R) : Finset (BipartiteVertex L R) :=
  Finset.univ.filter fun x => vertexCoverCutPred C x = true

theorem isCut_vertexCoverToCut [DecidableEq L] [DecidableEq R]
    (C : VertexCover L R) : (bipartiteNetwork G).IsCut (vertexCoverToCut C) := by
  simp [Network.IsCut, capacitatedBipartiteNetwork, vertexCoverToCut, vertexCoverCutPred]

theorem cutCapacity_vertexCoverToCut [DecidableEq L] [DecidableEq R]
    {C : VertexCover L R} (hC : IsVertexCover G C) :
    (bipartiteNetwork G).cutCapacity (vertexCoverToCut C) = C.size := by
  have hzero : ∀ u v, ¬(BipartiteVertex.left u ∈ vertexCoverToCut C ∧
      BipartiteVertex.right v ∉ vertexCoverToCut C ∧ G (u, v) = true) := by
    rintro u v ⟨hu, hv, hG⟩
    rcases hC u v hG with h | h <;> simp_all [vertexCoverToCut, vertexCoverCutPred]
  simp only [capacitatedBipartiteNetwork_cutCapacity_eq (isCut_vertexCoverToCut C), hzero,
    ↓reduceIte, Finset.sum_const_zero, add_zero]
  simp [vertexCoverToCut, vertexCoverCutPred, VertexCover.size]

/-- Extract a bipartite vertex cover of size at most `cutCapacity S` from any `s`-`t` cut `S` of
`bipartiteNetwork G`. -/
@[expose] def cutToVertexCover [DecidableEq L] [DecidableEq R]
    (G : L × R → Bool) (S : Finset (BipartiteVertex L R)) : VertexCover L R where
  left := Finset.univ.filter fun u => .left u ∉ S ∨ ∃ v : R, G (u, v) = true ∧ .right v ∉ S
  right := Finset.univ.filter fun v => .right v ∈ S

theorem isVertexCover_cutToVertexCover [DecidableEq L] [DecidableEq R]
    (G : L × R → Bool) (S : Finset (BipartiteVertex L R)) :
    IsVertexCover G (cutToVertexCover G S) := fun u v hG =>
  (em (BipartiteVertex.right v ∈ S)).elim (fun hv => .inr (by simp [cutToVertexCover, hv]))
    fun hv => .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨v, hG, hv⟩⟩)

theorem size_cutToVertexCover_le [DecidableEq L] [DecidableEq R]
    {S : Finset (BipartiteVertex L R)} (hS : (bipartiteNetwork G).IsCut S) :
    (cutToVertexCover G S).size ≤ (bipartiteNetwork G).cutCapacity S := by
  rw [capacitatedBipartiteNetwork_cutCapacity_eq hS]
  unfold VertexCover.size cutToVertexCover
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun u _ => ?_) _
  by_cases hu : BipartiteVertex.left u ∉ S
  · simp [hu]
  · by_cases hex : ∃ v : R, G (u, v) = true ∧ BipartiteVertex.right v ∉ S
    · obtain ⟨v₀, hG₀, hv₀⟩ := hex
      have h2 := Finset.single_le_sum (f := fun v =>
        if BipartiteVertex.left u ∈ S ∧ BipartiteVertex.right v ∉ S ∧ G (u, v) = true
        then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v₀)
      simp only [Classical.not_not.mp hu, hv₀, hG₀, not_false_eq_true, and_self, ↓reduceIte] at h2
      simp only [hu, false_or, show ∃ v : R, G (u, v) = true ∧ BipartiteVertex.right v ∉ S from
        ⟨v₀, hG₀, hv₀⟩, ↓reduceIte, zero_add]
      simpa [Classical.not_not.mp hu] using h2
    · simp [hu, hex]

end Koenig

section KoenigFinite

variable [Finite L] [Finite R] {G : L × R → Bool}

/-- **Weak duality for bipartite matchings and vertex covers:** every matching `M` in `G` has
cardinality at most the size of every vertex cover `C` of `G`. -/
theorem card_le_size_of_matching_vertexCover {M : Finset (L × R)} (hM : IsMatching G M)
    {C : VertexCover L R} (hC : IsVertexCover G C) :
    M.card ≤ C.size := by
  classical
  cases nonempty_fintype L
  cases nonempty_fintype R
  have hflow := (matchingToFlow hM).value_le_cutCapacity (isCut_vertexCoverToCut (G := G) C)
  rw [value_matchingToFlow hM, cutCapacity_vertexCoverToCut hC] at hflow
  omega

end KoenigFinite

/-- Any maximum flow `f` and minimum cut `S` of equal value on `bipartiteNetwork G` yield a
maximum matching `flowToMatching f` and minimum König vertex cover `cutToVertexCover G S` of
equal size. -/
theorem bipartiteMatching_of_maxFlow_minCut [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {G : L × R → Bool}
    {f : (bipartiteNetwork G).Flow} {S : Finset (BipartiteVertex L R)}
    (hS : (bipartiteNetwork G).IsCut S)
    (hval : f.value = ((bipartiteNetwork G).cutCapacity S : ℤ)) :
    IsMaxMatching G (flowToMatching f) ∧
      IsMinVertexCover G (cutToVertexCover G S) ∧
      (flowToMatching f).card = (cutToVertexCover G S).size := by
  have hM := isMatching_flowToMatching f
  have hC := isVertexCover_cutToVertexCover G S
  have := card_flowToMatching_coe f
  have := size_cutToVertexCover_le hS
  have := card_le_size_of_matching_vertexCover hM hC
  exact ⟨⟨hM, fun _ hM' => (card_le_size_of_matching_vertexCover hM' hC).trans (by omega)⟩,
    ⟨hC, fun _ hC' => le_trans (by omega) (card_le_size_of_matching_vertexCover hM hC')⟩, by omega⟩

/-- **König's Theorem** ([Koenig1931], pp. 116–119; [FordFulkerson1962], Chapter II, Section 4,
Theorem 4.1): every finite bipartite graph `G : L × R → Bool` admits a maximum matching `M` and a
minimum vertex cover `C` of equal size (`M.card = C.size`). -/
theorem exists_maxMatching_eq_minVertexCover [Finite L] [Finite R] (G : L × R → Bool) :
    ∃ (M : Finset (L × R)) (C : VertexCover L R),
      IsMaxMatching G M ∧ IsMinVertexCover G C ∧ M.card = C.size := by
  classical
  cases nonempty_fintype L
  cases nonempty_fintype R
  obtain ⟨f, S, _, hS_min, hval⟩ :=
    (bipartiteNetwork G).exists_maxFlow_eq_minCut (capacitatedBipartiteNetwork_s_ne_t G _ _)
  exact ⟨_, _, bipartiteMatching_of_maxFlow_minCut hS_min.1 hval⟩

end FlowReduction

/-! ### Bridge to `Cslib.Circuits.BipartiteMatching.HasPerfectMatching` -/

section PerfectMatchingBridge

variable {V : Type*} [Fintype V]

/-- `HasPerfectMatching G` holds if and only if `G` admits a matching of cardinality
`Fintype.card V`. -/
theorem hasPerfectMatching_iff_exists_matching_card (G : V × V → Bool) :
    Cslib.Circuits.BipartiteMatching.HasPerfectMatching G ↔
      ∃ M : Finset (V × V), IsMatching G M ∧ M.card = Fintype.card V := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    have hmem : ∀ {u v}, (u, v) ∈ Finset.univ.image (fun u => (u, σ u)) ↔ σ u = v := by simp
    exact ⟨Finset.univ.image fun u => (u, σ u),
      ⟨fun _ he => let ⟨u, _, heq⟩ := Finset.mem_image.mp he; heq ▸ hσ u,
        fun _ _ _ h₁ h₂ => (hmem.mp h₁).symm.trans (hmem.mp h₂),
        fun _ _ _ h₁ h₂ => σ.injective ((hmem.mp h₁).trans (hmem.mp h₂).symm)⟩,
      by rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, Finset.card_univ]⟩
  · rintro ⟨M, hM, hcard⟩
    have himg : M.image Prod.fst = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by simp [Finset.card_image_of_injOn hM.injOn_fst, hcard])
    have hex : ∀ u : V, ∃ v : V, (u, v) ∈ M := fun u => by
      obtain ⟨⟨_, v⟩, hmem, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_univ u)
      exact ⟨v, hmem⟩
    choose g hg_mem using hex
    exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp fun u₁ u₂ heq =>
      hM.2.2 u₁ u₂ (g u₁) (hg_mem u₁) (heq ▸ hg_mem u₂)), fun u => hM.1 (u, g u) (hg_mem u)⟩

/-- Flow characterization of `HasPerfectMatching G`: `G : V × V → Bool` has a perfect matching if
and only if `bipartiteNetwork G` admits an integral flow of value `Fintype.card V`. -/
theorem hasPerfectMatching_iff_exists_flow_value_card (G : V × V → Bool) :
    Cslib.Circuits.BipartiteMatching.HasPerfectMatching G ↔
      ∃ f : (bipartiteNetwork G).Flow, f.value = (Fintype.card V : ℤ) := by
  classical
  rw [hasPerfectMatching_iff_exists_matching_card]
  constructor
  · rintro ⟨M, hM, hcard⟩
    exact ⟨matchingToFlow hM, by rw [value_matchingToFlow hM, hcard]⟩
  · rintro ⟨f, hval⟩
    refine ⟨flowToMatching f, isMatching_flowToMatching f, ?_⟩
    have hcoe := card_flowToMatching_coe f
    omega

end PerfectMatchingBridge

/-! ### Pure executable bipartite matching and König cover solver -/

section ExecutableBipartite

/-- Equivalence between `Bool` and `Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]

/-- Computable vertex equivalence `BipartiteVertex (Fin m) (Fin r) ≃ Fin (2 + (m + r))`. -/
@[expose] def bipartiteFinEquiv (m r : ℕ) :
    BipartiteVertex (Fin m) (Fin r) ≃ Fin (2 + (m + r)) :=
  (bipartiteVertexEquiv (Fin m) (Fin r)).trans
    ((Equiv.sumCongr boolEquivFin2 finSumFinEquiv).trans finSumFinEquiv)

/-- Reindexed `Fin (2 + (m + r))` flow network for `G : Fin m × Fin r → Bool`. -/
@[expose] def bipartiteFinNetwork {m r : ℕ}
    (G : Fin m × Fin r → Bool) : Network (Fin (2 + (m + r))) :=
  (bipartiteNetwork G).reindex (bipartiteFinEquiv m r)

/-- The source and sink of `bipartiteFinNetwork G` are distinct. -/
theorem bipartiteFinNetwork_s_ne_t {m r : ℕ} (G : Fin m × Fin r → Bool) :
    (bipartiteFinNetwork G).s ≠ (bipartiteFinNetwork G).t := fun h =>
  capacitatedBipartiteNetwork_s_ne_t G _ _ ((bipartiteFinEquiv m r).injective h)

/-- Output of `bipartiteMatching` on `G : Fin m × Fin r → Bool`. -/
structure BipartiteOutput (m r : ℕ) where
  /-- Maximum-cardinality matching in `G`. -/
  matching : Finset (Fin m × Fin r)
  /-- Minimum-cardinality König vertex cover of `G`. -/
  cover : VertexCover (Fin m) (Fin r)
  /-- Number of shortest-path augmentations performed by Edmonds–Karp. -/
  augmentations : ℕ


/-- Compute a maximum bipartite matching and minimum König vertex cover of
`G : Fin m × Fin r → Bool` via `edmondsKarpDense`. -/
@[expose] def bipartiteMatching {m r : ℕ}
    (G : Fin m × Fin r → Bool) : BipartiteOutput m r :=
  let out := edmondsKarpDense (bipartiteFinNetwork G)
  let f := out.flow.ofReindex (bipartiteFinEquiv m r)
  let S := Network.cutOfReindex (bipartiteFinEquiv m r) out.cut
  { matching := flowToMatching f
    cover := cutToVertexCover G S
    augmentations := out.augmentations }

/-- **Correctness of `bipartiteMatching`:** returns a maximum matching `res.matching` and minimum
vertex cover `res.cover` satisfying König strong duality `res.matching.card = res.cover.size`. -/
theorem bipartiteMatching_correct {m r : ℕ} (G : Fin m × Fin r → Bool) :
    let res := bipartiteMatching G
    IsMaxMatching G res.matching ∧
      IsMinVertexCover G res.cover ∧
      res.matching.card = res.cover.size := by
  obtain ⟨_, hmin_cut, hval, _, _, _⟩ :=
    edmondsKarpDense_correct (N := bipartiteFinNetwork G) (bipartiteFinNetwork_s_ne_t G)
  exact bipartiteMatching_of_maxFlow_minCut (Network.isCut_cutOfReindex _ hmin_cut.1)
    ((Network.Flow.value_ofReindex _ _).trans
      (hval.trans (congrArg _ (Network.cutCapacity_cutOfReindex _ _ _).symm)))

/-- Decide whether `G : Fin n × Fin n → Bool` has a perfect matching via `bipartiteMatching`. -/
@[expose] def decidePerfectMatching {n : ℕ} (G : Fin n × Fin n → Bool) : Bool :=
  decide ((bipartiteMatching G).matching.card = n)

/-- `decidePerfectMatching G` returns `true` if and only if
`Cslib.Circuits.BipartiteMatching.HasPerfectMatching G` holds. -/
theorem decidePerfectMatching_eq_true_iff {n : ℕ} (G : Fin n × Fin n → Bool) :
    decidePerfectMatching G = true ↔
      Cslib.Circuits.BipartiteMatching.HasPerfectMatching G := by
  simp only [decidePerfectMatching, decide_eq_true_iff]
  rw [hasPerfectMatching_iff_exists_matching_card, Fintype.card_fin]
  obtain ⟨hM_max, _, _⟩ := bipartiteMatching_correct G
  refine ⟨fun hcard => ⟨_, hM_max.1, hcard⟩, fun ⟨M, hM, hcard⟩ => ?_⟩
  refine le_antisymm ?_ (hcard.symm.le.trans (hM_max.2 M hM))
  simpa [VertexCover.size] using card_le_size_of_matching_vertexCover hM_max.1
    (C := ⟨Finset.univ, ∅⟩) fun u _ _ => .inl (Finset.mem_univ u)

end ExecutableBipartite

end Cslib.Algorithms.Lean.MaxFlow
