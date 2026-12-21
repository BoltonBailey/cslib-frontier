/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/OddCycleTransversal.lean`)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Separator
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Odd cycle transversals and the compression lemma

An *odd cycle transversal* of a simple graph `G` is a set `S` of vertices whose deletion leaves a
bipartite graph (`Cslib.ForMathlib.SimpleGraph.IsOddCycleTransversal`): the subgraph induced on `Sᶜ`
is `IsBipartite`, that is, `2`-colourable. Equivalently, some Boolean colouring of `G` is proper on
the edges outside `S` (`Cslib.ForMathlib.SimpleGraph.isOddCycleTransversal_iff_exists_bool`), or
every closed walk of odd length visits `S`
(`Cslib.ForMathlib.SimpleGraph.isOddCycleTransversal_iff_forall_odd_walk`). The last form
explains the name: a closed walk of odd length contains an odd cycle on its vertices.

## The compression lemma

Iterative compression for odd cycle transversal [ReedSmithVetta2004] [CyganEtAl2015, Section 4.4]
starts from an odd cycle transversal `W` with a colouring `c₀` that is proper off `W`, and asks for
an odd cycle transversal of at most `k` vertices. Guess the part `D ⊆ W` of the new solution inside
`W` and a colouring `σ` of `W` that is proper off `D`. A vertex `v ∉ W` adjacent to `w ∈ W \ D`
must, if it survives, receive the colour `!σ w`. Relative to `c₀`, it keeps its colour when
`σ w ≠ c₀ v` (`Cslib.ForMathlib.SimpleGraph.OddCycleTransversal.keepTerminals`), and flips it when
`σ w = c₀ v` (`Cslib.ForMathlib.SimpleGraph.OddCycleTransversal.flipTerminals`). The edges of
`G - W` join vertices of opposite `c₀`-colours, so along a walk of `G - W` a vertex keeps its colour
exactly when its neighbour does.

The guess extends to a solution `D ∪ X` with `X ∩ W = ∅` exactly when `X` separates the keep
terminals from the flip terminals in `G - W`, that is, when `W ∪ X` separates them in `G`
(`Cslib.ForMathlib.SimpleGraph.exists_isOddCycleTransversal_card_le_iff`):

* given a solution `S`, take `D = S ∩ W`, `σ` its colouring and `X = S \ W`
  (`Cslib.ForMathlib.SimpleGraph.OddCycleTransversal.isSeparator_of_proper`);
* given a separator `X`, every vertex outside `W` keeps or flips its colour according to a side
  labelling that is constant along the edges of `G - W - X`, true on the keep terminals and false
  on the flip terminals (`Cslib.ForMathlib.SimpleGraph.OddCycleTransversal.proper_of_side`).

There are `3 ^ |W|` guesses: each vertex of `W` is deleted or receives one of two colours. This
three-way count is the analysis of [Hueffner2009, Section 3]. The case `D = ∅` corresponds to
[Hueffner2009, Lemma 2], which subdivides the edges at `W` first and phrases the guess as a valid
colouring of the neighbours of `W`; here `σ` colours `W` directly and no subdivision is needed.
The minimum separator of each guess is a minimum vertex cut, computed in
`Cslib.Algorithms.Lean.IterativeCompression.OddCycleTransversal`. The statement here is
combinatorial; `W` is any odd cycle transversal, and `|W| = k + 1` only matters for the running
time.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.IsOddCycleTransversal`: deleting `S` leaves a bipartite graph.
* `Cslib.ForMathlib.SimpleGraph.OddCycleTransversal.keepTerminals`,
  `Cslib.ForMathlib.SimpleGraph.OddCycleTransversal.flipTerminals`:
  the vertices outside `W` whose colour a guess `(D, σ)` forces to be kept or flipped.

## Main results

* `Cslib.ForMathlib.SimpleGraph.isOddCycleTransversal_iff_exists_bool`: a colouring proper off `S`.
* `Cslib.ForMathlib.SimpleGraph.isOddCycleTransversal_iff_forall_odd_walk`: every odd closed walk
  visits `S`.
* `Cslib.ForMathlib.SimpleGraph.IsOddCycleTransversal.mono`,
  `Cslib.ForMathlib.SimpleGraph.IsOddCycleTransversal.anti`,
  `Cslib.ForMathlib.SimpleGraph.isOddCycleTransversal_univ`: monotonicity in the set and the graph.
* `Cslib.ForMathlib.SimpleGraph.isOddCycleTransversal_empty_iff`: `∅` is an odd cycle transversal
  exactly when `G` is bipartite.
* `Cslib.ForMathlib.SimpleGraph.OddCycleTransversal.mem_keepTerminals`,
  `Cslib.ForMathlib.SimpleGraph.OddCycleTransversal.mem_flipTerminals`: membership in the terminal
  sets.
* `Cslib.ForMathlib.SimpleGraph.OddCycleTransversal.isSeparator_of_proper`,
  `Cslib.ForMathlib.SimpleGraph.OddCycleTransversal.proper_of_side`: the two directions of the
  compression lemma.
* `Cslib.ForMathlib.SimpleGraph.exists_isOddCycleTransversal_card_le_iff`: the compression lemma.

## References

* [B. Reed, K. Smith, A. Vetta, *Finding odd cycle transversals*][ReedSmithVetta2004]
* [F. Hüffner, *Algorithm engineering for optimal graph bipartization*][Hueffner2009]
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- `S` is an *odd cycle transversal* of `G`: the subgraph induced on the complement of `S` is
bipartite. -/
def IsOddCycleTransversal (S : Set V) : Prop :=
  (G.induce Sᶜ).IsBipartite

variable {G} {S T : Set V}

/-- A graph is bipartite exactly when it has a proper Boolean colouring. -/
private theorem isBipartite_iff_exists_bool {W : Type*} {H : SimpleGraph W} :
    H.IsBipartite ↔ ∃ c : W → Bool, ∀ ⦃u v⦄, H.Adj u v → c u ≠ c v :=
  ⟨fun ⟨C⟩ => ⟨finTwoEquiv ∘ C, fun _ _ h => finTwoEquiv.injective.ne (C.valid h)⟩,
    fun ⟨c, hc⟩ => by simpa using (Coloring.mk c fun h => hc h).colorable⟩

/-- `S` is an odd cycle transversal exactly when some Boolean colouring of `G` is proper on the
edges with both endpoints outside `S`. -/
theorem isOddCycleTransversal_iff_exists_bool :
    IsOddCycleTransversal G S ↔
      ∃ c : V → Bool, ∀ ⦃u v⦄, G.Adj u v → u ∉ S → v ∉ S → c u ≠ c v := by
  rw [IsOddCycleTransversal, isBipartite_iff_exists_bool]
  classical
  exact ⟨fun ⟨c, hc⟩ => ⟨fun v => if h : v ∈ S then false else c ⟨v, h⟩,
    fun u v huv hu hv => by simpa [hu, hv] using hc (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv⟩,
    fun ⟨c, hc⟩ => ⟨fun v => c v, fun u v huv => hc huv u.property v.property⟩⟩

/-- `S` is an odd cycle transversal exactly when every closed walk of odd length visits `S`. -/
theorem isOddCycleTransversal_iff_forall_odd_walk :
    IsOddCycleTransversal G S ↔
      ∀ (u : V) (p : G.Walk u u), Odd p.length → ∃ x ∈ p.support, x ∈ S := by
  constructor
  · rintro ⟨C⟩ u p hodd
    by_contra! hp
    exact iff_not_self (((recolorOfEquiv _ finTwoEquiv C).odd_length_iff_not_congr
      (p.induce Sᶜ hp)).mp (by simpa only [Walk.length_induce] using hodd)).symm
  · intro h
    rw [IsOddCycleTransversal, isBipartite_iff_forall_walk_even_length]
    refine fun u p => by_contra fun hp => ?_
    obtain ⟨_, hx, hxS⟩ := h _ (p.map (Embedding.induce Sᶜ).toHom)
      ((Walk.length_map _ p).symm ▸ Nat.not_even_iff_odd.mp hp)
    exact p.mem_of_mem_support_map_induce hx hxS

theorem IsOddCycleTransversal.mono (h : IsOddCycleTransversal G S) (hST : S ⊆ T) :
    IsOddCycleTransversal G T :=
  let ⟨c, hc⟩ := isOddCycleTransversal_iff_exists_bool.mp h
  isOddCycleTransversal_iff_exists_bool.mpr
    ⟨c, fun _ _ huv hu hv => hc huv (mt (@hST _) hu) (mt (@hST _) hv)⟩

theorem IsOddCycleTransversal.anti {H : SimpleGraph V} (h : IsOddCycleTransversal G S)
    (hHG : H ≤ G) : IsOddCycleTransversal H S :=
  let ⟨c, hc⟩ := isOddCycleTransversal_iff_exists_bool.mp h
  isOddCycleTransversal_iff_exists_bool.mpr ⟨c, fun _ _ huv => hc (hHG huv)⟩

theorem isOddCycleTransversal_univ : IsOddCycleTransversal G Set.univ :=
  isOddCycleTransversal_iff_exists_bool.mpr ⟨fun _ => false, fun _ _ _ hu => (hu trivial).elim⟩

/-- `∅` is an odd cycle transversal exactly when `G` is bipartite. -/
theorem isOddCycleTransversal_empty_iff : IsOddCycleTransversal G ∅ ↔ G.IsBipartite := by
  rw [isOddCycleTransversal_iff_exists_bool, isBipartite_iff_exists_bool]
  simp only [Set.mem_empty_iff_false, not_false_eq_true, forall_const]

namespace OddCycleTransversal

variable (G)

/-- The vertices outside `W` that keep their `c₀`-colour under the guess `(D, σ)`: those with a
neighbour `w ∈ W \ D` such that `σ w ≠ c₀ v`. -/
def keepTerminals (W D : Set V) (σ c₀ : V → Bool) : Set V :=
  {v | v ∉ W ∧ ∃ w ∈ W, w ∉ D ∧ G.Adj w v ∧ σ w ≠ c₀ v}

/-- The vertices outside `W` that flip their `c₀`-colour under the guess `(D, σ)`: those with a
neighbour `w ∈ W \ D` such that `σ w = c₀ v`. -/
def flipTerminals (W D : Set V) (σ c₀ : V → Bool) : Set V :=
  {v | v ∉ W ∧ ∃ w ∈ W, w ∉ D ∧ G.Adj w v ∧ σ w = c₀ v}

variable {G}

theorem mem_keepTerminals {W D : Set V} {σ c₀ : V → Bool} {v : V} :
    v ∈ keepTerminals G W D σ c₀ ↔ v ∉ W ∧ ∃ w ∈ W, w ∉ D ∧ G.Adj w v ∧ σ w ≠ c₀ v :=
  Iff.rfl

theorem mem_flipTerminals {W D : Set V} {σ c₀ : V → Bool} {v : V} :
    v ∈ flipTerminals G W D σ c₀ ↔ v ∉ W ∧ ∃ w ∈ W, w ∉ D ∧ G.Adj w v ∧ σ w = c₀ v :=
  Iff.rfl

/-- **Compression lemma, solution to separator.** Let `c₀` be proper off `W` and `c` proper off
`S`. Take `D = S ∩ W` and any `σ` agreeing with `c` on `W \ S`. Then `W ∪ S` separates the keep
terminals from the flip terminals of `(D, σ)`: along a walk of `G - (W ∪ S)` both colourings are
proper, so `c v = c₀ v` holds at one end exactly when it holds at the other. -/
theorem isSeparator_of_proper {W : Set V} {c₀ c σ : V → Bool}
    (hc₀ : ∀ ⦃u v⦄, G.Adj u v → u ∉ W → v ∉ W → c₀ u ≠ c₀ v)
    (hc : ∀ ⦃u v⦄, G.Adj u v → u ∉ S → v ∉ S → c u ≠ c v)
    (hσ : ∀ w ∈ W, w ∉ S → σ w = c w) :
    IsSeparator G (keepTerminals G W (S ∩ W) σ c₀) (flipTerminals G W (S ∩ W) σ c₀) (W ∪ S) := by
  have hneq {a w} (hw : w ∈ W) (hwD : w ∉ S ∩ W) (hwa : G.Adj w a) (ha : a ∉ W ∪ S) :
      c a ≠ σ w :=
    hσ w hw (fun h => hwD ⟨h, hw⟩) ▸ (hc hwa (fun h => hwD ⟨h, hw⟩) (fun h => ha (Or.inr h))).symm
  exact isSeparator_of_forall_adj (fun v => c v == c₀ v)
    (fun u v huv hu hv => by
      rw [Bool.eq_not_iff.mpr (hc huv (fun h => hu (Or.inr h)) (fun h => hv (Or.inr h))),
        Bool.eq_not_iff.mpr (hc₀ huv (fun h => hu (Or.inl h)) (fun h => hv (Or.inl h)))]
      cases c v <;> cases c₀ v <;> rfl)
    (fun _ ⟨_, _, hw, hwD, hwa, hne⟩ ha => by
      simp [Bool.eq_not_iff.mpr (hneq hw hwD hwa ha), Bool.eq_not_iff.mpr hne.symm])
    fun _ ⟨_, _, hw, hwD, hwb, heq⟩ hb => beq_eq_false_iff_ne.mpr (heq ▸ hneq hw hwD hwb hb)

/-- **Compression lemma, separator to solution.** Let `c₀` be proper off `W`, let `σ` be proper on
`W \ D`, and let `side` be constant along the edges of `G - (W ∪ X)`, true on the keep terminals
outside `X` and false on the flip terminals outside `X`. Then any colouring `c` that follows `σ` on
`W` and keeps (`side v = true`) or flips (`side v = false`) the colour `c₀ v` outside `W` is proper
off `D ∪ X`. -/
theorem proper_of_side {W D X : Set V} {c₀ σ side c : V → Bool}
    (hc₀ : ∀ ⦃u v⦄, G.Adj u v → u ∉ W → v ∉ W → c₀ u ≠ c₀ v)
    (hσ : ∀ ⦃u v⦄, G.Adj u v → u ∈ W → v ∈ W → u ∉ D → v ∉ D → σ u ≠ σ v)
    (hside : ∀ ⦃u v⦄, G.Adj u v → u ∉ W → v ∉ W → u ∉ X → v ∉ X → side u = side v)
    (hkeep : ∀ v ∈ keepTerminals G W D σ c₀, v ∉ X → side v = true)
    (hflip : ∀ v ∈ flipTerminals G W D σ c₀, v ∉ X → side v = false)
    (hcW : ∀ v ∈ W, c v = σ v) (hcW' : ∀ v ∉ W, c v = (c₀ v == side v)) :
    ∀ ⦃u v⦄, G.Adj u v → u ∉ D ∪ X → v ∉ D ∪ X → c u ≠ c v := by
  have hmixed {u v} (huv : G.Adj u v) (hu : u ∈ W) (hv : v ∉ W) (huD : u ∉ D) (hvX : v ∉ X) :
      c u ≠ c v := by
    rw [hcW u hu, hcW' v hv]
    by_cases h : σ u = c₀ v
    · simp [hflip v ⟨hv, u, hu, huD, huv, h⟩ hvX, h]
    · simp [hkeep v ⟨hv, u, hu, huD, huv, h⟩ hvX, h]
  intro u v huv hu hv
  simp only [Set.mem_union, not_or] at hu hv
  by_cases huW : u ∈ W <;> by_cases hvW : v ∈ W
  · exact hcW u huW ▸ hcW v hvW ▸ hσ huv huW hvW hu.1 hv.1
  · exact hmixed huv huW hvW hu.1 hv.2
  · exact (hmixed huv.symm hvW huW hv.1 hu.2).symm
  · rw [hcW' u huW, hcW' v hvW, hside huv huW hvW hu.2 hv.2,
      Bool.eq_not_iff.mpr (hc₀ huv huW hvW)]
    cases c₀ v <;> cases side v <;> decide

/-- The canonical side labelling of a separator: reachability from the keep terminals in
`G - (W ∪ X)`. -/
private theorem exists_side_of_isSeparator {W D X : Set V} {σ c₀ : V → Bool}
    (hX : IsSeparator G (keepTerminals G W D σ c₀) (flipTerminals G W D σ c₀) (W ∪ X)) :
    ∃ side : V → Bool,
      (∀ ⦃u v⦄, G.Adj u v → u ∉ W → v ∉ W → u ∉ X → v ∉ X → side u = side v) ∧
      (∀ v ∈ keepTerminals G W D σ c₀, v ∉ X → side v = true) ∧
      (∀ v ∈ flipTerminals G W D σ c₀, v ∉ X → side v = false) := by
  classical
  set R := G.reachAvoiding (keepTerminals G W D σ c₀) (W ∪ X)
  have hR {u v} (huv : G.Adj u v) (hvW : v ∉ W) (hvX : v ∉ X) (hu : u ∈ R) : v ∈ R :=
    mem_reachAvoiding_of_adj hu huv fun h => h.elim hvW hvX
  exact ⟨fun v => decide (v ∈ R),
    fun _ _ huv huW hvW huX hvX => decide_eq_decide.mpr ⟨hR huv hvW hvX, hR huv.symm huW huX⟩,
    fun _ hv hvX => decide_eq_true (mem_reachAvoiding_of_mem hv fun h => h.elim hv.1 hvX),
    fun v hv _ => decide_eq_false (isSeparator_iff_forall_notMem_reachAvoiding.mp hX v hv)⟩

/-- **Compression lemma** [ReedSmithVetta2004] [Hueffner2009, Lemma 2]
[CyganEtAl2015, Section 4.4]. Let `W` be a set with a colouring `c₀` that is proper off `W`. Then
`G` has an odd cycle transversal of at most `k` vertices exactly when there are `D ⊆ W`, a
colouring `σ` proper on `W \ D`, and `X` disjoint from `W` such that `W ∪ X` separates the keep
terminals from the flip terminals of `(D, σ)` and `|D| + |X| ≤ k`. [Hueffner2009, Lemma 2] is the
disjoint case `D = ∅`, after subdividing the edges at `W`. -/
theorem _root_.Cslib.ForMathlib.SimpleGraph.exists_isOddCycleTransversal_card_le_iff {W : Finset V}
    {c₀ : V → Bool} (hc₀ : ∀ ⦃u v⦄, G.Adj u v → u ∉ W → v ∉ W → c₀ u ≠ c₀ v) (k : ℕ) :
    (∃ S : Finset V, IsOddCycleTransversal G S ∧ S.card ≤ k) ↔
      ∃ (D X : Finset V) (σ : V → Bool), D ⊆ W ∧ Disjoint X W ∧
        (∀ ⦃u v⦄, G.Adj u v → u ∈ W → v ∈ W → u ∉ D → v ∉ D → σ u ≠ σ v) ∧
        IsSeparator G (keepTerminals G W D σ c₀) (flipTerminals G W D σ c₀) (↑W ∪ ↑X) ∧
        D.card + X.card ≤ k := by
  classical
  refine ⟨fun ⟨S, hS, hk⟩ => ?_, fun ⟨D, X, σ, _, _, hσ, hX, hk⟩ => ?_⟩
  · obtain ⟨c, hc⟩ := isOddCycleTransversal_iff_exists_bool.mp hS
    exact ⟨S ∩ W, S \ W, c, Finset.inter_subset_right, Finset.sdiff_disjoint,
      fun _ _ huv huW hvW hu hv => hc huv (fun h => hu (Finset.mem_inter.mpr ⟨h, huW⟩))
        fun h => hv (Finset.mem_inter.mpr ⟨h, hvW⟩),
      by simpa only [Finset.coe_inter, Finset.coe_sdiff, Set.union_sdiff_self] using
        isSeparator_of_proper (S := (S : Set V)) hc₀ hc fun _ _ _ => rfl,
      (Finset.card_inter_add_card_sdiff S W).trans_le hk⟩
  · obtain ⟨side, hside, hkeep, hflip⟩ := exists_side_of_isSeparator hX
    exact ⟨D ∪ X, isOddCycleTransversal_iff_exists_bool.mpr ⟨fun v =>
      if v ∈ W then σ v else (c₀ v == side v), Finset.coe_union D X ▸
      proper_of_side hc₀ hσ hside hkeep hflip
        (fun _ hv => ite_eq_left_iff.mpr fun h => (h (Finset.mem_coe.mp hv)).elim)
        fun _ hv => ite_eq_right_iff.mpr fun h => (hv (Finset.mem_coe.mpr h)).elim⟩,
      (Finset.card_union_le D X).trans hk⟩

end OddCycleTransversal

end Cslib.ForMathlib.SimpleGraph
