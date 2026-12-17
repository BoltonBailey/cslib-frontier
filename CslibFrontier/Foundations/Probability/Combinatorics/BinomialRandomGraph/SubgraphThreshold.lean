/-
Copyright (c) 2026 Samuel Schlesinger, Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Tim Huber
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Combinatorics/BinomialRandomGraph/`)

public import CslibFrontier.Foundations.Probability.Combinatorics.BinomialRandomGraph.Basic
import CslibFrontier.Foundations.Data.Nat.DescFactorial
import CslibFrontier.Foundations.Probability.SecondMoment
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Small-subgraph threshold theorem in binomial random graphs

For a finite simple graph `H`, Bollobás's small-subgraph threshold theorem
[FriezeKaronski2016, Section 5.1, Theorem 5.3] (see also [FriezeKaronski2016, Theorem 5.2],
[JansonLuczakRucinski2000, Chapter 3], and [AlonSpencer2016, Section 4.4, Theorem 4.4.2] for the
balanced-graph case) characterizes the appearance of a copy of `H` in the binomial random graph
`G(Fin n, p n)`.

Frieze–Karoński Theorem 5.3 states the threshold in terms of `p(n) * n ^ (1 / m(H)) → 0` versus
`p(n) * n ^ (1 / m(H)) → ∞`, where `m(H) = max { e(J) / v(J) : J ⊆ H, v(J) > 0 }` is the maximum
subgraph density of `H`. **Deviation from the source:** here both halves are stated directly via
the per-subgraph expected-copy-count conditions `n ^ v(J) * p(n) ^ e(J) → 0` and
`n ^ v(J) * p(n) ^ e(J) → ∞`, avoiding rational powers and matching the proof structure of
[FriezeKaronski2016, Section 5.1, Theorems 5.2 and 5.3]; the equivalence to the
`p(n) * n ^ (1 / m(H))` formulation is not proved in Lean:

* **0-statement (`Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_isContained_zero`)**: if
  some subgraph `J` of `H` satisfies `n ^ v(J) * p(n) ^ e(J) → 0`, then `P(H ⊑ G(Fin n, p n)) → 0`
  by monotonicity (`J.coe ⊑ H`) and `SimpleGraph.tendsto_binomialRandom_real_isContained`. Any such
  `J` automatically has `J.edgeSet.Nonempty`, because `e(J) = 0` gives `n ^ v(J) * p(n) ^ 0 ≥ 1`
  for all `n ≥ 1`.
* **1-statement (`Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_isContained_one`)**: if
  every nonempty-edge subgraph `J` of `H` satisfies `n ^ v(J) * p(n) ^ e(J) → ∞`, then
  `P(H ⊑ G(Fin n, p n)) → 1` by the second moment method
  (`ProbabilityTheory.measureReal_forall_notMem_le`) applied to labelled copies of `H`.

When `H` is edgeless (`H.edgeSet = ∅`), no subgraph `J` has an edge, so the `0`-statement
hypothesis is unsatisfiable (vacuously true) and the `1`-statement holds since
`P(H ⊑ G(Fin n, p n)) = 1` for all `n ≥ |W|`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_isContained_zero`: the first-moment
  `0`-statement from a subgraph `J`.
* `Cslib.ForMathlib.SimpleGraph.measurableSet_isContained`: measurability of `{G | H ⊑ G}` on a
  countable vertex type.
* `Cslib.ForMathlib.SimpleGraph.binomialRandom_real_free_le`: explicit finite-`n` second-moment
  bound on `P(H.Free G)`.
* `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_isContained_one`: the second-moment
  `1`-statement.

## References

* [N. Alon, J. H. Spencer, *The Probabilistic Method*, Section 4.4,
  Theorem 4.4.2][AlonSpencer2016]
* [A. Frieze, M. Karoński, *Introduction to Random Graphs*, Section 5.1,
  Theorems 5.2 and 5.3][FriezeKaronski2016]
* [S. Janson, T. Łuczak, A. Ruciński, *Random Graphs*, Chapter 3][JansonLuczakRucinski2000]
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset Filter SimpleGraph
open scoped Finset Topology

namespace Cslib.ForMathlib.SimpleGraph

/-! ### Overlap subgraphs -/

/-- Given two vertex embeddings `φ, ψ : W ↪ V` of a graph `H`, `overlapSubgraph H φ ψ` is the
subgraph of `H` on `φ ⁻¹' Set.range ψ` whose edges are the edges of `H` whose images under `φ`
are also edges of `H.map ψ`. -/
private def overlapSubgraph {V W : Type*} (H : SimpleGraph W) (φ ψ : W ↪ V) : H.Subgraph where
  verts := φ ⁻¹' Set.range ψ
  Adj u v := H.Adj u v ∧ (H.map ψ).Adj (φ u) (φ v)
  adj_sub h := h.1
  edge_vert {u _} h := by
    obtain ⟨w, _, _, hwu, _⟩ := (SimpleGraph.map_adj ψ H (φ u) _).1 h.2
    exact Set.mem_preimage.2 ⟨w, hwu⟩
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

private theorem natCard_subgraph_verts_le {W : Type*} [Fintype W] {H : SimpleGraph W}
    (J : H.Subgraph) : Nat.card J.verts ≤ Fintype.card W :=
  (Nat.card_le_card_of_injective (fun x : J.verts => x.val) Subtype.coe_injective).trans_eq
    Nat.card_eq_fintype_card

/-! ### First-moment 0-statement -/

/-- **Below the subgraph threshold (0-statement)** [FriezeKaronski2016, Section 5.1, Theorems 5.2
and 5.3]: if some subgraph `J` of `H` satisfies `n ^ v(J) * p(n) ^ e(J) → 0`, then `G(Fin n, p n)`
contains `H` with probability tending to `0`. **Deviation from Frieze–Karoński Theorem 5.3:** the
hypothesis is stated directly per subgraph rather than via `p(n) * n ^ (1 / m(H)) → 0`, and the
equivalence between the two formulations (when `H` has at least one edge) is not proved in Lean.
If `J` is edgeless then `n ^ v(J) * p(n) ^ 0 ≥ 1` for `n ≥ 1`, so `hp` cannot hold. -/
theorem tendsto_binomialRandom_real_isContained_zero {W : Type*} [Finite W] (H : SimpleGraph W)
    {p : ℕ → I} (J : H.Subgraph)
    (hp : Tendsto (fun n : ℕ => (n : ℝ) ^ Nat.card J.verts * (p n : ℝ) ^ Nat.card J.edgeSet)
      atTop (𝓝 0)) :
    Tendsto (fun n => G(Fin n, p n).real {G | H ⊑ G}) atTop (𝓝 0) := by
  classical
  have := Fintype.ofFinite J.verts
  refine squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => measureReal_mono fun G hG => J.coe_isContained.trans hG)
    (tendsto_binomialRandom_real_isContained J.coe ?_)
  have hedge : #J.coe.edgeFinset = Nat.card J.edgeSet := by
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card, ← Subgraph.image_coe_edgeSet_coe,
      Nat.card_image_of_injective (Sym2.map.injective Subtype.coe_injective)]
  simpa only [← Nat.card_eq_fintype_card, hedge] using hp

/-! ### Second-moment bounds for labelled copies -/

/-- The graphs on a countable vertex type containing a fixed finite graph `H` form a measurable
set. -/
theorem measurableSet_isContained {V W : Type*} [Countable V] [Finite W] (H : SimpleGraph W) :
    MeasurableSet {G : SimpleGraph V | H ⊑ G} := by
  have : Countable (W ↪ V) := DFunLike.coe_injective.countable
  have hset : {G : SimpleGraph V | H ⊑ G} = ⋃ f : W ↪ V, {G | H.map f ≤ G} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, isContained_iff_exists_le_comap,
      SimpleGraph.map_le_iff_le_comap]
  rw [hset]
  exact MeasurableSet.iUnion fun f => measurableSet_setOf_le (H.map f)

private theorem natCard_edgeSet_overlapSubgraph {V W : Type*} (H : SimpleGraph W) (φ ψ : W ↪ V) :
    Nat.card (overlapSubgraph H φ ψ).edgeSet =
      Nat.card ((H.map φ).edgeSet ∩ (H.map ψ).edgeSet : Set (Sym2 V)) := by
  have himg : φ.sym2Map '' (overlapSubgraph H φ ψ).edgeSet =
      (H.map φ).edgeSet ∩ (H.map ψ).edgeSet := by
    ext e
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ u v =>
      rw [Subgraph.mem_edgeSet] at he'
      exact ⟨SimpleGraph.map_adj_apply.2 he'.1, he'.2⟩
    · induction e using Sym2.ind with | _ x y =>
      rintro ⟨hφ, hψ⟩
      obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj φ H x y).1 hφ
      exact ⟨s(u, v), ⟨huv, hψ⟩, rfl⟩
  rw [← himg, Nat.card_image_of_injective φ.sym2Map.injective]

private theorem binomialRandom_real_map {V W : Type*} [Countable V] [Finite W]
    (p : I) (H : SimpleGraph W) (φ : W ↪ V) :
    G(V, p).real {G | H.map φ ≤ G} = (p : ℝ) ^ Nat.card H.edgeSet := by
  have hfin : (H.map φ).edgeSet.Finite := by
    rw [edgeSet_map]
    exact (Set.toFinite H.edgeSet).image _
  have : Fintype (H.map φ).edgeSet := hfin.fintype
  rw [binomialRandom_real_setOf_le, edgeFinset_card, Fintype.card_eq_nat_card, edgeSet_map,
    Nat.card_image_of_injective φ.sym2Map.injective]

private theorem binomialRandom_real_pair {V W : Type*} [Countable V] [Finite W]
    (p : I) (H : SimpleGraph W) (φ ψ : W ↪ V) :
    G(V, p).real ({G | H.map φ ≤ G} ∩ {G | H.map ψ ≤ G}) =
      (p : ℝ) ^ (2 * Nat.card H.edgeSet - Nat.card (overlapSubgraph H φ ψ).edgeSet) := by
  have hmap_fin : ∀ f : W ↪ V, (H.map f).edgeSet.Finite := fun f => by
    rw [SimpleGraph.edgeSet_map]
    exact (Set.toFinite _).image _
  have hunion_fin := (hmap_fin φ).union (hmap_fin ψ)
  let s : Finset (Sym2 V) := hunion_fin.toFinset
  have hs : ∀ e ∈ s, ¬e.IsDiag := by
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    exact he.elim (H.map φ).not_isDiag_of_mem_edgeSet (H.map ψ).not_isDiag_of_mem_edgeSet
  have hset : {G : SimpleGraph V | H.map φ ≤ G} ∩ {G | H.map ψ ≤ G} =
      {G | (s : Set (Sym2 V)) ⊆ G.edgeSet} := by
    ext G
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, s, Set.Finite.coe_toFinset,
      Set.union_subset_iff, ← SimpleGraph.edgeSet_subset_edgeSet]
  rw [hset, binomialRandom_real_subset_edgeSet p s hs]
  congr 1
  have hcard : #s = ((H.map φ).edgeSet ∪ (H.map ψ).edgeSet).ncard :=
    (Set.ncard_eq_toFinset_card _ hunion_fin).symm
  have hunion : ((H.map φ).edgeSet ∪ (H.map ψ).edgeSet).ncard +
      ((H.map φ).edgeSet ∩ (H.map ψ).edgeSet).ncard =
      (H.map φ).edgeSet.ncard + (H.map ψ).edgeSet.ncard :=
    Set.ncard_union_add_ncard_inter _ _ (hmap_fin φ) (hmap_fin ψ)
  have hmap_ncard : ∀ f : W ↪ V, (H.map f).edgeSet.ncard = Nat.card H.edgeSet := fun f => by
    rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective,
      Nat.card_coe_set_eq]
  have hinter : ((H.map φ).edgeSet ∩ (H.map ψ).edgeSet).ncard =
      Nat.card (overlapSubgraph H φ ψ).edgeSet := by
    rw [natCard_edgeSet_overlapSubgraph, Nat.card_coe_set_eq]
  have hφ := hmap_ncard φ
  have hψ := hmap_ncard ψ
  omega

private theorem cov_map_le {V W : Type*} [Countable V] [Finite W]
    (p : I) (H : SimpleGraph W) (φ ψ : W ↪ V) :
    G(V, p).real ({G | H.map φ ≤ G} ∩ {G | H.map ψ ≤ G}) -
      G(V, p).real {G | H.map φ ≤ G} * G(V, p).real {G | H.map ψ ≤ G} ≤
      if 0 < Nat.card (overlapSubgraph H φ ψ).edgeSet then
        (p : ℝ) ^ (2 * Nat.card H.edgeSet - Nat.card (overlapSubgraph H φ ψ).edgeSet)
      else 0 := by
  rw [binomialRandom_real_pair, binomialRandom_real_map, binomialRandom_real_map]
  split_ifs with h
  · exact sub_le_self _ (mul_self_nonneg _)
  · have h0 : Nat.card (overlapSubgraph H φ ψ).edgeSet = 0 := by omega
    rw [h0, Nat.sub_zero, two_mul, pow_add, sub_self]

private theorem natCard_overlapSubgraph_eq_le {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph W) (φ : W ↪ V) (J : H.Subgraph) :
    Nat.card {ψ : W ↪ V // overlapSubgraph H φ ψ = J} ≤
      (Fintype.card W).descFactorial (Nat.card J.verts) *
        (Fintype.card V) ^ (Fintype.card W - Nat.card J.verts) := by
  classical
  have hv : ∀ (ψ : {ψ : W ↪ V // overlapSubgraph H φ ψ = J}) (w : J.verts),
      ∃ u : W, ψ.val u = φ w.val := fun ψ w =>
    Set.mem_preimage.1 ((Set.ext_iff.1 (congrArg SimpleGraph.Subgraph.verts ψ.property) w.val).2
      w.property)
  let invFun (ψ : {ψ : W ↪ V // overlapSubgraph H φ ψ = J}) : J.verts ↪ W :=
    { toFun := fun w => (hv ψ w).choose
      inj' := fun w₁ w₂ h => Subtype.ext <| φ.injective <| by
        dsimp only at h
        rw [← (hv ψ w₁).choose_spec, ← (hv ψ w₂).choose_spec, h] }
  let g (ψ : {ψ : W ↪ V // overlapSubgraph H φ ψ = J}) :
      Σ f : J.verts ↪ W, (↥(Set.range f)ᶜ → V) :=
    ⟨invFun ψ, fun u => ψ.val u.val⟩
  have hinj : Function.Injective g := by
    intro ψ₁ ψ₂ hg
    have hf : invFun ψ₁ = invFun ψ₂ := congrArg Sigma.fst hg
    apply Subtype.ext
    ext u
    by_cases hu : u ∈ Set.range (invFun ψ₁)
    · obtain ⟨w, rfl⟩ := hu
      have h₁ : ψ₁.val (invFun ψ₁ w) = φ w.val := (hv ψ₁ w).choose_spec
      have h₂ : ψ₂.val (invFun ψ₂ w) = φ w.val := (hv ψ₂ w).choose_spec
      rw [h₁, ← h₂, hf]
    · have hu₂ : u ∉ Set.range (invFun ψ₂) := hf ▸ hu
      have hopt := congrArg
        (fun ⟨f, k⟩ =>
          if h : u ∈ Set.range f then (none : Option V) else some (k ⟨u, h⟩)) hg
      dsimp only [g] at hopt
      rw [dite_eq_right hu, dite_eq_right hu₂] at hopt
      exact Option.some.inj hopt
  refine (Nat.card_le_card_of_injective g hinj).trans_eq ?_
  rw [Nat.card_sigma]
  have hterm : ∀ f : J.verts ↪ W,
      Nat.card (↥(Set.range f)ᶜ → V) =
        (Fintype.card V) ^ (Fintype.card W - Nat.card J.verts) := fun f => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_compl_set,
      Fintype.card_range]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_eq_nat_card]

private theorem sum_cov_map_le {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph W) [Fintype (W ↪ V)] [Fintype H.Subgraph] (p : I) :
    ∑ φ : W ↪ V, ∑ ψ : W ↪ V,
      (G(V, p).real ({G | H.map φ ≤ G} ∩ {G | H.map ψ ≤ G}) -
        G(V, p).real {G | H.map φ ≤ G} * G(V, p).real {G | H.map ψ ≤ G}) ≤
      ∑ J : H.Subgraph, if 0 < Nat.card J.edgeSet then
        ((Fintype.card W).descFactorial (Nat.card J.verts) : ℝ) *
          (Fintype.card V : ℝ) ^ (2 * Fintype.card W - Nat.card J.verts) *
          (p : ℝ) ^ (2 * Nat.card H.edgeSet - Nat.card J.edgeSet)
      else 0 := by
  classical
  let f (J : H.Subgraph) : ℝ :=
    if 0 < Nat.card J.edgeSet then (p : ℝ) ^ (2 * Nat.card H.edgeSet - Nat.card J.edgeSet) else 0
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have hf0 : ∀ J, 0 ≤ f J := fun J => by
    dsimp only [f]
    split_ifs <;> positivity
  have hcardW : (Fintype.card (W ↪ V) : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card W := by
    rw [Fintype.card_embedding_eq]
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hφ (φ : W ↪ V) : ∑ ψ : W ↪ V, f (overlapSubgraph H φ ψ) ≤
      ∑ J : H.Subgraph, ((Fintype.card W).descFactorial (Nat.card J.verts) : ℝ) *
        (Fintype.card V : ℝ) ^ (Fintype.card W - Nat.card J.verts) * f J := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := overlapSubgraph H φ) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_le_sum fun J _ => ?_
    rw [Finset.sum_congr rfl fun ψ hψ => congrArg f (Finset.mem_filter.1 hψ).2,
      Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hf0 J)
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact_mod_cast natCard_overlapSubgraph_eq_le H φ J
  calc
    _ ≤ ∑ φ : W ↪ V, ∑ ψ : W ↪ V, f (overlapSubgraph H φ ψ) :=
      Finset.sum_le_sum fun φ _ => Finset.sum_le_sum fun ψ _ => cov_map_le p H φ ψ
    _ ≤ ∑ _φ : W ↪ V, ∑ J : H.Subgraph,
          ((Fintype.card W).descFactorial (Nat.card J.verts) : ℝ) *
            (Fintype.card V : ℝ) ^ (Fintype.card W - Nat.card J.verts) * f J :=
      Finset.sum_le_sum fun φ _ => hφ φ
    _ = ∑ J : H.Subgraph, (Fintype.card (W ↪ V) : ℝ) *
          (((Fintype.card W).descFactorial (Nat.card J.verts) : ℝ) *
            (Fintype.card V : ℝ) ^ (Fintype.card W - Nat.card J.verts) * f J) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun J _ => ?_
      by_cases hJ : 0 < Nat.card J.edgeSet
      · have hv := natCard_subgraph_verts_le J
        have hexp : Fintype.card W + (Fintype.card W - Nat.card J.verts) =
            2 * Fintype.card W - Nat.card J.verts := by omega
        simp only [f, hJ, ↓reduceIte]
        have hle := mul_le_mul_of_nonneg_right hcardW (by positivity :
          0 ≤ ((Fintype.card W).descFactorial (Nat.card J.verts) : ℝ) *
            (Fintype.card V : ℝ) ^ (Fintype.card W - Nat.card J.verts) *
            (p : ℝ) ^ (2 * Nat.card H.edgeSet - Nat.card J.edgeSet))
        refine hle.trans_eq ?_
        rw [← hexp, pow_add]
        ring
      · simp only [f, hJ, ↓reduceIte, mul_zero, le_rfl]

/-- **Second-moment bound for subgraph containment**: for `2 * v(H) ^ 2 ≤ n` and `p > 0`, the
probability that `G(Fin n, p)` is `H`-free is at most
`∑ J : H.Subgraph, if 0 < Nat.card J.edgeSet then
  4 * |W|↓v(J) / (n ^ v(J) * p ^ e(J)) else 0`. -/
theorem binomialRandom_real_free_le
    {W : Type*} [Fintype W] (H : SimpleGraph W) [Fintype H.Subgraph]
    {n : ℕ} (hn : 2 * (Fintype.card W) ^ 2 ≤ n) (p : I) (hp : 0 < (p : ℝ)) :
    G(Fin n, p).real {G | H.Free G} ≤
      ∑ J : H.Subgraph, if 0 < Nat.card J.edgeSet then
        4 * ((Fintype.card W).descFactorial (Nat.card J.verts) : ℝ) /
          ((n : ℝ) ^ Nat.card J.verts * (p : ℝ) ^ Nat.card J.edgeSet)
      else 0 := by
  classical
  have hfree : {G : SimpleGraph (Fin n) | H.Free G} =
      {G | ∀ φ ∈ (Finset.univ : Finset (W ↪ Fin n)), G ∉ {G | H.map φ ≤ G}} := by
    ext G
    simp only [Set.mem_ofPred_eq, Free, isContained_iff_exists_le_comap, Finset.mem_univ,
      forall_const, not_exists, SimpleGraph.map_le_iff_le_comap]
  have hS_eq : ∑ φ ∈ (Finset.univ : Finset (W ↪ Fin n)), G(Fin n, p).real {G | H.map φ ≤ G} =
      (n.descFactorial (Fintype.card W) : ℝ) * (p : ℝ) ^ Nat.card H.edgeSet := by
    simp_rw [binomialRandom_real_map, Finset.sum_const, Finset.card_univ,
      Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul]
  have hdesc_pos : 0 < n.descFactorial (Fintype.card W) := Nat.descFactorial_pos.2 (by nlinarith)
  have hS : 0 < ∑ φ ∈ (Finset.univ : Finset (W ↪ Fin n)), G(Fin n, p).real {G | H.map φ ≤ G} :=
    hS_eq ▸ mul_pos (Nat.cast_pos.2 hdesc_pos) (pow_pos hp _)
  rw [hfree]
  refine (measureReal_forall_notMem_le (Finset.univ : Finset (W ↪ Fin n))
    (A := fun φ : W ↪ Fin n => {G | H.map φ ≤ G})
    (fun φ _ => measurableSet_setOf_le (H.map φ)) hS).trans ?_
  have hcov := sum_cov_map_le (V := Fin n) H p
  rw [Fintype.card_fin] at hcov
  refine (div_le_div_of_nonneg_right
    (le_of_eq_of_le (by simp_rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]) hcov)
    (sq_nonneg _)).trans ?_
  rw [hS_eq, Finset.sum_div]
  have hdesc_sq : (n : ℝ) ^ (2 * Fintype.card W) ≤
      4 * (n.descFactorial (Fintype.card W) : ℝ) ^ 2 := by
    rw [mul_comm, pow_mul, show (4 : ℝ) * (n.descFactorial (Fintype.card W) : ℝ) ^ 2 =
      (2 * (n.descFactorial (Fintype.card W) : ℝ)) ^ 2 by ring]
    gcongr
    exact_mod_cast Nat.pow_le_two_mul_descFactorial hn
  refine Finset.sum_le_sum fun J _ => ?_
  by_cases hJ : 0 < Nat.card J.edgeSet
  · simp only [hJ, ↓reduceIte]
    have hW2 : 1 < Fintype.card W := by
      obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.1 hJ).1
      induction e using Sym2.ind with | _ u v =>
      exact Fintype.one_lt_card_iff.2 ⟨u, v, (J.adj_sub (Subgraph.mem_edgeSet.1 he)).ne⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by nlinarith : 0 < n)
    have hv := natCard_subgraph_verts_le J
    have : Finite H.edgeSet := Set.toFinite _
    have he_le : Nat.card J.edgeSet ≤ Nat.card H.edgeSet :=
      Nat.card_le_card_of_injective _ (Set.inclusion_injective J.edgeSet_subset)
    rw [div_le_div_iff₀
      (sq_pos_of_pos (mul_pos (Nat.cast_pos.2 hdesc_pos) (pow_pos hp _))) (by positivity)]
    calc
      _ = ((Fintype.card W).descFactorial (Nat.card J.verts) : ℝ) *
            ((n : ℝ) ^ (2 * Fintype.card W - Nat.card J.verts) * (n : ℝ) ^ Nat.card J.verts) *
            ((p : ℝ) ^ (2 * Nat.card H.edgeSet - Nat.card J.edgeSet) *
              (p : ℝ) ^ Nat.card J.edgeSet) := by ring
      _ = ((Fintype.card W).descFactorial (Nat.card J.verts) : ℝ) *
            (n : ℝ) ^ (2 * Fintype.card W) * (p : ℝ) ^ (2 * Nat.card H.edgeSet) := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
      _ ≤ ((Fintype.card W).descFactorial (Nat.card J.verts) : ℝ) *
            (4 * (n.descFactorial (Fintype.card W) : ℝ) ^ 2) *
            (p : ℝ) ^ (2 * Nat.card H.edgeSet) := by gcongr
      _ = _ := by
        rw [mul_comm 2 (Nat.card H.edgeSet), pow_mul]
        ring
  · simp only [hJ, ↓reduceIte, zero_div, le_rfl]

/-! ### Second-moment 1-statement -/

/-- **Above the subgraph threshold (1-statement)** [FriezeKaronski2016, Section 5.1, Theorem 5.3]:
if every subgraph `J` of `H` with at least one edge satisfies `n ^ v(J) * p(n) ^ e(J) → ∞`, then
`G(Fin n, p n)` contains `H` with probability tending to `1`. **Deviation from Frieze–Karoński
Theorem 5.3:** the hypothesis is stated directly per subgraph rather than via
`p(n) * n ^ (1 / m(H)) → ∞`, and the equivalence between the two formulations (when `H` has at
least one edge) is not proved in Lean. When `H` is edgeless, the hypothesis holds vacuously and
`P(H ⊑ G(Fin n, p n)) = 1` for all `n ≥ |W|`. -/
theorem tendsto_binomialRandom_real_isContained_one {W : Type*} [Finite W] (H : SimpleGraph W)
    {p : ℕ → I}
    (hp : ∀ J : H.Subgraph, J.edgeSet.Nonempty →
      Tendsto (fun n : ℕ => (n : ℝ) ^ Nat.card J.verts * (p n : ℝ) ^ Nat.card J.edgeSet)
        atTop atTop) :
    Tendsto (fun n => G(Fin n, p n).real {G | H ⊑ G}) atTop (𝓝 1) := by
  classical
  have := Fintype.ofFinite W
  have := Fintype.ofFinite H.Subgraph
  by_cases hE : H.edgeSet.Nonempty
  · have hTop : (⊤ : H.Subgraph).edgeSet.Nonempty := by simpa using hE
    have hTop_card : 0 < Nat.card (⊤ : H.Subgraph).edgeSet := by
      rw [Subgraph.edgeSet_top]
      have : Finite H.edgeSet := Set.toFinite _
      exact Nat.card_pos_iff.2 ⟨⟨hE.some, hE.some_mem⟩, ‹_›⟩
    let bound : H.Subgraph → ℕ → ℝ := fun J n =>
      if 0 < Nat.card J.edgeSet then
        4 * ((Fintype.card W).descFactorial (Nat.card J.verts) : ℝ) /
          ((n : ℝ) ^ Nat.card J.verts * (p n : ℝ) ^ Nat.card J.edgeSet)
      else 0
    have hbound : Tendsto (fun n => ∑ J : H.Subgraph, bound J n) atTop (𝓝 0) := by
      have hterm : ∀ J : H.Subgraph, Tendsto (bound J) atTop (𝓝 0) := fun J => by
        dsimp only [bound]
        split_ifs with hJ
        · have hJne : J.edgeSet.Nonempty := by
            obtain ⟨⟨e, he⟩, _⟩ := Nat.card_pos_iff.1 hJ
            exact ⟨e, he⟩
          exact (hp J hJne).const_div_atTop _
        · exact tendsto_const_nhds
      simpa using tendsto_finsetSum Finset.univ fun J _ => hterm J
    have hfree : Tendsto (fun n => G(Fin n, p n).real {G | H.Free G}) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hbound
      filter_upwards [eventually_ge_atTop (2 * Fintype.card W ^ 2),
        (hp ⊤ hTop).eventually_gt_atTop 0] with n hn hnp
      have hp_pos : 0 < (p n : ℝ) := by
        refine lt_of_le_of_ne (p n).property.1 ?_
        intro hp0
        rw [← hp0, zero_pow hTop_card.ne', mul_zero] at hnp
        exact lt_irrefl 0 hnp
      exact binomialRandom_real_free_le H hn (p n) hp_pos
    have h := hfree.const_sub 1
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    have hcompl : {G : SimpleGraph (Fin n) | H.Free G} = {G | H ⊑ G}ᶜ := by
      rw [Set.compl_ofPred]
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_isContained H), sub_sub_cancel]
  · rw [Set.not_nonempty_iff_eq_empty, edgeSet_eq_empty] at hE
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Fintype.card W)] with n hn
    have hset : {G : SimpleGraph (Fin n) | H ⊑ G} = Set.univ := by
      ext G
      simp [hE, bot_isContained_iff_card_le, hn]
    rw [hset, probReal_univ]

end Cslib.ForMathlib.SimpleGraph
