/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Foundations.Combinatorics.Expander.Cheeger
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
import CslibFrontier.Computability.Complexity.Classes.P.Complement
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Graph Small-Set Expansion Hypothesis (`SmallSetExpansionHypothesis`)

For a `d`-regular graph `G = (V, E)` (`d ≥ 1`) and a nonempty vertex set `S ⊆ V`, the *normalized
edge expansion* is `Φ_G(S) = |E(S, V \ S)| / (d · |S|)`
(`Cslib.Complexity.normalizedEdgeExpansion`), connecting directly to
`Cslib.RotationMap.edgeExpansion` via
`Cslib.Complexity.edgeExpansion_div_le_normalizedEdgeExpansion`.

[Raghavendra and Steurer][RaghavendraSteurer2010] introduced the *Small-Set Expansion Hypothesis*
(`Cslib.Complexity.SmallSetExpansionHypothesis`), conjecturing that for every `η ∈ (0, 1/2)` there
exists `δ ∈ (0, 1/2]` such that the promise gap problem `Cslib.Complexity.smallSetExpansionGap η δ`
— distinguishing `d`-regular graphs having a subset `S` of volume `|S| / |V| ∈ [δ / 2, δ]` with
`Φ_G(S) ≤ η` from `d`-regular graphs in which every nonempty subset `S` of volume `|S| / |V| ≤ δ`
has `Φ_G(S) ≥ 1 - η` — is `NP`-hard (`Cslib.Complexity.PromiseProblem.NPHard`). Raghavendra and
Steurer proved that Small-Set Expansion implies the Unique Games Conjecture. Relative to
[RaghavendraSteurer2010], instances are represented as simple `d`-regular graphs via
`Graph.induced` (without self-loops or parallel edges), parameters `η, δ : ℚ` are rational, and
yes-instances use the dyadic volume band `[δ / 2, δ]` together with `2 ≤ δ * |V|` (`IsValidFor`) so
no exact integer divisibility `δ * |V| ∈ ℕ` is required for a nonempty witness subset to exist.

This module establishes:

* Bridge from `Cslib.RotationMap.edgeExpansion` on simple rotation maps to `normalizedEdgeExpansion`
  (`edgeExpansion_div_le_normalizedEdgeExpansion`).
* **Membership in `PromiseNP`** (`smallSetExpansionGap_mem_PromiseNP`) for all rational parameters
  `0 ≤ η` and `0 ≤ δ`, via a polynomial-time subset-mask verifier clearing denominators.
* **Exact `P` vs `NP` equivalence under `SmallSetExpansionHypothesis`**
  (`SmallSetExpansionHypothesis.P_eq_NP_iff_forall_mem_PromiseP` and
  `SmallSetExpansionHypothesis.exists_notMem_PromiseP_of_P_ne_NP`).

## Main definitions

* `Cslib.Complexity.RegularGraphInstance`, `Cslib.Complexity.encRegularGraphInstance`: encoded pairs
  `(graph, degree)`.
* `Cslib.Complexity.normalizedEdgeExpansion`: normalized edge expansion `|E(S, Sᶜ)| / (d · |S|)`.
* `Cslib.Complexity.RegularGraphInstance.IsValidFor`,
  `Cslib.Complexity.smallSetExpansionGap`: the `Gap-Small-Set-Expansion(η, δ)` promise problem on
  `PromiseProblem RegularGraphInstance` [RaghavendraSteurer2010].
* `Cslib.Complexity.SmallSetExpansionHypothesis`: the Raghavendra–Steurer Small-Set Expansion
  Hypothesis [RaghavendraSteurer2010].

## Main results

* `Cslib.Complexity.edgeExpansion_div_le_normalizedEdgeExpansion`: bridge from
  `Cslib.RotationMap.edgeExpansion` on simple rotation maps.
* `Cslib.Complexity.smallSetExpansionGap_mem_PromiseNP`: `smallSetExpansionGap η δ ∈ PromiseNP` for
  `0 ≤ η` and `0 ≤ δ`.
* `Cslib.Complexity.SmallSetExpansionHypothesis.P_eq_NP_iff_forall_mem_PromiseP`,
  `Cslib.Complexity.SmallSetExpansionHypothesis.exists_notMem_PromiseP_of_P_ne_NP`: exact
  relationship between `SmallSetExpansionHypothesis`, `PromiseP`, and `P` vs `NP`.

## References

* [P. Raghavendra, D. Steurer, *Graph expansion and the unique games
  conjecture*][RaghavendraSteurer2010]
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM ComputableInPolyTime

/-- An encoded graph paired with its regularity degree `degree`. -/
@[ext]
structure RegularGraphInstance where
  /-- The underlying undirected graph. -/
  graph : Graph
  /-- Regularity degree `d`. -/
  degree : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `RegularGraphInstance`. -/
enc_structure encRegularGraphInstance : RegularGraphInstance where
  graph : encGraph,
  degree : encNat

attribute [fun_prop] encRegularGraphInstance_graph_polyTime
  encRegularGraphInstance_degree_polyTime encRegularGraphInstance_mk_polyTime

/-- **Normalized edge expansion** `Φ_G(S) = |E(S, Sᶜ)| / (d · |S|)` of a vertex set `S` in a finite
simple graph `G` with degree parameter `d` [RaghavendraSteurer2010]. -/
@[expose] def normalizedEdgeExpansion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V) : ℚ :=
  (#(G.interedges S Sᶜ) : ℚ) / ((d : ℚ) * #S)

/-- Normalized edge expansion is nonnegative. -/
theorem normalizedEdgeExpansion_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V) :
    0 ≤ normalizedEdgeExpansion G d S :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- **Bridge to `Cslib.RotationMap.edgeExpansion`**: for a simple `d`-regular rotation map `R`
(`d ≥ 1`) and any nonempty vertex subset `S` of size at most `|V| / 2`, `R.edgeExpansion / d` lower
bounds `normalizedEdgeExpansion R.toSimpleGraph d S`. -/
theorem edgeExpansion_div_le_normalizedEdgeExpansion {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (hd : 1 ≤ d) (R : Cslib.RotationMap V (Fin d)) (hR : R.IsSimple)
    {S : Finset V} (hne : S.Nonempty) (hS : 2 * #S ≤ Fintype.card V) :
    R.edgeExpansion / d ≤ (normalizedEdgeExpansion R.toSimpleGraph d S : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.2 hne.card_pos
  have hle := R.edgeExpansion_mul_card_le hS
  rw [← hR.card_interedges S Sᶜ] at hle
  simp only [normalizedEdgeExpansion, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul]
  rw [div_le_div_iff₀ hd_pos (mul_pos hd_pos hS_pos)]
  calc
    R.edgeExpansion * ((d : ℝ) * #S) = (d : ℝ) * (R.edgeExpansion * #S) := by ring
    _ ≤ (d : ℝ) * #(R.toSimpleGraph.interedges S Sᶜ) :=
      mul_le_mul_of_nonneg_left hle hd_pos.le
    _ = #(R.toSimpleGraph.interedges S Sᶜ) * (d : ℝ) := mul_comm _ _

/-- Validity predicate for a `d`-regular small-set expansion instance at volume parameter `δ`:
`x.degree ≥ 1`, `x.graph.induced` is `x.degree`-regular, and `2 ≤ δ * |V|`. In the intended
range `0 < δ ≤ 1 / 2`, the volume interval `[δ |V| / 2, δ |V|]` therefore contains the size
of a nonempty subset. This predicate alone imposes no upper bound on `δ`. -/
@[expose] def RegularGraphInstance.IsValidFor (x : RegularGraphInstance) (δ : ℚ) : Prop :=
  1 ≤ x.degree ∧
  x.graph.induced.IsRegularOfDegree x.degree ∧
  (2 : ℚ) ≤ δ * Fintype.card {v // v ∈ x.graph.vertices}

/-- **`Gap-Small-Set-Expansion(η, δ)`** as a `PromiseProblem RegularGraphInstance`
[RaghavendraSteurer2010]:
* **Yes-instances**: valid `d`-regular graphs admitting a vertex subset `S` with
  `(δ / 2) |V| ≤ |S| ≤ δ |V|` and `Φ_G(S) ≤ η`.
* **No-instances**: valid `d`-regular graphs (with `η < 1 - η`) in which every nonempty vertex
  subset `S` with `|S| ≤ δ |V|` has `Φ_G(S) ≥ 1 - η`. -/
@[expose] def smallSetExpansionGap (η δ : ℚ) : PromiseProblem RegularGraphInstance where
  yes := {x | x.IsValidFor δ ∧
    ∃ S : Finset {v // v ∈ x.graph.vertices},
      (δ / 2) * Fintype.card {v // v ∈ x.graph.vertices} ≤ #S ∧
      (#S : ℚ) ≤ δ * Fintype.card {v // v ∈ x.graph.vertices} ∧
      normalizedEdgeExpansion x.graph.induced x.degree S ≤ η}
  no := {x | x.IsValidFor δ ∧ η < 1 - η ∧
    ∀ S : Finset {v // v ∈ x.graph.vertices},
      S.Nonempty →
      (#S : ℚ) ≤ δ * Fintype.card {v // v ∈ x.graph.vertices} →
      1 - η ≤ normalizedEdgeExpansion x.graph.induced x.degree S}
  disjoint := by
    refine Set.disjoint_left.2 fun x ⟨⟨_, _, hvol⟩, S, hlo, hhi, hexp⟩ ⟨_, hgap, hall⟩ => ?_
    have h1 : (1 : ℚ) ≤ #S := by linarith
    have hpos : 0 < #S := by exact_mod_cast (show (0 : ℚ) < #S by linarith)
    have hge := hall S (Finset.card_pos.1 hpos) hhi
    linarith

/-- **Graph Small-Set Expansion Hypothesis (`SSEH`)**, as a hypothesis [RaghavendraSteurer2010]:
for every rational expansion parameter `η ∈ (0, 1/2)`, there exists a rational volume threshold
`δ ∈ (0, 1/2]` such that `smallSetExpansionGap η δ` is `NP`-hard under deterministic polynomial-time
promise reductions. -/
@[expose] def SmallSetExpansionHypothesis : Prop :=
  ∀ η : ℚ, 0 < η → η < 1 / 2 →
    ∃ δ : ℚ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      PromiseProblem.NPHard encRegularGraphInstance (smallSetExpansionGap η δ)

private theorem card_interedges_induced_eq_sum (G : Graph)
    (l : List ℕ) (hnd : l.Nodup) (hl : ∀ u ∈ l, u ∈ G.distinctVertices) :
    let S : Finset {v // v ∈ G.vertices} :=
      l.toFinset.subtype (· ∈ G.vertices)
    #(G.induced.interedges S Sᶜ) =
      (l.flatMap fun u =>
        G.distinctVertices.filter fun v => !decide (v ∈ l) && G.adjBool u v).length := by
  classical
  intro S
  rw [List.length_flatMap]
  have hdv_nd := G.nodup_distinctVertices
  have hS_mem (x : {v // v ∈ G.vertices}) : x ∈ S ↔ x.val ∈ l := by
    simp [S]
  have hsum_finset :
      (l.map fun u =>
        (G.distinctVertices.filter fun v => !decide (v ∈ l) && G.adjBool u v).length).sum =
      ∑ u ∈ l.toFinset,
        (G.distinctVertices.toFinset.filter fun v => v ∉ l ∧ G.toSimpleGraph.Adj u v).card := by
    rw [← List.sum_toFinset _ hnd]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← List.toFinset_card_of_nodup (hdv_nd.filter _)]
    congr 1
    ext v
    simp [Graph.mem_distinctVertices]
  rw [hsum_finset, ← Finset.card_sigma]
  refine Finset.card_bij
    (fun uv huv => ⟨uv.1.val, uv.2.val⟩)
    (fun uv huv => ?_)
    (fun uv₁ _ uv₂ _ heq => ?_)
    (fun p hp => ?_)
  · obtain ⟨h1, h2, hadj⟩ := G.induced.mem_interedges_iff.1 huv
    rw [hS_mem] at h1
    rw [Finset.mem_compl, hS_mem] at h2
    exact Finset.mem_sigma.2 ⟨List.mem_toFinset.2 h1,
      Finset.mem_filter.2 ⟨List.mem_toFinset.2 (Graph.mem_distinctVertices.2 uv.2.property),
        h2, G.induced_adj.1 hadj⟩⟩
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 heq
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (eq_of_heq h2))
  · obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.1 hp
    obtain ⟨hvp, hnotl, hadj⟩ := Finset.mem_filter.1 hp2
    have huV : p.1 ∈ G.vertices :=
      Graph.mem_distinctVertices.1 (hl p.1 (List.mem_toFinset.1 hp1))
    have hvV : p.2 ∈ G.vertices :=
      Graph.mem_distinctVertices.1 (List.mem_toFinset.1 hvp)
    refine ⟨(⟨p.1, huV⟩, ⟨p.2, hvV⟩), G.induced.mk_mem_interedges_iff.2 ⟨?_, ?_, hadj⟩, rfl⟩
    · exact (hS_mem _).2 (List.mem_toFinset.1 hp1)
    · exact Finset.mem_compl.2 ((hS_mem _).not.2 hnotl)

/-- Clearing rational denominators characterizes the polynomial-time small-set witness check on any
duplicate-free list of declared vertices. -/
private theorem smallSetExpansion_check_iff {η δ : ℚ} (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ)
    (x : RegularGraphInstance) (l : List ℕ) (hnd : l.Nodup)
    (hl : ∀ u ∈ l, u ∈ x.graph.distinctVertices) :
    (decide (1 ≤ x.degree) && decide (1 ≤ l.length) &&
      decide (l.length * δ.den ≤ δ.num.toNat * x.graph.distinctVertices.length) &&
      decide ((l.flatMap fun u => x.graph.distinctVertices.filter fun v =>
        !decide (v ∈ l) && x.graph.adjBool u v).length * η.den ≤
        η.num.toNat * x.degree * l.length)) = true ↔
      1 ≤ x.degree ∧ l.toFinset.Nonempty ∧
      (#l.toFinset : ℚ) ≤ δ * Fintype.card {v // v ∈ x.graph.vertices} ∧
      normalizedEdgeExpansion x.graph.induced x.degree
        (l.toFinset.subtype (· ∈ x.graph.vertices)) ≤ η := by
  have hrat_eq {q : ℚ} (hq : 0 ≤ q) : q = (q.num.toNat : ℚ) / q.den := by
    have hnum : (q.num.toNat : ℚ) = (q.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
    rw [hnum, Rat.num_div_den]
  have hδ_eq : δ = (δ.num.toNat : ℚ) / δ.den := hrat_eq hδ0
  have hη_eq : η = (η.num.toNat : ℚ) / η.den := hrat_eq hη0
  have hcardF : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  have hcardS : (l.toFinset.subtype (· ∈ x.graph.vertices)).card = l.length := by
    have hsub : ∀ u ∈ l.toFinset, u ∈ x.graph.vertices := fun u hu =>
      Graph.mem_distinctVertices.1 (hl u (List.mem_toFinset.1 hu))
    have hmap : (l.toFinset.subtype (· ∈ x.graph.vertices)).map (.subtype _) = l.toFinset :=
      (Finset.subtype_map _).trans (Finset.filter_eq_self.2 hsub)
    rw [← Finset.card_map (.subtype _), hmap, hcardF]
  have hcardV : Fintype.card {v // v ∈ x.graph.vertices} = x.graph.distinctVertices.length := by
    rw [Graph.card_vertexSubtype, Graph.length_distinctVertices]
  have hinter := card_interedges_induced_eq_sum x.graph l hnd hl
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  set E_cnt := (l.flatMap fun u =>
    x.graph.distinctVertices.filter fun v => !decide (v ∈ l) && x.graph.adjBool u v).length
  constructor
  · rintro ⟨⟨⟨hdeg, hlen⟩, hvol_nat⟩, hexp_nat⟩
    refine ⟨hdeg, Finset.card_pos.1 (by omega), ?_, ?_⟩
    · rw [hδ_eq, hcardF, hcardV, div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.2 δ.den_pos)]
      exact_mod_cast hvol_nat
    · simp only [normalizedEdgeExpansion, hinter, hcardS]
      have hdS_pos : (0 : ℚ) < (x.degree : ℚ) * l.length :=
        mul_pos (Nat.cast_pos.2 hdeg) (Nat.cast_pos.2 hlen)
      rw [hη_eq, div_le_div_iff₀ hdS_pos (Nat.cast_pos.2 η.den_pos)]
      have hcast : ((E_cnt * η.den : ℕ) : ℚ) ≤ ((η.num.toNat * x.degree * l.length : ℕ) : ℚ) := by
        exact_mod_cast hexp_nat
      simp only [Nat.cast_mul] at hcast
      linarith
  · rintro ⟨hdeg, hne, hvol_q, hexp_q⟩
    have hlen : 1 ≤ l.length := hcardF ▸ hne.card_pos
    refine ⟨⟨⟨hdeg, hlen⟩, ?_⟩, ?_⟩
    · rw [hδ_eq, hcardF, hcardV, div_mul_eq_mul_div,
        le_div_iff₀ (Nat.cast_pos.2 δ.den_pos)] at hvol_q
      exact_mod_cast hvol_q
    · simp only [normalizedEdgeExpansion, hinter, hcardS] at hexp_q
      have hdS_pos : (0 : ℚ) < (x.degree : ℚ) * l.length :=
        mul_pos (Nat.cast_pos.2 hdeg) (Nat.cast_pos.2 hlen)
      rw [hη_eq, div_le_div_iff₀ hdS_pos (Nat.cast_pos.2 η.den_pos)] at hexp_q
      have hnat : ((E_cnt * η.den : ℕ) : ℚ) ≤ ((η.num.toNat * x.degree * l.length : ℕ) : ℚ) := by
        simp only [Nat.cast_mul]
        linarith
      exact_mod_cast hnat

/-- **Every small-set expansion gap problem with `0 ≤ η` and `0 ≤ δ` lies in `PromiseNP`**:
a subset mask selects a nonempty set `S` of declared vertices and verifies `|S| ≤ δ |V|` and
`Φ_G(S) ≤ η` in polynomial time by clearing rational denominators. -/
theorem smallSetExpansionGap_mem_PromiseNP {η δ : ℚ} (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ) :
    smallSetExpansionGap η δ ∈ PromiseNP encRegularGraphInstance := by
  let vs : RegularGraphInstance → List ℕ := fun x => x.graph.distinctVertices
  let check : RegularGraphInstance × List ℕ → Bool := fun p =>
    decide (1 ≤ p.1.degree) &&
    decide (1 ≤ p.2.length) &&
    decide (p.2.length * δ.den ≤ δ.num.toNat * p.1.graph.distinctVertices.length) &&
    decide ((p.2.flatMap fun u =>
      p.1.graph.distinctVertices.filter fun v =>
        !decide (v ∈ p.2) && p.1.graph.adjBool u v).length * η.den ≤
      η.num.toNat * p.1.degree * p.2.length)
  have hvs : ComputableInPolyTime vs encRegularGraphInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (encRegularGraphInstance_graph_polyTime id')
  have hcheck : ComputableInPolyTime check
      (encWithEntries encRegularGraphInstance encNat) encBool := by
    unfold check
    fun_prop
  have hNP : {x : RegularGraphInstance | ∃ F : Finset ℕ, (∀ v ∈ F, v ∈ vs x) ∧
      1 ≤ x.degree ∧ F.Nonempty ∧
      (#F : ℚ) ≤ δ * Fintype.card {v // v ∈ x.graph.vertices} ∧
      normalizedEdgeExpansion x.graph.induced x.degree (F.subtype (· ∈ x.graph.vertices)) ≤ η} ∈
      NP encRegularGraphInstance :=
    mem_NP_of_subsetWitness hvs hcheck fun x l hnd hl =>
      smallSetExpansion_check_iff hη0 hδ0 x l hnd hl
  refine ⟨_, hNP, fun x ⟨⟨hdeg, _, hvol⟩, S, hlo, hhi, hexp⟩ => ?_,
    Set.disjoint_left.2 fun x ⟨F, hFvs, _, hFne, hFhi, hFexp⟩ ⟨_, hgap, hall⟩ => ?_⟩
  · have h1 : (1 : ℚ) ≤ #S := by linarith
    have hSpos : 0 < #S := by exact_mod_cast (show (0 : ℚ) < #S by linarith)
    let F : Finset ℕ := S.map (.subtype _)
    have hsub : F.subtype (· ∈ x.graph.vertices) = S := by
      ext u
      simp [F, u.property]
    refine ⟨F, fun v hv => ?_, hdeg, by simpa [F] using Finset.card_pos.1 hSpos,
      by simpa [F] using hhi, by simpa [hsub] using hexp⟩
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv
    exact Graph.mem_distinctVertices.2 u.property
  · let S := F.subtype (· ∈ x.graph.vertices)
    have hScard : #S = #F := by
      have hmap : S.map (.subtype _) = F :=
        (Finset.subtype_map _).trans
          (Finset.filter_eq_self.2 fun v hv => Graph.mem_distinctVertices.1 (hFvs v hv))
      rw [← hmap, Finset.card_map]
    have hSne : S.Nonempty := Finset.card_pos.1 (hScard ▸ hFne.card_pos)
    have hge := hall S hSne (hScard ▸ hFhi)
    linarith

/-- Under `SmallSetExpansionHypothesis`, `P encBits = NP encBits` holds if and only if every
small-set expansion gap problem `smallSetExpansionGap η δ` (`0 < η < 1/2`, `0 < δ ≤ 1/2`) belongs
to `PromiseP`. -/
theorem SmallSetExpansionHypothesis.P_eq_NP_iff_forall_mem_PromiseP
    (hSSE : SmallSetExpansionHypothesis) :
    P encBits = NP encBits ↔
      ∀ η : ℚ, 0 < η → η < 1 / 2 → ∀ δ : ℚ, 0 < δ → δ ≤ 1 / 2 →
        smallSetExpansionGap η δ ∈ PromiseP encRegularGraphInstance := by
  constructor
  · intro hPNP η hη0 _ δ hδ0 _
    have hS : cnfDecoder.decode ⁻¹' SAT ∈ NP encBits :=
      PolyTimeReducible.mem_NP ⟨cnfDecoder.decode, cnfDecoder.computableInPolyTime,
        fun _ => Iff.rfl⟩ CookLevin.SAT_npComplete.1
    have hSAT : SAT ∈ P encCNF :=
      PolyTimeReducible.mem_P ⟨encCNF, id'.of_enc_eq fun _ => rfl,
        fun φ => by simp only [Set.mem_preimage, cnfDecoder.decode_enc]⟩ (hPNP.symm ▸ hS)
    have hPNP_reg : P encRegularGraphInstance = NP encRegularGraphInstance :=
      SAT_mem_P_iff.1 hSAT encRegularGraphInstance
    have hProm : PromiseP encRegularGraphInstance = PromiseNP encRegularGraphInstance :=
      PromiseP_eq_PromiseNP_iff.2 hPNP_reg
    exact hProm ▸ smallSetExpansionGap_mem_PromiseNP hη0.le hδ0.le
  · intro hall
    obtain ⟨δ, hδ0, hδle, hhard⟩ := hSSE (1 / 4) (by norm_num) (by norm_num)
    exact hhard.P_eq_NP_of_mem_PromiseP (hall (1 / 4) (by norm_num) (by norm_num) δ hδ0 hδle)
      encBits

/-- Under `SmallSetExpansionHypothesis` and `P ≠ NP`, every `η ∈ (0, 1/2)` admits `δ ∈ (0, 1/2]`
for which `smallSetExpansionGap η δ` lies in `PromiseNP \ PromiseP`. -/
theorem SmallSetExpansionHypothesis.exists_notMem_PromiseP_of_P_ne_NP
    (hSSE : SmallSetExpansionHypothesis) (hPNP : P encBits ≠ NP encBits)
    {η : ℚ} (hη0 : 0 < η) (hη : η < 1 / 2) :
    ∃ δ : ℚ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      smallSetExpansionGap η δ ∈ PromiseNP encRegularGraphInstance ∧
      smallSetExpansionGap η δ ∉ PromiseP encRegularGraphInstance := by
  obtain ⟨δ, hδ0, hδle, hhard⟩ := hSSE η hη0 hη
  exact ⟨δ, hδ0, hδle, smallSetExpansionGap_mem_PromiseNP hη0.le hδ0.le,
    hhard.notMem_PromiseP hPNP⟩

end Cslib.Complexity
