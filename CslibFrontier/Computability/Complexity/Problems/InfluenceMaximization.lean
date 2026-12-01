/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.GameTheory.Network.InfluenceMaximization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Hardness and Inapproximability of Network Influence Maximization

This module formalizes Exercise 24.3(a)–(b) of [Kleinberg2007] (Section 24.4, p. 623, and
Exercises, p. 632; originally [KempeKleinbergTardos2003]), establishing both `NP`-hardness of
exact influence maximization in the Independent Cascade Model and `NP`-hardness of
`n ^ (1 - ε)`-approximation in the General Threshold and Order-Independent Cascade Models:

1. **Independent Cascade Influence Maximization (`ICInfluence`, Exercise 24.3(a)):**
   An `InfluenceMaxInstance` encodes a weighted directed network (`ICNetwork`, with unary
   vertex count `numVertices` and rational directed edges `ICEdge`), a binary seed budget
   `budget`, and a binary target expected influence `target`. Every valid network embeds directly
   into `Cslib.GameTheory.Network.IndependentCascadeModel`. Reducing from `VertexCover` via a
   bipartite directed graph of vertex nodes and edge nodes with unit-probability directed edges
   proves `VertexCover ≤ₚ ICInfluence` and `ICInfluence_npHard`.
2. **Deterministic Sharp-Threshold General Threshold / Cascade Networks (`SharpThresholdNetwork`,
   Exercise 24.3(a)–(b)):**
   Following [Kleinberg2007], Section 24.3 case (i) (p. 621), each vertex `v < numVertices` has an
   integer activation threshold `τ_v ≥ 1` and activates deterministically once at least `τ_v` of
   its incoming neighbors are active (`toGeneralThresholdModel`, `toCascadeModel`). For every
   `SharpThresholdNetwork`, expected influence under both `GeneralThresholdModel.influence` and
   `CascadeModel.influence` equals the cardinality of the deterministic fixed point `detFinal`,
   which is polynomial-time computable (`detFinalBits`), placing `SharpThresholdInfluence` in `NP`.
3. **`n ^ (1 - ε)` Inapproximability (`GapSharpThresholdInfluence`, Exercise 24.3(b)):**
   Appending a layer of `M = (m_V + m_E + 4) ^ d` amplifier nodes (each with incoming edges from
   all `m_E` edge nodes and sharp threshold `m_E`) to the bipartite vertex-cover gadget amplifies
   the YES/NO influence gap beyond `n ^ (1 - ε)` for every `0 < ε < 1` while keeping the instance
   polynomial-sized. This proves `PromiseProblem.NPHard` for `GapSharpThresholdInfluence ε`
   (`GapSharpThresholdInfluence_npHard`), `NPComplete` for `SharpThresholdInfluence`, and that for
   every `ε > 0`, any polynomial-time `n ^ (1 - ε)`-approximation algorithm (returning either a
   feasible seed list or a rational value estimate) implies `P = NP`
   (`P_eq_NP_of_sharpThreshold_approx`, `P_eq_NP_of_sharpThreshold_valueApprox`).

## Main definitions

* `Cslib.Complexity.ICEdge`, `Cslib.Complexity.ICNetwork`,
  `Cslib.Complexity.InfluenceMaxInstance`, `Cslib.Complexity.ICInfluence`: encoded Independent
  Cascade influence maximization problem and its `enc_structure` encodings.
* `Cslib.Complexity.SharpThresholdNetwork`, `Cslib.Complexity.SharpThresholdInstance`,
  `Cslib.Complexity.SharpThresholdInfluence`, `Cslib.Complexity.GapSharpThresholdInfluence`:
  encoded deterministic sharp-threshold General Threshold / Cascade networks, decision problem,
  and `n ^ (1 - ε)` gap promise problem.

## Main results

* `Cslib.Complexity.polyTimeReducible_VertexCover_ICInfluence`,
  `Cslib.Complexity.ICInfluence_npHard`: `NP`-hardness of Independent Cascade influence
  maximization ([Kleinberg2007], Section 24.4, p. 623, and Exercise 24.3(a), p. 632;
  [KempeKleinbergTardos2003]).
* `Cslib.Complexity.SharpThresholdNetwork.toCascadeModel_prob_eq`,
  `Cslib.Complexity.SharpThresholdNetwork.influence_eq_card_detFinal`: exact equivalence with
  [Kleinberg2007], Section 24.3 case (i) (p. 621), and deterministic evaluation of expected
  influence.
* `Cslib.Complexity.SharpThresholdInfluence_npComplete`: `NP`-completeness of sharp-threshold
  influence maximization.
* `Cslib.Complexity.polyTimeReducible_VertexCover_GapSharpThresholdInfluence`,
  `Cslib.Complexity.GapSharpThresholdInfluence_npHard`: `NP`-hardness of the `n ^ (1 - ε)`
  influence gap problem for every `0 < ε < 1` ([Kleinberg2007], Section 24.4, p. 623, and
  Exercise 24.3(b), p. 632; [KempeKleinbergTardos2003]).
* `Cslib.Complexity.P_eq_NP_of_sharpThreshold_approx`,
  `Cslib.Complexity.P_eq_NP_of_sharpThreshold_valueApprox`: for every `ε > 0`, any
  polynomial-time `n ^ (1 - ε)`-approximation algorithm for sharp-threshold General Threshold /
  Cascade influence maximization implies `P = NP`.

## References

* [KempeKleinbergTardos2003]
* [Kleinberg2007]
* [Karp1972]
-/

public section

namespace Cslib.Complexity

open Cslib.GameTheory.Network MeasureTheory
open Turing.MultiTapeTM ComputableInPolyTime

private theorem card_filter_Ico_fin (n a b : ℕ) (h : a + b ≤ n) :
    (Finset.univ.filter fun v : Fin n => a ≤ v.val ∧ v.val < a + b).card = b := by
  conv_rhs => rw [← Fintype.card_fin b, ← Finset.card_univ]
  refine Finset.card_bij
    (fun (v : Fin n) hv =>
      (⟨v.val - a, by rcases (Finset.mem_filter.1 hv).2 with ⟨h1, h2⟩; omega⟩ : Fin b))
    (fun _ _ => Finset.mem_univ _)
    (fun v₁ hv₁ v₂ hv₂ heq => by
      rcases (Finset.mem_filter.1 hv₁).2 with ⟨h1, _⟩
      rcases (Finset.mem_filter.1 hv₂).2 with ⟨h2, _⟩
      have hv : v₁.val - a = v₂.val - a := congrArg Fin.val heq
      exact Fin.ext (by omega))
    fun (j : Fin b) _ => ⟨(⟨a + j.val, by have := j.isLt; omega⟩ : Fin n),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega, by have := j.isLt; dsimp; omega⟩,
      Fin.ext (by simp)⟩

private theorem card_filter_ge_fin (n a b : ℕ) (h : n = a + b) :
    (Finset.univ.filter fun v : Fin n => a ≤ v.val).card = b := by
  have heq : (Finset.univ.filter fun v : Fin n => a ≤ v.val) =
      Finset.univ.filter fun v : Fin n => a ≤ v.val ∧ v.val < a + b := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hv => ⟨hv, h ▸ v.isLt⟩, fun hv => hv.1⟩
  rw [heq]
  exact card_filter_Ico_fin n a b h.ge

private theorem mem_zipIdx_getElem {α : Type*} (l : List α) {j : ℕ} (hj : j < l.length) :
    (l[j], j) ∈ l.zipIdx := by
  refine List.mem_iff_getElem.2 ⟨j, by simp [hj], ?_⟩
  simp

private theorem nodup_zipIdx_list {α : Type*} (l : List α) : l.zipIdx.Nodup :=
  List.Nodup.of_map Prod.snd (by
    have hmap : l.zipIdx.map Prod.snd = List.range l.length := by
      refine List.ext_getElem (by simp) fun i hi _ => by simp
    rw [hmap]
    exact List.nodup_range)

/-! ## Part 1: Independent Cascade Influence Maximization (Exercise 24.3(a)) -/

/-- A directed edge `(src, dst)` carrying a rational activation probability `weight`. -/
@[ext]
structure ICEdge where
  /-- Source vertex label. -/
  src : ℕ
  /-- Destination vertex label. -/
  dst : ℕ
  /-- Rational edge weight / activation probability. -/
  weight : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ICEdge` with binary endpoints and rational weight. -/
enc_structure encICEdge : ICEdge where
  src : encNat,
  dst : encNat,
  weight : encRat

attribute [fun_prop] encICEdge_src_polyTime encICEdge_dst_polyTime
  encICEdge_weight_polyTime encICEdge_mk_polyTime

/-- A finite directed network on vertices `0, ..., numVertices - 1` with rational edge weights. -/
@[ext]
structure ICNetwork where
  /-- Number of vertices `n`, encoded in unary so input length is at least `n`. -/
  numVertices : ℕ
  /-- Directed weighted edges. -/
  edges : List ICEdge
  deriving DecidableEq, Repr, Inhabited

/-- Framed unary vertex count followed by the framed list of `ICEdge`s. -/
enc_structure encICNetwork : ICNetwork where
  numVertices : encUnary,
  edges : (encList encICEdge)

attribute [fun_prop] encICNetwork_numVertices_polyTime encICNetwork_edges_polyTime
  encICNetwork_mk_polyTime

/-- An instance of decision influence maximization: a weighted directed network, a seed budget `k`,
and an integer target expected influence. -/
@[ext]
structure InfluenceMaxInstance where
  /-- The underlying weighted directed network. -/
  network : ICNetwork
  /-- Maximum number of initial seed vertices. -/
  budget : ℕ
  /-- Target lower bound on expected activated nodes. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed `encICNetwork` followed by binary `budget` and binary `target`. -/
enc_structure encInfluenceMaxInstance : InfluenceMaxInstance where
  network : encICNetwork,
  budget : encNat,
  target : encNat

attribute [fun_prop] encInfluenceMaxInstance_network_polyTime
  encInfluenceMaxInstance_budget_polyTime encInfluenceMaxInstance_target_polyTime
  encInfluenceMaxInstance_mk_polyTime

namespace ICNetwork

/-- Well-formedness for an Independent Cascade network: all edge endpoints are in bounds, all edge
probabilities lie in `[0, 1]`, and no directed pair `(src, dst)` appears twice. -/
@[expose] def IsValidIC (N : ICNetwork) : Prop :=
  (∀ e ∈ N.edges, e.src < N.numVertices ∧ e.dst < N.numVertices ∧ 0 ≤ e.weight ∧ e.weight ≤ 1) ∧
    (N.edges.map fun e => (e.src, e.dst)).Nodup

/-- Directed graph on `Fin N.numVertices` induced by `N.edges`. -/
@[expose] def toDigraph (N : ICNetwork) : Digraph (Fin N.numVertices) where
  Adj u v := (N.edges.any fun e => e.src == u.val && e.dst == v.val) = true

instance instDecidableRelToDigraph (N : ICNetwork) : DecidableRel N.toDigraph.Adj :=
  fun u v => inferInstanceAs
    (Decidable ((N.edges.any fun e => e.src == u.val && e.dst == v.val) = true))

theorem toDigraph_adj_iff (N : ICNetwork) (u v : Fin N.numVertices) :
    N.toDigraph.Adj u v ↔ ∃ e ∈ N.edges, e.src = u.val ∧ e.dst = v.val := by
  simp [toDigraph]

/-- Edge activation probability extracted from `N.edges`, defaulting to `0` when absent or outside
`[0, 1]`. -/
noncomputable def edgeProbAt (N : ICNetwork) (u v : Fin N.numVertices) : ℝ :=
  match N.edges.find? fun e => e.src == u.val && e.dst == v.val with
  | some e => if 0 ≤ e.weight ∧ e.weight ≤ 1 then (e.weight : ℝ) else 0
  | none => 0

/-- Interpret any `ICNetwork` as an `IndependentCascadeModel` on `N.toDigraph`. -/
noncomputable def toIndependentCascadeModel (N : ICNetwork) :
    IndependentCascadeModel N.toDigraph where
  edgeProb := N.edgeProbAt
  edgeProb_nonneg u v := by
    dsimp only [edgeProbAt]
    split
    · split_ifs with hb
      · exact_mod_cast hb.1
      · exact le_rfl
    · exact le_rfl
  edgeProb_le_one u v := by
    dsimp only [edgeProbAt]
    split
    · split_ifs with hb
      · exact_mod_cast hb.2
      · exact zero_le_one
    · exact zero_le_one
  edgeProb_eq_zero_of_not_adj u v hnot := by
    unfold edgeProbAt
    have hnone : (N.edges.find? fun e => e.src == u.val && e.dst == v.val) = none := by
      rw [List.find?_eq_none]
      intro e he hmatch
      exact hnot ((N.toDigraph_adj_iff u v).2 ⟨e, he, by simpa using hmatch⟩)
    simp [hnone]

/-- On a valid Independent Cascade network, `toIndependentCascadeModel.edgeProb` agrees with the
listed edge weight on every listed edge. -/
theorem toIndependentCascadeModel_edgeProb_of_mem {N : ICNetwork} (hN : N.IsValidIC)
    {e : ICEdge} (he : e ∈ N.edges) (hu : e.src < N.numVertices)
    (hv : e.dst < N.numVertices) :
    N.toIndependentCascadeModel.edgeProb ⟨e.src, hu⟩ ⟨e.dst, hv⟩ = (e.weight : ℝ) := by
  have hmatch : (e.src == e.src && e.dst == e.dst) = true := by simp
  have hne : (N.edges.find? fun e' => e'.src == e.src && e'.dst == e.dst) ≠ none := by
    intro hnone
    exact (List.find?_eq_none.1 hnone e he) hmatch
  obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1 hne
  have he'_mem : e' ∈ N.edges := List.mem_of_find?_eq_some he'
  have he'_eq : e'.src = e.src ∧ e'.dst = e.dst := by
    simpa using List.find?_some he'
  have hpair : e' = e := by
    have hnd := hN.2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he'_mem
    have hij : i = j := by
      have hmap : (N.edges.map fun x => (x.src, x.dst))[j]'(by simp [hj]) =
          (N.edges.map fun x => (x.src, x.dst))[i]'(by simp [hi]) := by
        simp [he'_eq.1, he'_eq.2]
      exact ((List.Nodup.getElem_inj_iff hnd).1 hmap).symm
    subst hij
    rfl
  subst hpair
  have hb := (hN.1 e' he).2.2
  simp [toIndependentCascadeModel, edgeProbAt, he', hb.1, hb.2]

end ICNetwork

/-- **Independent Cascade Influence Maximization** ([Kleinberg2007], Section 24.4, p. 623, and
Exercise 24.3(a), p. 632; [KempeKleinbergTardos2003]): valid rational IC instances admitting a seed
set of size at most `budget` with expected influence at least `target`. -/
@[expose] def ICInfluence : Set InfluenceMaxInstance :=
  {x | x.network.IsValidIC ∧
    ∃ S : Finset (Fin x.network.numVertices),
      S.card ≤ x.budget ∧ (x.target : ℝ) ≤ x.network.toIndependentCascadeModel.influence S}

theorem mem_ICInfluence_iff {x : InfluenceMaxInstance} :
    x ∈ ICInfluence ↔ x.network.IsValidIC ∧
      ∃ S : Finset (Fin x.network.numVertices),
        S.card ≤ x.budget ∧ (x.target : ℝ) ≤ x.network.toIndependentCascadeModel.influence S :=
  Iff.rfl

/-- On any deterministic (`0`/`1`) Independent Cascade model where every edge of `G` has probability
`1`, expected influence from `S` equals the deterministic reachable-set size
`|liveReachable G S|`. -/
theorem influence_eq_card_liveReachable_of_unit {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} [DecidableRel G.Adj] (IC : IndependentCascadeModel G)
    (hunit : ∀ u v, G.Adj u v → IC.edgeProb u v = 1) (S : Finset V) :
    IC.influence S = ((liveReachable G S).card : ℝ) := by
  classical
  set M := IC.toCascadeModel.toGeneralThresholdModel
  have hsurv : ∀ (v : V) (X : Finset V),
      IC.toCascadeModel.survivalProb v X = if ∃ u ∈ X, G.Adj u v then 0 else 1 := by
    intro v X
    induction X using Finset.induction with
    | empty => simp
    | insert u X hu ih =>
      rw [IC.toCascadeModel.survivalProb_insert v hu, ih, IC.toCascadeModel_prob]
      by_cases hadj : G.Adj u v
      · have hex : ∃ w ∈ insert u X, G.Adj w v := ⟨u, Finset.mem_insert_self u X, hadj⟩
        simp only [hunit u v hadj, sub_self, mul_zero, hex, ↓reduceIte]
      · have hex : (∃ w ∈ insert u X, G.Adj w v) ↔ ∃ w ∈ X, G.Adj w v :=
          ⟨fun ⟨w, hw, hwv⟩ => (Finset.mem_insert.1 hw).elim
              (fun h => absurd (h ▸ hwv) hadj) fun h => ⟨w, h, hwv⟩,
            fun ⟨w, hw, hwv⟩ => ⟨w, Finset.mem_insert_of_mem hw, hwv⟩⟩
        simp only [IC.edgeProb_eq_zero_of_not_adj u v hadj, sub_zero, mul_one]
        exact (if_congr hex rfl rfl).symm
  have hthr : ∀ (v : V) (X : Finset V),
      M.thresholdFn v X = if ∃ u ∈ X, G.Adj u v then 1 else 0 := by
    intro v X
    simp only [M, CascadeModel.toGeneralThresholdModel_thresholdFn, hsurv v X]
    split_ifs <;> norm_num
  have hae : ∀ᵐ θ ∂thresholdMeasure V,
      ((M.thresholdFinal θ S).card : ℝ) = ((liveReachable G S).card : ℝ) := by
    filter_upwards [ae_mem_Ioo_thresholdMeasure V] with θ hθ
    have heq : M.thresholdFinal θ S = liveReachable G S := by
      refine Finset.Subset.antisymm ?_ ?_
      · refine M.thresholdFinal_subset_of_lt (subset_liveReachable G S) fun v hv => ?_
        have hno : ¬ ∃ u ∈ liveReachable G S, G.Adj u v := by
          rintro ⟨u, hu, huv⟩
          obtain ⟨s, hs, hp⟩ := mem_liveReachable.1 hu
          exact hv (mem_liveReachable.2 ⟨s, hs, hp.tail huv⟩)
        rw [hthr v (liveReachable G S)]
        simp only [hno, ↓reduceIte]
        exact (hθ v).1
      · intro v hv
        obtain ⟨s, hs, hp⟩ := mem_liveReachable.1 hv
        clear hv
        induction hp with
        | refl => exact M.subset_thresholdFinal θ S hs
        | @tail a b _ hab ih =>
          have hmem : b ∈ M.thresholdStep θ (M.thresholdFinal θ S) := by
            rw [M.mem_thresholdStep]
            right
            rw [hthr b (M.thresholdFinal θ S)]
            have hex : ∃ u ∈ M.thresholdFinal θ S, G.Adj u b := ⟨a, ih, hab⟩
            simp only [hex, ↓reduceIte]
            exact (hθ b).2.le
          rwa [M.thresholdStep_thresholdFinal] at hmem
    rw [heq]
  rw [IndependentCascadeModel.influence, CascadeModel.influence_eq_toGeneralThresholdModel,
    GeneralThresholdModel.influence_def, integral_congr_ae hae, integral_const, probReal_univ,
    one_smul]

/-! ### Reduction `VertexCover ≤ₚ ICInfluence` (Exercise 24.3(a)) -/

/-- Bipartite directed edges `(idxOf a, m_V + j)` and `(idxOf b, m_V + j)` connecting the
distinct vertices of `G` to its proper edges. -/
private def bipartiteEdgesUW (G : Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let mV := vs.length
  (VertexCover.properEdges G).zipIdx.flatMap fun p =>
    [(vs.idxOf p.1.1, mV + p.2), (vs.idxOf p.1.2, mV + p.2)]

private theorem computableInPolyTime_bipartiteEdgesUW :
    ComputableInPolyTime bipartiteEdgesUW encGraph encEdgeList := by
  have hvs : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hes : ComputableInPolyTime VertexCover.properEdges encGraph encEdgeList :=
    VertexCover.computableInPolyTime_properEdges
  have hmV : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary := (length_list encNat).comp hvs
  have hzip : ComputableInPolyTime (fun G : Graph => (VertexCover.properEdges G).zipIdx)
      encGraph (encList (encPair (encPair encNat encNat) encUnary)) :=
    (zipIdx (encPair encNat encNat)).comp hes
  refine flatMapWithInput hzip ?_
  have hidx (proj : (ℕ × ℕ) → ℕ)
      (hproj : ComputableInPolyTime proj (encPair encNat encNat) encNat) :
      ComputableInPolyTime (fun q : Graph × ((ℕ × ℕ) × ℕ) =>
        q.1.distinctVertices.idxOf (proj q.2.1))
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encNat :=
    unary_to_binary.comp (idxOfWithInput (hvs.comp (fst _ _))
      (hproj.comp ((fst _ _).comp (snd _ _))))
  have hidx1 := hidx Prod.fst (fst encNat encNat)
  have hidx2 := hidx Prod.snd (snd encNat encNat)
  have hdst : ComputableInPolyTime
      (fun q : Graph × ((ℕ × ℕ) × ℕ) => q.1.distinctVertices.length + q.2.2)
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encNat :=
    unary_to_binary.comp (unary_add.comp ((hmV.comp (fst _ _)).prod ((snd _ _).comp (snd _ _))))
  exact (cons (encPair encNat encNat)).comp
    ((hidx1.prod hdst).prod ((cons (encPair encNat encNat)).comp
      ((hidx2.prod hdst).prod (const []))))

/-- Embed a declared vertex subset `C` of `G` into the first `|G.distinctVertices|` nodes of
`Fin n`. -/
private def coverSeedFinset (G : Graph) (C : Finset ℕ) (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n =>
    ∃ hi : i.val < G.distinctVertices.length, G.distinctVertices[i.val]'hi ∈ C

private theorem card_coverSeedFinset {G : Graph} {C : Finset ℕ} {n : ℕ}
    (hn : G.distinctVertices.length ≤ n) (hCV : ∀ v ∈ C, v ∈ G.vertices) :
    (coverSeedFinset G C n).card = C.card := by
  refine Finset.card_bij
    (fun i hi => G.distinctVertices[i.val]'(Finset.mem_filter.1 hi).2.choose)
    (fun i hi => (Finset.mem_filter.1 hi).2.choose_spec)
    (fun _ _ _ _ heq => Fin.ext <|
      (List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices G)).1 heq)
    fun v hvC => ?_
  have hv : v ∈ G.distinctVertices := Graph.mem_distinctVertices.2 (hCV v hvC)
  have hlt : G.distinctVertices.idxOf v < G.distinctVertices.length :=
    List.idxOf_lt_length_of_mem hv
  refine ⟨⟨G.distinctVertices.idxOf v, lt_of_lt_of_le hlt hn⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, by simpa [List.getElem_idxOf hlt] using hvC⟩,
    by simp [List.getElem_idxOf hlt]⟩

private theorem val_lt_of_mem_coverSeedFinset {G : Graph} {C : Finset ℕ} {n : ℕ}
    {v : Fin n} (hv : v ∈ coverSeedFinset G C n) : v.val < G.distinctVertices.length :=
  (Finset.mem_filter.1 hv).2.choose

private theorem idxOf_mem_coverSeedFinset {G : Graph} {C : Finset ℕ} {n : ℕ}
    {v : ℕ} (hv : v ∈ G.distinctVertices) (hvC : v ∈ C)
    (hlt : G.distinctVertices.idxOf v < n) :
    (⟨G.distinctVertices.idxOf v, hlt⟩ : Fin n) ∈ coverSeedFinset G C n := by
  have hidx : G.distinctVertices.idxOf v < G.distinctVertices.length :=
    List.idxOf_lt_length_of_mem hv
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hidx,
    by simpa [List.getElem_idxOf hidx] using hvC⟩

/-- Bipartite Independent Cascade reduction from `VertexCover`: vertices `0, ..., m_V - 1` represent
`G.distinctVertices`, vertices `m_V, ..., m_V + m_E - 1` represent `VertexCover.properEdges G`,
each proper edge `e = (a, b)` receives unit-probability directed edges from its two endpoints, the
budget is `x.k`, and the target is `x.k + m_E`. -/
def vertexCoverToIC (x : VertexCoverInstance) : InfluenceMaxInstance :=
  let vs := x.graph.distinctVertices
  let es := VertexCover.properEdges x.graph
  let mV := vs.length
  let edges : List ICEdge :=
    es.zipIdx.flatMap fun ((a, b), j) =>
      [⟨vs.idxOf a, mV + j, 1⟩, ⟨vs.idxOf b, mV + j, 1⟩]
  ⟨⟨mV + es.length, edges⟩, x.k, x.k + es.length⟩

private theorem vertexCoverToIC_isValidIC (x : VertexCoverInstance) :
    (vertexCoverToIC x).network.IsValidIC := by
  set vs := x.graph.distinctVertices
  set es := VertexCover.properEdges x.graph
  set mV := vs.length
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [vertexCoverToIC, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨⟨⟨a, b⟩, j⟩, hmem, rfl | rfl⟩ := he
    · obtain ⟨hj, hget⟩ := List.mem_zipIdx' hmem
      have hab : (a, b) ∈ es := hget ▸ List.getElem_mem hj
      have ha : a ∈ vs := Graph.mem_distinctVertices.2 (VertexCover.mem_properEdges.1 hab).2.1
      have hidx : vs.idxOf a < mV := List.idxOf_lt_length_of_mem ha
      exact ⟨Nat.lt_add_right es.length hidx, Nat.add_lt_add_left hj mV, zero_le_one, le_rfl⟩
    · obtain ⟨hj, hget⟩ := List.mem_zipIdx' hmem
      have hab : (a, b) ∈ es := hget ▸ List.getElem_mem hj
      have hb : b ∈ vs := Graph.mem_distinctVertices.2 (VertexCover.mem_properEdges.1 hab).2.2.1
      have hidx : vs.idxOf b < mV := List.idxOf_lt_length_of_mem hb
      exact ⟨Nat.lt_add_right es.length hidx, Nat.add_lt_add_left hj mV, zero_le_one, le_rfl⟩
  · change (((es.zipIdx.flatMap fun p =>
        [(⟨vs.idxOf p.1.1, mV + p.2, 1⟩ : ICEdge),
          ⟨vs.idxOf p.1.2, mV + p.2, 1⟩]).map fun e => (e.src, e.dst))).Nodup
    rw [List.map_flatMap]
    refine List.nodup_flatMap.2 ⟨?_, ?_⟩
    · intro ⟨⟨a, b⟩, j⟩ hmem
      obtain ⟨hj, hget⟩ := List.mem_zipIdx' hmem
      have hab : (a, b) ∈ es := hget ▸ List.getElem_mem hj
      have hprop := VertexCover.mem_properEdges.1 hab
      have ha : a ∈ vs := Graph.mem_distinctVertices.2 hprop.2.1
      have hb : b ∈ vs := Graph.mem_distinctVertices.2 hprop.2.2.1
      have hne : vs.idxOf a ≠ vs.idxOf b := fun h =>
        hprop.2.2.2 (by
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
          rw [← h1, ← h2]
          simp [h])
      simp [hne]
    · refine List.Pairwise.imp_of_mem ?_ (nodup_zipIdx_list es)
      intro p₁ p₂ hp₁ hp₂ hne
      have hdisj : p₁.2 ≠ p₂.2 := by
        obtain ⟨h1, hg1⟩ := List.mem_zipIdx' hp₁
        obtain ⟨h2, hg2⟩ := List.mem_zipIdx' hp₂
        intro heq
        apply hne
        exact Prod.ext (by rw [hg1, hg2]; simp [heq]) heq
      intro q hq₁ hq₂
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq₁ hq₂
      rcases hq₁ with rfl | rfl <;> rcases hq₂ with h | h <;>
        exact hdisj (by have := congrArg Prod.snd h; dsimp at this; omega)

private theorem vertexCoverToIC_adj_iff (x : VertexCoverInstance)
    (u v : Fin (vertexCoverToIC x).network.numVertices) :
    (vertexCoverToIC x).network.toDigraph.Adj u v ↔
      ∃ j : Fin (VertexCover.properEdges x.graph).length,
        v.val = x.graph.distinctVertices.length + j.val ∧
        (u.val = x.graph.distinctVertices.idxOf (VertexCover.properEdges x.graph)[j].1 ∨
          u.val = x.graph.distinctVertices.idxOf (VertexCover.properEdges x.graph)[j].2) := by
  set vs := x.graph.distinctVertices
  set es := VertexCover.properEdges x.graph
  rw [ICNetwork.toDigraph_adj_iff]
  constructor
  · rintro ⟨e, he, hu, hv⟩
    simp only [vertexCoverToIC, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨⟨⟨a, b⟩, j⟩, hmem, rfl | rfl⟩ := he
    · obtain ⟨hj, hget⟩ := List.mem_zipIdx' hmem
      refine ⟨⟨j, hj⟩, hv.symm, Or.inl ?_⟩
      dsimp only at hu
      rw [Fin.getElem_fin, ← hu, ← congrArg Prod.fst hget]
    · obtain ⟨hj, hget⟩ := List.mem_zipIdx' hmem
      refine ⟨⟨j, hj⟩, hv.symm, Or.inr ?_⟩
      dsimp only at hu
      rw [Fin.getElem_fin, ← hu, ← congrArg Prod.snd hget]
  · rintro ⟨j, hv, hu | hu⟩
    · refine ⟨⟨vs.idxOf es[j].1, vs.length + j.val, 1⟩, ?_, hu.symm, hv.symm⟩
      simp only [vertexCoverToIC, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨(es[j], j.val), mem_zipIdx_getElem es j.isLt, Or.inl rfl⟩
    · refine ⟨⟨vs.idxOf es[j].2, vs.length + j.val, 1⟩, ?_, hu.symm, hv.symm⟩
      simp only [vertexCoverToIC, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨(es[j], j.val), mem_zipIdx_getElem es j.isLt, Or.inr rfl⟩

/-- **Correctness of `vertexCoverToIC`** ([Kleinberg2007], Exercise 24.3(a), p. 632):
`x ∈ VertexCover` if and only if `vertexCoverToIC x ∈ ICInfluence`. -/
theorem vertexCoverToIC_mem_iff (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ vertexCoverToIC x ∈ ICInfluence := by
  set G := x.graph
  set vs := G.distinctVertices
  set es := VertexCover.properEdges G
  set mV := vs.length
  set mE := es.length
  set N := (vertexCoverToIC x).network
  have hvalid : N.IsValidIC := vertexCoverToIC_isValidIC x
  have hunit : ∀ u v, N.toDigraph.Adj u v → N.toIndependentCascadeModel.edgeProb u v = 1 := by
    intro u v huv
    obtain ⟨e, he, hu, hv⟩ := (N.toDigraph_adj_iff u v).1 huv
    have hw : e.weight = 1 := by
      simp only [N, vertexCoverToIC, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at he
      obtain ⟨_, _, rfl | rfl⟩ := he <;> rfl
    have hprob := N.toIndependentCascadeModel_edgeProb_of_mem hvalid he
      (hu ▸ u.isLt) (hv ▸ v.isLt)
    have hu' : (⟨e.src, hu ▸ u.isLt⟩ : Fin N.numVertices) = u := Fin.ext hu
    have hv' : (⟨e.dst, hv ▸ v.isLt⟩ : Fin N.numVertices) = v := Fin.ext hv
    rw [hu', hv', hw, Rat.cast_one] at hprob
    exact hprob
  have hno_in_U : ∀ u v : Fin N.numVertices, N.toDigraph.Adj u v → mV ≤ v.val := by
    intro u v huv
    obtain ⟨j, hv, _⟩ := (vertexCoverToIC_adj_iff x u v).1 huv
    dsimp [mV, vs, G] at *
    omega
  have hno_out_W : ∀ u v : Fin N.numVertices, N.toDigraph.Adj u v → u.val < mV := by
    intro u v huv
    obtain ⟨j, _, hu | hu⟩ := (vertexCoverToIC_adj_iff x u v).1 huv
    · have ha : es[j].1 ∈ vs := Graph.mem_distinctVertices.2
        (VertexCover.mem_properEdges.1 (List.getElem_mem j.isLt)).2.1
      rw [hu]; exact List.idxOf_lt_length_of_mem ha
    · have hb : es[j].2 ∈ vs := Graph.mem_distinctVertices.2
        (VertexCover.mem_properEdges.1 (List.getElem_mem j.isLt)).2.2.1
      rw [hu]; exact List.idxOf_lt_length_of_mem hb
  have hreach_U : ∀ (S : Finset (Fin N.numVertices)) (v : Fin N.numVertices),
      v.val < mV → (v ∈ liveReachable N.toDigraph S ↔ v ∈ S) := by
    intro S v hv
    refine ⟨fun hr => ?_, fun hvS => subset_liveReachable _ S hvS⟩
    obtain ⟨s, hs, hp⟩ := mem_liveReachable.1 hr
    cases hp with
    | refl => exact hs
    | @tail b _ _ hab => exact absurd (hno_in_U b v hab) (by omega)
  rw [mem_ICInfluence_iff, and_iff_right hvalid]
  change _ ↔ ∃ S : Finset (Fin N.numVertices),
    S.card ≤ (vertexCoverToIC x).budget ∧
      ((vertexCoverToIC x).target : ℝ) ≤ N.toIndependentCascadeModel.influence S
  simp_rw [influence_eq_card_liveReachable_of_unit N.toIndependentCascadeModel hunit]
  have hNnum : N.numVertices = mV + mE := rfl
  have hW_card : (Finset.univ.filter fun v : Fin N.numVertices => mV ≤ v.val).card = mE :=
    card_filter_ge_fin N.numVertices mV mE hNnum
  constructor
  · intro hx
    obtain ⟨C, hCV, hcov, hcard⟩ := mem_VertexCover_iff.1 hx
    have hcov' := VertexCover.covers_properEdges_iff.2 hcov
    let S : Finset (Fin N.numVertices) := coverSeedFinset G C N.numVertices
    have hScard : S.card = x.k :=
      (card_coverSeedFinset (by omega : mV ≤ N.numVertices) hCV).trans hcard
    refine ⟨S, hScard.le, ?_⟩
    have hdisj : Disjoint S (Finset.univ.filter fun v : Fin N.numVertices => mV ≤ v.val) := by
      refine Finset.disjoint_left.2 fun v hvS hvW => ?_
      have h1 : v.val < mV := val_lt_of_mem_coverSeedFinset hvS
      have h2 := (Finset.mem_filter.1 hvW).2
      omega
    have hW_sub : (Finset.univ.filter fun v : Fin N.numVertices => mV ≤ v.val) ⊆
        liveReachable N.toDigraph S := by
      intro v hvW
      have hvge : mV ≤ v.val := (Finset.mem_filter.1 hvW).2
      have hvlt : v.val < mV + mE := hNnum ▸ v.isLt
      let j : Fin mE := ⟨v.val - mV, by omega⟩
      have hje : es[j] ∈ es := List.getElem_mem j.isLt
      rcases hcov' es[j] hje with ha | hb
      · have hmem : es[j].1 ∈ vs := Graph.mem_distinctVertices.2
          (VertexCover.mem_properEdges.1 hje).2.1
        have hidx : vs.idxOf es[j].1 < mV := List.idxOf_lt_length_of_mem hmem
        let u : Fin N.numVertices := ⟨vs.idxOf es[j].1, by omega⟩
        have huS : u ∈ S := idxOf_mem_coverSeedFinset hmem ha _
        have hadj : N.toDigraph.Adj u v :=
          (vertexCoverToIC_adj_iff x u v).2
            ⟨j, by change v.val = mV + (v.val - mV); omega, Or.inl rfl⟩
        exact mem_liveReachable.2 ⟨u, huS, Relation.ReflTransGen.single hadj⟩
      · have hmem : es[j].2 ∈ vs := Graph.mem_distinctVertices.2
          (VertexCover.mem_properEdges.1 hje).2.2.1
        have hidx : vs.idxOf es[j].2 < mV := List.idxOf_lt_length_of_mem hmem
        let u : Fin N.numVertices := ⟨vs.idxOf es[j].2, by omega⟩
        have huS : u ∈ S := idxOf_mem_coverSeedFinset hmem hb _
        have hadj : N.toDigraph.Adj u v :=
          (vertexCoverToIC_adj_iff x u v).2
            ⟨j, by change v.val = mV + (v.val - mV); omega, Or.inr rfl⟩
        exact mem_liveReachable.2 ⟨u, huS, Relation.ReflTransGen.single hadj⟩
    have hcard_ge : x.k + mE ≤ (liveReachable N.toDigraph S).card := by
      calc x.k + mE
          = S.card + (Finset.univ.filter fun v : Fin N.numVertices => mV ≤ v.val).card := by
            rw [hScard, hW_card]
        _ = (S ∪ Finset.univ.filter fun v : Fin N.numVertices => mV ≤ v.val).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (liveReachable N.toDigraph S).card :=
            Finset.card_le_card (Finset.union_subset (subset_liveReachable _ S) hW_sub)
    exact_mod_cast hcard_ge
  · rintro ⟨S, hScard, hinf⟩
    have hbud : (vertexCoverToIC x).budget = x.k := rfl
    have htgt : (vertexCoverToIC x).target = x.k + mE := rfl
    rw [hbud] at hScard
    rw [htgt] at hinf
    have hinf_nat : x.k + mE ≤ (liveReachable N.toDigraph S).card := by
      exact_mod_cast hinf
    let R := liveReachable N.toDigraph S
    let RU := R.filter fun v : Fin N.numVertices => v.val < mV
    let RW := R.filter fun v : Fin N.numVertices => ¬ v.val < mV
    have hRsplit : R.card = RU.card + RW.card := by
      have hdisj : Disjoint RU RW := Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
      have hunion : RU ∪ RW = R := by
        ext v
        simp only [RU, RW, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hRU_eq : RU = S.filter fun v : Fin N.numVertices => v.val < mV := by
      ext v
      simp only [RU, R, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(hreach_U S v h2).1 h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨(hreach_U S v h2).2 h1, h2⟩⟩
    have hRU_le_S : RU.card ≤ S.card := hRU_eq ▸ Finset.card_filter_le _ _
    have hRW_le : RW.card ≤ mE := by
      have hsub : RW ⊆ Finset.univ.filter fun v : Fin N.numVertices => mV ≤ v.val := by
        intro v hv
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_not_lt (Finset.mem_filter.1 hv).2⟩
      exact (Finset.card_le_card hsub).trans_eq hW_card
    have hinf_split : x.k + mE ≤ RU.card + RW.card := hRsplit ▸ hinf_nat
    have hRU_card : RU.card = x.k := by
      have h1 : RU.card ≤ x.k := hRU_le_S.trans hScard
      omega
    have hRW_card : RW.card = mE := by omega
    have hS_sub_U : ∀ v ∈ S, v.val < mV := by
      have heq : S.filter (fun v : Fin N.numVertices => v.val < mV) = S :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [← hRU_eq, hRU_card]; omega)
      intro v hv
      have hv' : v ∈ S.filter (fun v : Fin N.numVertices => v.val < mV) := heq.symm ▸ hv
      exact (Finset.mem_filter.1 hv').2
    have hW_all : ∀ j : Fin mE,
        (⟨mV + j.val, by omega⟩ : Fin N.numVertices) ∈ R := by
      have hEq : RW = Finset.univ.filter fun v : Fin N.numVertices => mV ≤ v.val :=
        Finset.eq_of_subset_of_card_le
          (fun v hv => Finset.mem_filter.2
            ⟨Finset.mem_univ _, Nat.le_of_not_lt (Finset.mem_filter.1 hv).2⟩)
          (by rw [hRW_card, hW_card])
      intro j
      have hmem : (⟨mV + j.val, by omega⟩ : Fin N.numVertices) ∈ RW :=
        hEq ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩
      exact (Finset.mem_filter.1 hmem).1
    let C : Finset ℕ := S.image fun i => vs.getD i.val 0
    have hC_card : C.card = x.k := by
      have hS_eq_k : S.card = x.k := by omega
      rw [← hS_eq_k]
      refine Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ heq => ?_
      have h1 : i₁.val < mV := hS_sub_U i₁ hi₁
      have h2 : i₂.val < mV := hS_sub_U i₂ hi₂
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices G)).1 heq)
    refine mem_VertexCover_iff.2 ⟨C, ?_, VertexCover.covers_properEdges_iff.1 ?_, hC_card⟩
    · intro v hvC
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.1 hvC
      have hi : i.val < mV := hS_sub_U i hiS
      rw [List.getD_eq_getElem _ _ hi]
      exact Graph.mem_distinctVertices.1 (List.getElem_mem hi)
    · intro e he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
      have hr := hW_all ⟨j, hj⟩
      obtain ⟨s, hs, hp⟩ := mem_liveReachable.1 hr
      cases hp with
      | refl => exact absurd (hS_sub_U _ hs) (by dsimp; omega)
      | @tail b _ hpb hbv =>
        have hbS : b ∈ S := (hreach_U S b (hno_out_W b _ hbv)).1
          (mem_liveReachable.2 ⟨s, hs, hpb⟩)
        obtain ⟨j', hj'eq, hb_eq⟩ := (vertexCoverToIC_adj_iff x b _).1 hbv
        have hj'val : x.graph.distinctVertices.length + j =
            x.graph.distinctVertices.length + j'.val := hj'eq
        have hjj' : j' = ⟨j, hj⟩ := Fin.ext (Nat.add_left_cancel hj'val).symm
        subst hjj'
        have hprop := VertexCover.mem_properEdges.1 (List.getElem_mem hj)
        rcases hb_eq with h1 | h2
        · left
          refine Finset.mem_image.2 ⟨b, hbS, ?_⟩
          have ha : es[j].1 ∈ vs := Graph.mem_distinctVertices.2 hprop.2.1
          have hlt : vs.idxOf es[j].1 < mV := List.idxOf_lt_length_of_mem ha
          change b.val = vs.idxOf es[j].1 at h1
          rw [h1, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
        · right
          refine Finset.mem_image.2 ⟨b, hbS, ?_⟩
          have hb' : es[j].2 ∈ vs := Graph.mem_distinctVertices.2 hprop.2.2.1
          have hlt : vs.idxOf es[j].2 < mV := List.idxOf_lt_length_of_mem hb'
          change b.val = vs.idxOf es[j].2 at h2
          rw [h2, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]

/-- `vertexCoverToIC` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vertexCoverToIC :
    ComputableInPolyTime vertexCoverToIC encVertexCoverInstance encInfluenceMaxInstance := by
  have hg : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
      encVertexCoverInstance encGraph := by fun_prop
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat := by fun_prop
  have hvs : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices)
      encVertexCoverInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hg
  have hes : ComputableInPolyTime (fun x : VertexCoverInstance => VertexCover.properEdges x.graph)
      encVertexCoverInstance encEdgeList :=
    VertexCover.computableInPolyTime_properEdges.comp hg
  have hmV : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := (length_list encNat).comp hvs
  have hmE : ComputableInPolyTime
      (fun x : VertexCoverInstance => (VertexCover.properEdges x.graph).length)
      encVertexCoverInstance encUnary := (length_list (encPair encNat encNat)).comp hes
  have hedges : ComputableInPolyTime
      (fun x : VertexCoverInstance => (vertexCoverToIC x).network.edges)
      encVertexCoverInstance (encList encICEdge) := by
    have hmap : ComputableInPolyTime
        (fun x : VertexCoverInstance =>
          (bipartiteEdgesUW x.graph).map fun e => (⟨e.1, e.2, 1⟩ : ICEdge))
        encVertexCoverInstance (encList encICEdge) :=
      (map (encICEdge_mk_polyTime (fst encNat encNat) (snd encNat encNat) (const 1))).comp
        (computableInPolyTime_bipartiteEdgesUW.comp hg)
    exact hmap.of_enc_eq fun x => congrArg (encList encICEdge) <| by
      simp [vertexCoverToIC, bipartiteEdgesUW, List.map_flatMap]
  have hnet : ComputableInPolyTime (fun x : VertexCoverInstance => (vertexCoverToIC x).network)
      encVertexCoverInstance encICNetwork :=
    encICNetwork_mk_polyTime (unary_add.comp (hmV.prod hmE)) hedges
  have htgt : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.k + (VertexCover.properEdges x.graph).length)
      encVertexCoverInstance encNat :=
    binary_add' hk (unary_to_binary.comp hmE)
  exact encInfluenceMaxInstance_mk_polyTime hnet hk htgt

/-- Polynomial-time many-one reduction `VertexCover ≤ₚ ICInfluence`. -/
theorem polyTimeReducible_VertexCover_ICInfluence :
    PolyTimeReducible encVertexCoverInstance encInfluenceMaxInstance VertexCover ICInfluence :=
  ⟨vertexCoverToIC, computableInPolyTime_vertexCoverToIC, vertexCoverToIC_mem_iff⟩

/-- **NP-hardness of Independent Cascade Influence Maximization** ([Kleinberg2007], Section 24.4,
p. 623, and Exercise 24.3(a), p. 632; [KempeKleinbergTardos2003]). -/
theorem ICInfluence_npHard : NPHard encInfluenceMaxInstance ICInfluence :=
  VertexCover_npHard.trans polyTimeReducible_VertexCover_ICInfluence

/-! ## Part 2: Deterministic Sharp-Threshold General Threshold / Cascade Networks -/

/-- A finite directed network where each vertex `v < numVertices` has an integer activation
threshold `τ_v ≥ 1` ([Kleinberg2007], Section 24.3 case (i), p. 621). -/
@[ext]
structure SharpThresholdNetwork where
  /-- Number of vertices `n`, encoded in unary so input length is at least `n`. -/
  numVertices : ℕ
  /-- Directed edges `(u, v)` with `u, v < numVertices`. -/
  edges : List (ℕ × ℕ)
  /-- Positive integer activation thresholds `τ_0, ..., τ_{n-1}`. -/
  thresholds : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed unary vertex count, framed binary edge list, and framed list of binary thresholds. -/
enc_structure encSharpThresholdNetwork : SharpThresholdNetwork where
  numVertices : encUnary,
  edges : encEdgeList,
  thresholds : (encList encNat)

attribute [fun_prop] encSharpThresholdNetwork_numVertices_polyTime
  encSharpThresholdNetwork_edges_polyTime encSharpThresholdNetwork_thresholds_polyTime
  encSharpThresholdNetwork_mk_polyTime

/-- An instance of sharp-threshold influence maximization: a `SharpThresholdNetwork`, a binary
seed budget `budget`, and a binary influence target `target`. -/
@[ext]
structure SharpThresholdInstance where
  /-- The sharp-threshold directed network. -/
  network : SharpThresholdNetwork
  /-- Maximum number of initial seeds `k`. -/
  budget : ℕ
  /-- Target expected number of activated nodes. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed `encSharpThresholdNetwork` followed by binary `budget` and binary `target`. -/
enc_structure encSharpThresholdInstance : SharpThresholdInstance where
  network : encSharpThresholdNetwork,
  budget : encNat,
  target : encNat

attribute [fun_prop] encSharpThresholdInstance_network_polyTime
  encSharpThresholdInstance_budget_polyTime encSharpThresholdInstance_target_polyTime
  encSharpThresholdInstance_mk_polyTime

namespace SharpThresholdNetwork

/-- Well-formedness of a `SharpThresholdNetwork`: one positive threshold per vertex and all edge
endpoints in `0, ..., numVertices - 1`. -/
@[expose] def IsValid (N : SharpThresholdNetwork) : Prop :=
  N.thresholds.length = N.numVertices ∧
    (∀ τ ∈ N.thresholds, 1 ≤ τ) ∧
    (∀ e ∈ N.edges, e.1 < N.numVertices ∧ e.2 < N.numVertices)

/-- Executable Boolean validity check for `SharpThresholdNetwork`. -/
@[expose] def isValidBool (N : SharpThresholdNetwork) : Bool :=
  decide (N.thresholds.length = N.numVertices) &&
    N.thresholds.all (fun τ => decide (1 ≤ τ)) &&
    N.edges.all (fun e => decide (e.1 < N.numVertices) && decide (e.2 < N.numVertices))

theorem isValidBool_eq_true_iff (N : SharpThresholdNetwork) :
    N.isValidBool = true ↔ N.IsValid := by
  simp [isValidBool, IsValid, and_assoc]

@[fun_prop]
theorem computableInPolyTime_isValidBool :
    ComputableInPolyTime isValidBool encSharpThresholdNetwork encBool := by
  have hnU : ComputableInPolyTime SharpThresholdNetwork.numVertices
      encSharpThresholdNetwork encUnary := by fun_prop
  have hnB : ComputableInPolyTime SharpThresholdNetwork.numVertices
      encSharpThresholdNetwork encNat := unary_to_binary.comp hnU
  have hts : ComputableInPolyTime SharpThresholdNetwork.thresholds
      encSharpThresholdNetwork (encList encNat) := by fun_prop
  have hes : ComputableInPolyTime SharpThresholdNetwork.edges
      encSharpThresholdNetwork encEdgeList := by fun_prop
  have h1 : ComputableInPolyTime (fun N : SharpThresholdNetwork =>
      decide (N.thresholds.length = N.numVertices)) encSharpThresholdNetwork encBool :=
    decide_eq' ((length_list encNat).comp hts) hnU
  have h2 : ComputableInPolyTime (fun N : SharpThresholdNetwork =>
      N.thresholds.all fun τ => decide (1 ≤ τ)) encSharpThresholdNetwork encBool :=
    allWithInput hts (binary_le' (const 1) (snd _ _))
  have h3 : ComputableInPolyTime (fun N : SharpThresholdNetwork =>
      N.edges.all fun e => decide (e.1 < N.numVertices) && decide (e.2 < N.numVertices))
      encSharpThresholdNetwork encBool :=
    allWithInput hes
      (bool_and'
        (binary_lt' ((fst encNat encNat).comp (snd _ _)) (hnB.comp (fst _ _)))
        (binary_lt' ((snd encNat encNat).comp (snd _ _)) (hnB.comp (fst _ _))))
  exact bool_and' (bool_and' h1 h2) h3

/-- Directed graph on `Fin N.numVertices` induced by `N.edges`. -/
@[expose] def toDigraph (N : SharpThresholdNetwork) : Digraph (Fin N.numVertices) where
  Adj u v := (N.edges.any fun e => e.1 == u.val && e.2 == v.val) = true

instance instDecidableRelToDigraph (N : SharpThresholdNetwork) : DecidableRel N.toDigraph.Adj :=
  fun u v => inferInstanceAs
    (Decidable ((N.edges.any fun e => e.1 == u.val && e.2 == v.val) = true))

theorem toDigraph_adj_iff (N : SharpThresholdNetwork) (u v : Fin N.numVertices) :
    N.toDigraph.Adj u v ↔ ∃ e ∈ N.edges, e.1 = u.val ∧ e.2 = v.val := by
  simp [toDigraph]

/-- Positive activation threshold `max 1 (thresholds.getD v 1)` at vertex `v`. -/
@[expose] def thresholdAt (N : SharpThresholdNetwork) (v : Fin N.numVertices) : ℕ :=
  max 1 (N.thresholds.getD v.val 1)

theorem one_le_thresholdAt (N : SharpThresholdNetwork) (v : Fin N.numVertices) :
    1 ≤ N.thresholdAt v :=
  le_max_left _ _

theorem thresholdAt_eq_of_isValid {N : SharpThresholdNetwork} (hN : N.IsValid)
    (v : Fin N.numVertices) :
    N.thresholdAt v = N.thresholds[v.val]'(hN.1.symm ▸ v.isLt) := by
  have hv : v.val < N.thresholds.length := hN.1.symm ▸ v.isLt
  have h1 : 1 ≤ N.thresholds[v.val]'hv := hN.2.1 _ (List.getElem_mem hv)
  rw [thresholdAt, List.getD_eq_getElem _ _ hv, max_eq_right h1]

/-- Embed `SharpThresholdNetwork` as a `GeneralThresholdModel` on `N.toDigraph`
([Kleinberg2007], Section 24.3, pp. 619–621): `g_v(X) = 1` if at least `thresholdAt v` incoming
neighbors of `v` lie in `X`, and `0` otherwise. -/
@[expose] def toGeneralThresholdModel (N : SharpThresholdNetwork) :
    GeneralThresholdModel N.toDigraph where
  thresholdFn v X := if N.thresholdAt v ≤ (X ∩ inNeighbors N.toDigraph v).card then 1 else 0
  thresholdFn_empty v := by
    have h1 := N.one_le_thresholdAt v
    simp [show ¬ N.thresholdAt v ≤ 0 by omega]
  thresholdFn_le_one v X := by
    split_ifs <;> norm_num
  monotone v A B hAB := by
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans (Finset.card_le_card (Finset.inter_subset_inter_right hAB))) h2
    · norm_num
    · exact le_rfl
  inNeighbors_congr v X := by
    rw [Finset.inter_assoc, Finset.inter_self]

/-- Equivalent Order-Independent Cascade Model (`toGeneralThresholdModel.toCascadeModel`,
[Kleinberg2007], Section 24.3 case (i), p. 621). -/
@[expose] noncomputable def toCascadeModel (N : SharpThresholdNetwork) :
    CascadeModel N.toDigraph :=
  N.toGeneralThresholdModel.toCascadeModel

/-- **Exact match with [Kleinberg2007], Section 24.3 case (i) (p. 621):** for an untried incoming
neighbor `u` of `v`, `N.toCascadeModel.prob v u X = 1` iff `(X ∩ inNeighbors v).card + 1 = τ_v`,
and `0` otherwise. -/
theorem toCascadeModel_prob_eq (N : SharpThresholdNetwork) {v u : Fin N.numVertices}
    {X : Finset (Fin N.numVertices)} (hu_in : u ∈ inNeighbors N.toDigraph v) (huX : u ∉ X) :
    N.toCascadeModel.prob v u X =
      if (X ∩ inNeighbors N.toDigraph v).card + 1 = N.thresholdAt v then 1 else 0 := by
  have hins : insert u X ∩ inNeighbors N.toDigraph v =
      insert u (X ∩ inNeighbors N.toDigraph v) :=
    Finset.insert_inter_of_mem hu_in
  have hu_not : u ∉ X ∩ inNeighbors N.toDigraph v := fun h => huX (Finset.mem_inter.1 h).1
  have hcard : (insert u X ∩ inNeighbors N.toDigraph v).card =
      (X ∩ inNeighbors N.toDigraph v).card + 1 := by
    rw [hins, Finset.card_insert_of_notMem hu_not]
  rw [toCascadeModel, GeneralThresholdModel.toCascadeModel_prob]
  dsimp only [toGeneralThresholdModel]
  rw [hcard]
  set c := (X ∩ inNeighbors N.toDigraph v).card
  set τ := N.thresholdAt v
  by_cases h1 : τ ≤ c
  · have h2 : τ ≤ c + 1 := by omega
    have hne : c + 1 ≠ τ := by omega
    simp [h1, h2, hne]
  · by_cases h2 : τ ≤ c + 1
    · have heq : c + 1 = τ := by omega
      simp only [h1, heq, le_refl, ↓reduceIte, sub_zero, div_one]
    · have hne : c + 1 ≠ τ := by omega
      simp [h1, h2, hne]

/-- One deterministic sharp-threshold activation step on `Fin N.numVertices`. -/
@[expose] def detStep (N : SharpThresholdNetwork) (A : Finset (Fin N.numVertices)) :
    Finset (Fin N.numVertices) :=
  A ∪ Finset.univ.filter fun v => N.thresholdAt v ≤ (A ∩ inNeighbors N.toDigraph v).card

@[simp]
theorem mem_detStep (N : SharpThresholdNetwork) {A : Finset (Fin N.numVertices)}
    {v : Fin N.numVertices} :
    v ∈ N.detStep A ↔ v ∈ A ∨ N.thresholdAt v ≤ (A ∩ inNeighbors N.toDigraph v).card := by
  simp [detStep]

theorem subset_detStep (N : SharpThresholdNetwork) (A : Finset (Fin N.numVertices)) :
    A ⊆ N.detStep A :=
  fun _ hv => N.mem_detStep.2 (Or.inl hv)

theorem detStep_mono (N : SharpThresholdNetwork) : Monotone N.detStep := by
  intro A B hAB v hv
  refine N.mem_detStep.2 ((N.mem_detStep.1 hv).imp (fun h => hAB h) fun hle => ?_)
  exact hle.trans (Finset.card_le_card (Finset.inter_subset_inter_right hAB))

/-- Deterministic final active set after `numVertices` steps from seed set `S`. -/
@[expose] def detFinal (N : SharpThresholdNetwork) (S : Finset (Fin N.numVertices)) :
    Finset (Fin N.numVertices) :=
  N.detStep^[N.numVertices] S

theorem subset_detFinal (N : SharpThresholdNetwork) (S : Finset (Fin N.numVertices)) :
    S ⊆ N.detFinal S := by
  have h : ∀ t, S ⊆ N.detStep^[t] S := by
    intro t
    induction t with
    | zero => exact Finset.Subset.refl S
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (N.subset_detStep _)
  exact h N.numVertices

private theorem detStep_iterate_mono (N : SharpThresholdNetwork)
    (S : Finset (Fin N.numVertices)) : Monotone fun t => N.detStep^[t] S :=
  monotone_nat_of_le_succ fun t => by
    rw [Function.iterate_succ_apply']
    exact N.subset_detStep _

theorem detFinal_subset_of_closed (N : SharpThresholdNetwork)
    {S B : Finset (Fin N.numVertices)} (hSB : S ⊆ B)
    (hclosed : ∀ v ∉ B, (B ∩ inNeighbors N.toDigraph v).card < N.thresholdAt v) :
    N.detFinal S ⊆ B := by
  have hfix : N.detStep B = B := Finset.Subset.antisymm (fun v hv =>
    (N.mem_detStep.1 hv).elim id fun hle =>
      by_contra fun hvnot => not_lt_of_ge hle (hclosed v hvnot)) (N.subset_detStep B)
  simpa only [detFinal, Function.iterate_fixed hfix] using
    (N.detStep_mono.iterate N.numVertices) hSB

/-- Under any interior threshold vector `θ ∈ (0, 1)^n`, the General Threshold step coincides
identically with `N.detStep`. -/
private theorem thresholdStep_eq_detStep (N : SharpThresholdNetwork)
    {θ : Fin N.numVertices → ℝ} (hθ : ∀ v, θ v ∈ Set.Ioo (0 : ℝ) 1)
    (A : Finset (Fin N.numVertices)) :
    N.toGeneralThresholdModel.thresholdStep θ A = N.detStep A := by
  ext v
  simp only [GeneralThresholdModel.mem_thresholdStep, mem_detStep, toGeneralThresholdModel]
  refine or_congr_right ?_
  split_ifs with h
  · exact iff_of_true (hθ v).2.le h
  · exact iff_of_false (not_le.2 (hθ v).1) h

/-- **Deterministic evaluation of expected influence:** for every seed set `S`, the expected
influence under `N.toGeneralThresholdModel` equals `|(N.detFinal S)|`. -/
theorem influence_eq_card_detFinal (N : SharpThresholdNetwork)
    (S : Finset (Fin N.numVertices)) :
    N.toGeneralThresholdModel.influence S = ((N.detFinal S).card : ℝ) := by
  have hae : ∀ᵐ θ ∂thresholdMeasure (Fin N.numVertices),
      ((N.toGeneralThresholdModel.thresholdFinal θ S).card : ℝ) = ((N.detFinal S).card : ℝ) := by
    filter_upwards [ae_mem_Ioo_thresholdMeasure (Fin N.numVertices)] with θ hθ
    have hiter : ∀ t, (N.toGeneralThresholdModel.thresholdStep θ)^[t] S = N.detStep^[t] S := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          N.thresholdStep_eq_detStep hθ]
    have hfin := N.toGeneralThresholdModel.thresholdStep_iterate_eq_thresholdFinal θ S
      (t := N.numVertices) (by simp)
    rw [← hfin, hiter N.numVertices, detFinal]
  rw [GeneralThresholdModel.influence_def, integral_congr_ae hae, integral_const, probReal_univ,
    one_smul]

/-- The equivalent Order-Independent Cascade Model has the exact same expected influence. -/
theorem cascade_influence_eq_card_detFinal (N : SharpThresholdNetwork)
    (S : Finset (Fin N.numVertices)) :
    N.toCascadeModel.influence S = ((N.detFinal S).card : ℝ) := by
  rw [toCascadeModel, CascadeModel.influence_eq_toGeneralThresholdModel,
    GeneralThresholdModel.toGeneralThresholdModel_toCascadeModel,
    N.influence_eq_card_detFinal]

/-- Maximum expected influence achievable in `N` with at most `k` initial seeds. -/
@[expose] noncomputable def optInfluence (N : SharpThresholdNetwork) (k : ℕ) : ℝ :=
  ((((Finset.univ : Finset (Fin N.numVertices)).powerset.filter fun S => S.card ≤ k).sup
    (fun S => (N.detFinal S).card) : ℕ) : ℝ)

theorem influence_le_optInfluence (N : SharpThresholdNetwork) {k : ℕ}
    {S : Finset (Fin N.numVertices)} (hS : S.card ≤ k) :
    N.toGeneralThresholdModel.influence S ≤ N.optInfluence k := by
  rw [N.influence_eq_card_detFinal, optInfluence]
  exact_mod_cast Finset.le_sup (f := fun T => (N.detFinal T).card)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ S), hS⟩)

theorem exists_seed_influence_eq_optInfluence (N : SharpThresholdNetwork) (k : ℕ) :
    ∃ S : Finset (Fin N.numVertices),
      S.card ≤ k ∧ N.toGeneralThresholdModel.influence S = N.optInfluence k := by
  have hne : ((Finset.univ : Finset (Fin N.numVertices)).powerset.filter
      fun S => S.card ≤ k).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), Nat.zero_le k⟩⟩
  obtain ⟨S, hSmem, hSsup⟩ := Finset.exists_mem_eq_sup _ hne fun T => (N.detFinal T).card
  refine ⟨S, (Finset.mem_filter.1 hSmem).2, ?_⟩
  rw [N.influence_eq_card_detFinal, optInfluence, hSsup]

theorem le_optInfluence_iff (N : SharpThresholdNetwork) (k : ℕ) (t : ℝ) :
    t ≤ N.optInfluence k ↔
      ∃ S : Finset (Fin N.numVertices),
        S.card ≤ k ∧ t ≤ N.toGeneralThresholdModel.influence S := by
  constructor
  · intro ht
    obtain ⟨S, hS, hEq⟩ := N.exists_seed_influence_eq_optInfluence k
    exact ⟨S, hS, hEq ▸ ht⟩
  · rintro ⟨S, hS, ht⟩
    exact ht.trans (N.influence_le_optInfluence hS)

theorem optInfluence_le_iff (N : SharpThresholdNetwork) (k : ℕ) (t : ℝ) :
    N.optInfluence k ≤ t ↔
      ∀ S : Finset (Fin N.numVertices),
        S.card ≤ k → N.toGeneralThresholdModel.influence S ≤ t := by
  constructor
  · intro ht S hS
    exact (N.influence_le_optInfluence hS).trans ht
  · intro h
    obtain ⟨S, hS, hEq⟩ := N.exists_seed_influence_eq_optInfluence k
    exact hEq ▸ h S hS

/-! ### Executable polynomial-time simulation (`detFinalBits`) -/

/-- Convert a list of vertex labels into a `Finset (Fin n)` of in-bounds vertices. -/
@[expose] def seedFinset (n : ℕ) (l : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => v.val ∈ l

/-- Build a length-`n` Boolean activation vector indicating membership in `l`. -/
@[expose] def seedMask (n : ℕ) (l : List ℕ) : List Bool :=
  (List.range n).map fun v => decide (v ∈ l)

/-- One executable Boolean-vector step of the sharp-threshold cascade on `N`. -/
@[expose] def detStepBits (N : SharpThresholdNetwork) (state : List Bool) : List Bool :=
  (List.range N.numVertices).map fun v =>
    state.getD v false ||
      decide (max 1 (N.thresholds.getD v 1) ≤
        (List.range N.numVertices).countP fun u =>
          state.getD u false && N.edges.any fun e => e.1 == u && e.2 == v)

/-- Executable `numVertices`-step sharp-threshold cascade on a Boolean activation vector. -/
@[expose] def detFinalBits (N : SharpThresholdNetwork) (init : List Bool) : List Bool :=
  N.detStepBits^[N.numVertices] init

private theorem length_detStepBits (N : SharpThresholdNetwork) (state : List Bool) :
    (N.detStepBits state).length = N.numVertices := by
  simp [detStepBits]

private theorem detStepBits_corresponds (N : SharpThresholdNetwork)
    {state : List Bool} {A : Finset (Fin N.numVertices)}
    (h : ∀ v : Fin N.numVertices, state.getD v.val false = true ↔ v ∈ A) :
    ∀ v : Fin N.numVertices, (N.detStepBits state).getD v.val false = true ↔ v ∈ N.detStep A := by
  intro v
  have hget : (N.detStepBits state).getD v.val false =
      (state.getD v.val false ||
        decide (max 1 (N.thresholds.getD v.val 1) ≤
          (List.range N.numVertices).countP fun u =>
            state.getD u false && N.edges.any fun e => e.1 == u && e.2 == v.val)) := by
    have hlt : v.val < (N.detStepBits state).length := by rw [length_detStepBits]; exact v.isLt
    rw [List.getD_eq_getElem _ _ hlt]
    simp [detStepBits]
  rw [hget, Bool.or_eq_true, decide_eq_true_eq, h v, N.mem_detStep]
  refine or_congr_right ?_
  have hcount :
      ((List.range N.numVertices).countP fun u =>
          state.getD u false && N.edges.any fun e => e.1 == u && e.2 == v.val) =
        (A ∩ inNeighbors N.toDigraph v).card := by
    rw [List.countP_eq_length_filter]
    have hnd : ((List.range N.numVertices).filter fun u =>
        state.getD u false && N.edges.any fun e => e.1 == u && e.2 == v.val).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij
      (fun u hu => ⟨u, List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 hu)).1⟩)
      (fun u hu => ?_)
      (fun _ _ _ _ heq => congrArg Fin.val heq)
      fun u hu => ?_
    · rcases List.mem_filter.1 (List.mem_toFinset.1 hu) with ⟨hru, hpred⟩
      rcases Bool.and_eq_true_iff.1 hpred with ⟨hsu, hadj⟩
      exact Finset.mem_inter.2 ⟨(h ⟨u, List.mem_range.1 hru⟩).1 hsu, mem_inNeighbors.2 hadj⟩
    · rcases Finset.mem_inter.1 hu with ⟨huA, huin⟩
      refine ⟨u.val, List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_range.2 u.isLt, ?_⟩), rfl⟩
      exact Bool.and_eq_true_iff.2 ⟨(h u).2 huA, mem_inNeighbors.1 huin⟩
  rw [hcount, thresholdAt]

/-- Counting `true` bits in `N.detFinalBits (seedMask N.numVertices l)` equals
`|(N.detFinal (seedFinset N.numVertices l))|`. -/
theorem countP_detFinalBits_seedMask (N : SharpThresholdNetwork) (l : List ℕ) :
    (N.detFinalBits (seedMask N.numVertices l)).countP id =
      (N.detFinal (seedFinset N.numVertices l)).card := by
  have hinit : ∀ v : Fin N.numVertices,
      (seedMask N.numVertices l).getD v.val false = true ↔ v ∈ seedFinset N.numVertices l := by
    intro v
    have hlt : v.val < (seedMask N.numVertices l).length := by simp [seedMask, v.isLt]
    rw [List.getD_eq_getElem _ _ hlt]
    simp [seedMask, seedFinset]
  have hiter : ∀ t (v : Fin N.numVertices),
      (N.detStepBits^[t] (seedMask N.numVertices l)).getD v.val false = true ↔
        v ∈ N.detStep^[t] (seedFinset N.numVertices l) := by
    intro t
    induction t with
    | zero => exact hinit
    | succ t ih =>
      intro v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact N.detStepBits_corresponds ih v
  have hlen : (N.detFinalBits (seedMask N.numVertices l)).length = N.numVertices := by
    rcases Nat.eq_zero_or_pos N.numVertices with h0 | hpos
    · simp [detFinalBits, h0, seedMask]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [detFinalBits, hm, Function.iterate_succ_apply', length_detStepBits, ← hm]
  set bits := N.detFinalBits (seedMask N.numVertices l)
  have hcount : bits.countP id =
      ((List.range N.numVertices).filter fun v => bits.getD v false).length := by
    rw [List.countP_eq_length_filter]
    have hmap : bits = (List.range N.numVertices).map fun v => bits.getD v false := by
      refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range]
      exact (List.getD_eq_getElem bits false hi).symm
    conv_lhs => rw [hmap, List.filter_map]
    simp
  rw [hcount]
  have hnd : ((List.range N.numVertices).filter fun v => bits.getD v false).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij
    (fun v hv => ⟨v, List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 hv)).1⟩)
    (fun v hv => (hiter N.numVertices _).1 (List.mem_filter.1 (List.mem_toFinset.1 hv)).2)
    (fun _ _ _ _ heq => congrArg Fin.val heq)
    fun v hv => ⟨v.val, List.mem_toFinset.2
      (List.mem_filter.2 ⟨List.mem_range.2 v.isLt, (hiter N.numVertices v).2 hv⟩), rfl⟩

@[local fun_prop]
private theorem computableInPolyTime_detStepBits :
    ComputableInPolyTime (fun p : SharpThresholdNetwork × List Bool => p.1.detStepBits p.2)
      (encPair encSharpThresholdNetwork (encList encBool)) (encList encBool) := by
  have hN : ComputableInPolyTime (fun p : SharpThresholdNetwork × List Bool => p.1)
      (encPair encSharpThresholdNetwork (encList encBool)) encSharpThresholdNetwork := fst _ _
  have hS : ComputableInPolyTime (fun p : SharpThresholdNetwork × List Bool => p.2)
      (encPair encSharpThresholdNetwork (encList encBool)) (encList encBool) := snd _ _
  have hn : ComputableInPolyTime (fun p : SharpThresholdNetwork × List Bool => p.1.numVertices)
      (encPair encSharpThresholdNetwork (encList encBool)) encUnary :=
    (encSharpThresholdNetwork_numVertices_polyTime .id').comp hN
  refine mapWithInput (range.comp hn) ?_
  -- Body takes `q = ((N, state), v)` with `v : encUnary`.
  have hqN : ComputableInPolyTime (fun q : (SharpThresholdNetwork × List Bool) × ℕ => q.1.1)
      (encPair (encPair encSharpThresholdNetwork (encList encBool)) encUnary)
      encSharpThresholdNetwork := hN.comp (fst _ _)
  have hqS : ComputableInPolyTime (fun q : (SharpThresholdNetwork × List Bool) × ℕ => q.1.2)
      (encPair (encPair encSharpThresholdNetwork (encList encBool)) encUnary)
      (encList encBool) := hS.comp (fst _ _)
  have hqvU : ComputableInPolyTime (fun q : (SharpThresholdNetwork × List Bool) × ℕ => q.2)
      (encPair (encPair encSharpThresholdNetwork (encList encBool)) encUnary) encUnary := snd _ _
  have hqvB : ComputableInPolyTime (fun q : (SharpThresholdNetwork × List Bool) × ℕ => q.2)
      (encPair (encPair encSharpThresholdNetwork (encList encBool)) encUnary) encNat :=
    unary_to_binary.comp hqvU
  have hcur : ComputableInPolyTime
      (fun q : (SharpThresholdNetwork × List Bool) × ℕ => q.1.2.getD q.2 false)
      (encPair (encPair encSharpThresholdNetwork (encList encBool)) encUnary) encBool :=
    listGetDWithInput hqS hqvU false
  have hthr : ComputableInPolyTime
      (fun q : (SharpThresholdNetwork × List Bool) × ℕ => max 1 (q.1.1.thresholds.getD q.2 1))
      (encPair (encPair encSharpThresholdNetwork (encList encBool)) encUnary) encNat := by
    have hget : ComputableInPolyTime
        (fun q : (SharpThresholdNetwork × List Bool) × ℕ => q.1.1.thresholds.getD q.2 1)
        (encPair (encPair encSharpThresholdNetwork (encList encBool)) encUnary) encNat :=
      listGetDWithInput ((encSharpThresholdNetwork_thresholds_polyTime .id').comp hqN) hqvU 1
    exact (ite' (binary_le' (const 1) hget) hget (const 1)).of_enc_eq fun q =>
      congrArg encNat (by
        generalize q.1.1.thresholds.getD q.2 1 = t
        simp only [max_def, decide_eq_true_eq])
  have hcnt : ComputableInPolyTime
      (fun q : (SharpThresholdNetwork × List Bool) × ℕ =>
        (List.range q.1.1.numVertices).countP fun u =>
          q.1.2.getD u false && q.1.1.edges.any fun e => e.1 == u && e.2 == q.2)
      (encPair (encPair encSharpThresholdNetwork (encList encBool)) encUnary) encNat := by
    refine unary_to_binary.comp (countPWithInput
      (range.comp ((encSharpThresholdNetwork_numVertices_polyTime .id').comp hqN)) ?_)
    have hrq : ComputableInPolyTime
        (fun r : ((SharpThresholdNetwork × List Bool) × ℕ) × ℕ => r.1)
        (encPair (encPair (encPair encSharpThresholdNetwork (encList encBool)) encUnary) encUnary)
        (encPair (encPair encSharpThresholdNetwork (encList encBool)) encUnary) := fst _ _
    have hruU : ComputableInPolyTime
        (fun r : ((SharpThresholdNetwork × List Bool) × ℕ) × ℕ => r.2)
        (encPair (encPair (encPair encSharpThresholdNetwork (encList encBool)) encUnary) encUnary)
        encUnary := snd _ _
    have hruB : ComputableInPolyTime
        (fun r : ((SharpThresholdNetwork × List Bool) × ℕ) × ℕ => r.2)
        (encPair (encPair (encPair encSharpThresholdNetwork (encList encBool)) encUnary) encUnary)
        encNat := unary_to_binary.comp hruU
    have hsU : ComputableInPolyTime
        (fun r : ((SharpThresholdNetwork × List Bool) × ℕ) × ℕ => r.1.1.2.getD r.2 false)
        (encPair (encPair (encPair encSharpThresholdNetwork (encList encBool)) encUnary) encUnary)
        encBool := listGetDWithInput (hqS.comp hrq) hruU false
    have hedge : ComputableInPolyTime
        (fun r : ((SharpThresholdNetwork × List Bool) × ℕ) × ℕ =>
          r.1.1.1.edges.any fun e => e.1 == r.2 && e.2 == r.1.2)
        (encPair (encPair (encPair encSharpThresholdNetwork (encList encBool)) encUnary) encUnary)
        encBool := by
      refine anyWithInput (((encSharpThresholdNetwork_edges_polyTime .id').comp hqN).comp hrq) ?_
      exact bool_and'
        (beq ((fst encNat encNat).comp (snd _ _)) (hruB.comp (fst _ _)))
        (beq ((snd encNat encNat).comp (snd _ _)) ((hqvB.comp hrq).comp (fst _ _)))
    exact bool_and' hsU hedge
  exact bool_or' hcur (binary_le' hthr hcnt)

/-- Computing the exact final active count `(N.detFinalBits (seedMask N.numVertices l)).countP id`
from a network and a binary seed list is polynomial-time. -/
theorem computableInPolyTime_detFinalCount :
    ComputableInPolyTime
      (fun p : SharpThresholdNetwork × List ℕ =>
        (p.1.detFinalBits (seedMask p.1.numVertices p.2)).countP id)
      (encPair encSharpThresholdNetwork (encList encNat)) encUnary := by
  have hN : ComputableInPolyTime (fun p : SharpThresholdNetwork × List ℕ => p.1)
      (encPair encSharpThresholdNetwork (encList encNat)) encSharpThresholdNetwork := fst _ _
  have hL : ComputableInPolyTime (fun p : SharpThresholdNetwork × List ℕ => p.2)
      (encPair encSharpThresholdNetwork (encList encNat)) (encList encNat) := snd _ _
  have hn : ComputableInPolyTime (fun p : SharpThresholdNetwork × List ℕ => p.1.numVertices)
      (encPair encSharpThresholdNetwork (encList encNat)) encUnary :=
    (encSharpThresholdNetwork_numVertices_polyTime .id').comp hN
  have hinit : ComputableInPolyTime
      (fun p : SharpThresholdNetwork × List ℕ => seedMask p.1.numVertices p.2)
      (encPair encSharpThresholdNetwork (encList encNat)) (encList encBool) := by
    refine mapWithInput (range.comp hn) ?_
    exact decide_mem (hL.comp (fst _ _)) (unary_to_binary.comp (snd _ _))
  have hB : PolyBounded (fun p : SharpThresholdNetwork × List ℕ =>
      (encPair encSharpThresholdNetwork (encList encNat) p).length)
      (fun p => 3 * p.1.numVertices) := by
    have hpoly : PolyBounded (fun p : SharpThresholdNetwork × List ℕ =>
        (encPair encSharpThresholdNetwork (encList encNat) p).length)
        (fun p => p.1.numVertices) := hn.polyBounded
    exact (PolyBounded.const 3).mul hpoly
  have hfinal : ComputableInPolyTime
      (fun p : SharpThresholdNetwork × List ℕ => p.1.detFinalBits (seedMask p.1.numVertices p.2))
      (encPair encSharpThresholdNetwork (encList encNat)) (encList encBool) :=
    iterateWith hN hn hinit computableInPolyTime_detStepBits hB (fun p i _ => by
      rw [length_encList_encBool]
      cases i with
      | zero => simp [seedMask]
      | succ i =>
        rw [Function.iterate_succ_apply', length_detStepBits])
  exact countPWithInput hfinal (snd _ _)

end SharpThresholdNetwork

/-- **Sharp-Threshold General Threshold / Cascade Influence Maximization** ([Kleinberg2007],
Section 24.4, p. 623, and Exercise 24.3, p. 632): valid sharp-threshold instances whose optimal
`budget`-seed expected influence is at least `target`. -/
@[expose] def SharpThresholdInfluence : Set SharpThresholdInstance :=
  {x | x.network.IsValid ∧ (x.target : ℝ) ≤ x.network.optInfluence x.budget}

theorem mem_SharpThresholdInfluence_iff {x : SharpThresholdInstance} :
    x ∈ SharpThresholdInfluence ↔
      x.network.IsValid ∧ (x.target : ℝ) ≤ x.network.optInfluence x.budget :=
  Iff.rfl

/-- **`SharpThresholdInfluence` belongs to `NP`**, witnessed by a subset of `List.range numVertices`
verified by the polynomial-time deterministic cascade simulator `detFinalBits`. -/
theorem SharpThresholdInfluence_mem_NP :
    SharpThresholdInfluence ∈ NP encSharpThresholdInstance := by
  let vs : SharpThresholdInstance → List ℕ := fun x => List.range x.network.numVertices
  let check : SharpThresholdInstance × List ℕ → Bool := fun q =>
    q.1.network.isValidBool &&
      decide (q.2.length ≤ q.1.budget) &&
      decide (q.1.target ≤ (q.1.network.detFinalBits (SharpThresholdNetwork.seedMask
        q.1.network.numVertices q.2)).countP id)
  have hvs : ComputableInPolyTime vs encSharpThresholdInstance (encList encUnary) :=
    range.comp ((encSharpThresholdNetwork_numVertices_polyTime .id').comp
      (encSharpThresholdInstance_network_polyTime .id'))
  have hcheck : ComputableInPolyTime check
      (encPair encSharpThresholdInstance (encList encUnary)) encBool := by
    have hnet := (encSharpThresholdInstance_network_polyTime .id').comp
      (fst encSharpThresholdInstance (encList encUnary))
    have hbud := (encSharpThresholdInstance_budget_polyTime .id').comp
      (fst encSharpThresholdInstance (encList encUnary))
    have htgt := (encSharpThresholdInstance_target_polyTime .id').comp
      (fst encSharpThresholdInstance (encList encUnary))
    have hlU := snd encSharpThresholdInstance (encList encUnary)
    have hlB : ComputableInPolyTime (fun q : SharpThresholdInstance × List ℕ => q.2)
        (encPair encSharpThresholdInstance (encList encUnary)) (encList encNat) :=
      reencodeList hlU unary_to_binary
    have h1 := SharpThresholdNetwork.computableInPolyTime_isValidBool.comp hnet
    have h2 := binary_le' (unary_to_binary.comp ((length_list encUnary).comp hlU)) hbud
    have h3 := binary_le' htgt
      (unary_to_binary.comp (SharpThresholdNetwork.computableInPolyTime_detFinalCount.comp
        (hnet.prod hlB)))
    exact bool_and' (bool_and' h1 h2) h3
  let P : SharpThresholdInstance → Finset ℕ → Prop := fun x I =>
    x.network.IsValid ∧ I.card ≤ x.budget ∧
      (x.target : ℝ) ≤ x.network.toGeneralThresholdModel.influence
        (Finset.univ.filter fun v : Fin x.network.numVertices => v.val ∈ I)
  have hP : ∀ (x : SharpThresholdInstance) (l : List ℕ), l.Nodup → (∀ v ∈ l, v ∈ vs x) →
      (check (x, l) = true ↔ P x l.toFinset) := by
    intro x l hnd _
    have hfilt : SharpThresholdNetwork.seedFinset x.network.numVertices l =
        Finset.univ.filter fun v : Fin x.network.numVertices => v.val ∈ l.toFinset := by
      ext v; simp [SharpThresholdNetwork.seedFinset]
    simp only [check, P, Bool.and_eq_true, decide_eq_true_eq,
      SharpThresholdNetwork.isValidBool_eq_true_iff, List.toFinset_card_of_nodup hnd,
      SharpThresholdNetwork.countP_detFinalBits_seedMask, hfilt,
      SharpThresholdNetwork.influence_eq_card_detFinal, Nat.cast_le, and_assoc]
  have hmem := mem_NP_of_subsetWitness (encγ := encUnary) (P := P) hvs hcheck hP
  have hEq : SharpThresholdInfluence = {x | ∃ I : Finset ℕ, (∀ v ∈ I, v ∈ vs x) ∧ P x I} := by
    ext x
    rw [mem_SharpThresholdInfluence_iff, SharpThresholdNetwork.le_optInfluence_iff]
    constructor
    · rintro ⟨hval, S, hScard, hinf⟩
      refine ⟨S.image Fin.val, fun v hv => ?_, hval, Finset.card_image_le.trans hScard, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
        exact List.mem_range.2 i.isLt
      · have hfilt : (Finset.univ.filter fun v : Fin x.network.numVertices =>
            v.val ∈ S.image Fin.val) = S := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and]
          exact ⟨fun ⟨j, hj, hij⟩ => Fin.ext hij ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
        rwa [hfilt]
    · rintro ⟨I, _, hval, hIcard, hinf⟩
      refine ⟨hval, Finset.univ.filter fun v : Fin x.network.numVertices => v.val ∈ I, ?_, hinf⟩
      have hcard_le : (Finset.univ.filter fun v : Fin x.network.numVertices => v.val ∈ I).card ≤
          I.card :=
        Finset.card_le_card_of_injOn Fin.val (fun _ hi => (Finset.mem_filter.1 hi).2)
          (fun _ _ _ _ h => Fin.ext h)
      exact hcard_le.trans hIcard
  rwa [hEq]

/-! ## Part 3: `n ^ (1 - ε)` Inapproximability (Exercise 24.3(b)) -/

/-- **`n ^ (1 - ε)` Gap Problem for Sharp-Threshold Influence Maximization** ([Kleinberg2007],
Section 24.4, p. 623, and Exercise 24.3(b), p. 632; [KempeKleinbergTardos2003]):
among valid instances with `1 < numVertices`, yes-instances achieve optimal expected influence at
least `target`, while no-instances have optimal expected influence at most
`target / numVertices ^ (1 - ε)`. -/
@[expose] noncomputable def GapSharpThresholdInfluence (ε : ℝ) :
    PromiseProblem SharpThresholdInstance :=
  (PromiseProblem.gapMax
    (fun x => x.network.optInfluence x.budget)
    (fun x => (x.target : ℝ))
    (fun x => (x.target : ℝ) / (x.network.numVertices : ℝ) ^ (1 - ε))).restrict
    {x | x.network.IsValid ∧ 1 < x.network.numVertices}

theorem mem_yes_GapSharpThresholdInfluence {ε : ℝ} {x : SharpThresholdInstance} :
    x ∈ (GapSharpThresholdInfluence ε).yes ↔
      x.network.IsValid ∧ 1 < x.network.numVertices ∧
        (x.target : ℝ) ≤ x.network.optInfluence x.budget := by
  simp [GapSharpThresholdInfluence, and_comm, and_left_comm, and_assoc]

theorem mem_no_GapSharpThresholdInfluence {ε : ℝ} {x : SharpThresholdInstance} :
    x ∈ (GapSharpThresholdInfluence ε).no ↔
      x.network.IsValid ∧ 1 < x.network.numVertices ∧
        x.network.optInfluence x.budget ≤ (x.target : ℝ) / (x.network.numVertices : ℝ) ^ (1 - ε) ∧
        (x.target : ℝ) / (x.network.numVertices : ℝ) ^ (1 - ε) < (x.target : ℝ) := by
  simp [GapSharpThresholdInfluence, and_comm, and_left_comm, and_assoc]

/-! ### Amplifier gadget reduction from `VertexCover` -/

/-- Fixed YES gap instance with amplification exponent `d`: vertex `0` activates all `4 ^ d`
leaves with threshold `1`, giving optimal `1`-seed influence `1 + 4 ^ d ≥ 4 ^ d`. -/
private def yesGapInstance (d : ℕ) : SharpThresholdInstance :=
  let M := 4 ^ d
  ⟨⟨4 + M, (List.range M).map fun j => (0, 4 + j), List.replicate (4 + M) 1⟩, 1, M⟩

/-- Fixed NO gap instance with amplification exponent `d`: `4 + 4 ^ d` isolated vertices with
threshold `1`, giving optimal `1`-seed influence `1`. -/
private def noGapInstance (d : ℕ) : SharpThresholdInstance :=
  let M := 4 ^ d
  ⟨⟨4 + M, [], List.replicate (4 + M) 1⟩, 1, M⟩

/-- **Three-layer amplifier reduction** from `VertexCover` to `GapSharpThresholdInfluence`:
given exponent `d ≥ 2` and `(G, k)`, trivial cases map to `yesGapInstance d` / `noGapInstance d`;
otherwise, with `mV = |distinctVertices|`, `mE = |properEdges|`, `L = mV + mE + 4`, and
`M = L ^ d`, the network has:
* Layer 1 (`0 .. mV - 1`): vertex nodes (no incoming edges, threshold `1`);
* Layer 2 (`mV .. mV + mE - 1`): edge nodes (incoming edges from both endpoints, threshold `1`);
* Layer 3 (`mV + mE .. mV + mE + M - 1`): `M` amplifier nodes (incoming edges from all `mE` edge
  nodes, threshold `mE`). -/
def vertexCoverToSharpThreshold (d : ℕ) (x : VertexCoverInstance) : SharpThresholdInstance :=
  let vs := x.graph.distinctVertices
  let es := VertexCover.properEdges x.graph
  let mV := vs.length
  let mE := es.length
  if mV < x.k then noGapInstance d
  else if mE = 0 then yesGapInstance d
  else if x.k = 0 then noGapInstance d
  else
    let L := mV + mE + 4
    let M := L ^ d
    let edgesUW : List (ℕ × ℕ) :=
      es.zipIdx.flatMap fun ((a, b), j) => [(vs.idxOf a, mV + j), (vs.idxOf b, mV + j)]
    let edgesWZ : List (ℕ × ℕ) :=
      (List.range M).flatMap fun r => (List.range mE).map fun j => (mV + j, mV + mE + r)
    let thrs : List ℕ := List.replicate (mV + mE) 1 ++ List.replicate M mE
    ⟨⟨mV + mE + M, edgesUW ++ edgesWZ, thrs⟩, x.k, M⟩

/-- Core gap algebra: when `4 ≤ L`, `2 ≤ d`, `0 < ε < 1`, `2 ≤ (d + 1) * ε`, and
`n ≤ L + L ^ d`, we have `L ≤ L ^ d / n ^ (1 - ε)` and `L ^ d / n ^ (1 - ε) < L ^ d`. -/
private theorem gap_ineq_of_pow {L d n : ℕ} {ε : ℝ}
    (hL : 4 ≤ L) (hd : 2 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hde : 2 ≤ ((d + 1 : ℕ) : ℝ) * ε) (hn_pos : 1 < n) (hn_lt : n ≤ L + L ^ d) :
    (L : ℝ) ≤ ((L ^ d : ℕ) : ℝ) / (n : ℝ) ^ (1 - ε) ∧
      ((L ^ d : ℕ) : ℝ) / (n : ℝ) ^ (1 - ε) < ((L ^ d : ℕ) : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_gt1 : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos (by linarith) _
  have hpow_gt1 : (1 : ℝ) < (n : ℝ) ^ (1 - ε) := Real.one_lt_rpow hn_gt1 (by linarith)
  have hLd_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by positivity
  have hbound_nat : n < L ^ (d + 1) := by
    have hL_le : L ≤ L ^ d := Nat.le_self_pow (by omega) L
    have h2 : 2 * L ^ d < 4 * L ^ d := by
      have : 0 < L ^ d := Nat.pos_of_ne_zero (by positivity)
      omega
    have h4 : 4 * L ^ d ≤ L * L ^ d := Nat.mul_le_mul_right _ hL
    rw [pow_succ']
    omega
  have hbound_real : (n : ℝ) < (L : ℝ) ^ (d + 1) := by exact_mod_cast hbound_nat
  have hrpow_lt : (n : ℝ) ^ (1 - ε) < (L : ℝ) ^ (d - 1) := by
    calc (n : ℝ) ^ (1 - ε)
        < ((L : ℝ) ^ (d + 1)) ^ (1 - ε) :=
          Real.rpow_lt_rpow (Nat.cast_nonneg n) hbound_real (by linarith)
      _ = ((L : ℝ) ^ ((d + 1 : ℕ) : ℝ)) ^ (1 - ε) := by rw [Real.rpow_natCast]
      _ = (L : ℝ) ^ (((d + 1 : ℕ) : ℝ) * (1 - ε)) := (Real.rpow_mul hL_pos.le _ _).symm
      _ ≤ (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hL_gt1.le ?_
          have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          push_cast at hde ⊢
          linarith
      _ = (L : ℝ) ^ (d - 1) := Real.rpow_natCast (L : ℝ) (d - 1)
  have hmul : (L : ℝ) * (n : ℝ) ^ (1 - ε) ≤ ((L ^ d : ℕ) : ℝ) := by
    have hpow_eq : (L : ℝ) * (L : ℝ) ^ (d - 1) = ((L ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← pow_succ', Nat.sub_add_cancel (by omega)]
    calc (L : ℝ) * (n : ℝ) ^ (1 - ε)
        ≤ (L : ℝ) * (L : ℝ) ^ (d - 1) := (mul_le_mul_of_nonneg_left hrpow_lt.le hL_pos.le)
      _ = ((L ^ d : ℕ) : ℝ) := hpow_eq
  exact ⟨(le_div_iff₀ hpow_pos).2 hmul, (div_lt_iff₀ hpow_pos).2 (by nlinarith)⟩

private theorem yesGapInstance_mem_yes {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) :
    yesGapInstance d ∈ (GapSharpThresholdInfluence ε).yes := by
  rw [mem_yes_GapSharpThresholdInfluence]
  have hM : 16 ≤ 4 ^ d := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ d := Nat.pow_le_pow_right (by omega) hd
  refine ⟨⟨by simp [yesGapInstance], fun τ hτ => by
      simp only [yesGapInstance, List.mem_replicate] at hτ; omega, fun e he => by
      simp only [yesGapInstance, List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      dsimp [yesGapInstance]; omega⟩, by dsimp [yesGapInstance]; omega, ?_⟩
  rw [SharpThresholdNetwork.le_optInfluence_iff]
  set N := (yesGapInstance d).network
  have hnum : N.numVertices = 4 + 4 ^ d := rfl
  let v0 : Fin N.numVertices := ⟨0, by omega⟩
  refine ⟨{v0}, by simp [yesGapInstance], ?_⟩
  rw [N.influence_eq_card_detFinal]
  have hsub : (Finset.univ.filter fun v : Fin N.numVertices => 4 ≤ v.val) ⊆ N.detFinal {v0} := by
    intro v hv
    have hv4 : 4 ≤ v.val := (Finset.mem_filter.1 hv).2
    have hstep1 : v ∈ N.detStep {v0} := by
      rw [N.mem_detStep]
      right
      have hthr : N.thresholdAt v = 1 := by
        simp [SharpThresholdNetwork.thresholdAt, N, yesGapInstance]
      rw [hthr]
      refine Finset.one_le_card.2 ⟨v0, Finset.mem_inter.2 ⟨Finset.mem_singleton_self _, ?_⟩⟩
      rw [mem_inNeighbors, N.toDigraph_adj_iff]
      refine ⟨(0, v.val), ?_, rfl, rfl⟩
      simp only [N, yesGapInstance, List.mem_map, List.mem_range]
      exact ⟨v.val - 4, by have := v.isLt; omega, Prod.ext rfl (by omega)⟩
    have hle : 1 ≤ N.numVertices := by omega
    exact N.detStep_iterate_mono {v0} hle (by simpa using hstep1)
  have hcard : (Finset.univ.filter fun v : Fin N.numVertices => 4 ≤ v.val).card = 4 ^ d :=
    card_filter_ge_fin N.numVertices 4 (4 ^ d) hnum
  have hge : 4 ^ d ≤ (N.detFinal {v0}).card := hcard ▸ Finset.card_le_card hsub
  exact_mod_cast hge

private theorem noGapInstance_mem_no {d : ℕ} {ε : ℝ}
    (hd : 2 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1) (hde : 2 ≤ ((d + 1 : ℕ) : ℝ) * ε) :
    noGapInstance d ∈ (GapSharpThresholdInfluence ε).no := by
  rw [mem_no_GapSharpThresholdInfluence]
  have hM : 16 ≤ 4 ^ d := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ d := Nat.pow_le_pow_right (by omega) hd
  have hgap := gap_ineq_of_pow (L := 4) (d := d) (n := 4 + 4 ^ d) (ε := ε)
    le_rfl hd hε0 hε1 hde (by omega) (by omega)
  refine ⟨⟨by simp [noGapInstance], fun τ hτ => by
      simp only [noGapInstance, List.mem_replicate] at hτ; omega,
      fun _ h => by simp [noGapInstance] at h⟩, by dsimp [noGapInstance]; omega, ?_, hgap.2⟩
  rw [SharpThresholdNetwork.optInfluence_le_iff]
  intro S hScard
  rw [(noGapInstance d).network.influence_eq_card_detFinal]
  have hsub : (noGapInstance d).network.detFinal S ⊆ S :=
    (noGapInstance d).network.detFinal_subset_of_closed Finset.Subset.rfl fun v _ => by
      have hempty : inNeighbors (noGapInstance d).network.toDigraph v = ∅ := by
        ext u
        simp only [mem_inNeighbors, SharpThresholdNetwork.toDigraph_adj_iff, Finset.notMem_empty,
          iff_false]
        rintro ⟨_, h, _⟩
        simp [noGapInstance] at h
      rw [hempty, Finset.inter_empty, Finset.card_empty]
      exact (noGapInstance d).network.one_le_thresholdAt v
  have hle : ((noGapInstance d).network.detFinal S).card ≤ 4 :=
    ((Finset.card_le_card hsub).trans hScard).trans (by dsimp [noGapInstance]; omega)
  have hleR : (((noGapInstance d).network.detFinal S).card : ℝ) ≤ (4 : ℝ) := by exact_mod_cast hle
  exact hleR.trans hgap.1

/-- **Gap-preserving correctness of `vertexCoverToSharpThreshold`** ([Kleinberg2007],
Exercise 24.3(b), p. 632): for `0 < ε < 1` and `2 ≤ d` with `2 ≤ (d + 1) * ε`,
`vertexCoverToSharpThreshold d` maps `VertexCover` into `(GapSharpThresholdInfluence ε).yes` and
`VertexCoverᶜ` into `(GapSharpThresholdInfluence ε).no`. -/
theorem vertexCoverToSharpThreshold_maps {d : ℕ} {ε : ℝ}
    (hd : 2 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1) (hde : 2 ≤ ((d + 1 : ℕ) : ℝ) * ε) :
    Set.MapsTo (vertexCoverToSharpThreshold d) VertexCover (GapSharpThresholdInfluence ε).yes ∧
      Set.MapsTo (vertexCoverToSharpThreshold d) VertexCoverᶜ
        (GapSharpThresholdInfluence ε).no := by
  have hmain : ∀ x : VertexCoverInstance,
      (x ∈ VertexCover → vertexCoverToSharpThreshold d x ∈ (GapSharpThresholdInfluence ε).yes) ∧
      (x ∉ VertexCover → vertexCoverToSharpThreshold d x ∈ (GapSharpThresholdInfluence ε).no) := by
    intro x
    set G := x.graph
    set vs := G.distinctVertices
    set es := VertexCover.properEdges G
    set mV := vs.length
    set mE := es.length
    have hmV_card : x.graph.vertices.toFinset.card = mV :=
      (Graph.length_distinctVertices x.graph).symm
    by_cases hlt : mV < x.k
    · have hnot : x ∉ VertexCover := fun hx => by
        have hle := (mem_VertexCover_iff_exists_card_le.1 hx).1
        omega
      refine ⟨fun hx => absurd hx hnot, fun _ => ?_⟩
      simpa [vertexCoverToSharpThreshold, G, vs, es, mV, mE, hlt] using
        noGapInstance_mem_no hd hε0 hε1 hde
    · by_cases hmE0 : mE = 0
      · have hmem : x ∈ VertexCover := by
          rw [mem_VertexCover_iff_exists_card_le]
          refine ⟨by omega, ∅, fun _ h => absurd h (Finset.notMem_empty _),
            VertexCover.covers_properEdges_iff.1 fun e he => ?_, Nat.zero_le _⟩
          have hnil : VertexCover.properEdges x.graph = [] := List.eq_nil_of_length_eq_zero hmE0
          rw [hnil] at he
          cases he
        refine ⟨fun _ => ?_, fun hnot => absurd hmem hnot⟩
        simpa [vertexCoverToSharpThreshold, G, vs, es, mV, mE, hlt, hmE0] using
          yesGapInstance_mem_yes hd ε
      · by_cases hk0 : x.k = 0
        · have hnot : x ∉ VertexCover := by
            intro hx
            obtain ⟨S, _, hcov, hcard⟩ := mem_VertexCover_iff.1 hx
            have hSempty : S = ∅ := Finset.card_eq_zero.1 (hcard.trans hk0)
            have hne : es ≠ [] := fun h => hmE0 (by simp [mE, h])
            obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
            rcases (VertexCover.covers_properEdges_iff.2 hcov) e he with h1 | h2
            · exact absurd (hSempty ▸ h1) (Finset.notMem_empty _)
            · exact absurd (hSempty ▸ h2) (Finset.notMem_empty _)
          refine ⟨fun hx => absurd hx hnot, fun _ => ?_⟩
          simpa [vertexCoverToSharpThreshold, G, vs, es, mV, mE, hlt, hmE0, hk0] using
            noGapInstance_mem_no hd hε0 hε1 hde
        · -- Main case: `0 < x.k`, `0 < mE`, `x.k ≤ mV`.
          have hk_pos : 0 < x.k := Nat.pos_of_ne_zero hk0
          have hmE_pos : 0 < mE := Nat.pos_of_ne_zero hmE0
          have hk_le : x.k ≤ mV := Nat.le_of_not_lt hlt
          set L := mV + mE + 4
          set M := L ^ d
          have hL4 : 4 ≤ L := by omega
          have hM16 : 16 ≤ M := by
            calc 16 = 4 ^ 2 := by norm_num
              _ ≤ L ^ 2 := Nat.pow_le_pow_left hL4 2
              _ ≤ L ^ d := Nat.pow_le_pow_right (by omega) hd
          have hinst : vertexCoverToSharpThreshold d x =
              ⟨⟨mV + mE + M,
                (es.zipIdx.flatMap fun p =>
                    [(vs.idxOf p.1.1, mV + p.2), (vs.idxOf p.1.2, mV + p.2)]) ++
                  ((List.range M).flatMap fun r =>
                    (List.range mE).map fun j => (mV + j, mV + mE + r)),
                List.replicate (mV + mE) 1 ++ List.replicate M mE⟩, x.k, M⟩ := by
            simp [vertexCoverToSharpThreshold, G, vs, es, mV, mE, L, M, hlt, hmE0, hk0]
          set N := (vertexCoverToSharpThreshold d x).network
          have hnum : N.numVertices = mV + mE + M := by simp [N, hinst]
          have hvalid : N.IsValid := by
            rw [show N = ⟨mV + mE + M,
                (es.zipIdx.flatMap fun p =>
                    [(vs.idxOf p.1.1, mV + p.2), (vs.idxOf p.1.2, mV + p.2)]) ++
                  ((List.range M).flatMap fun r =>
                    (List.range mE).map fun j => (mV + j, mV + mE + r)),
                List.replicate (mV + mE) 1 ++ List.replicate M mE⟩ by simp [N, hinst]]
            refine ⟨by simp, fun τ hτ => ?_, fun e he => ?_⟩
            · simp only [List.mem_append, List.mem_replicate] at hτ
              rcases hτ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
            · simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                or_false, List.mem_map, List.mem_range] at he
              rcases he with ⟨⟨⟨a, b⟩, j⟩, hmem, rfl | rfl⟩ | ⟨r, hr, j, hj, rfl⟩
              · obtain ⟨hj, hget⟩ := List.mem_zipIdx' hmem
                have hjE : j < mE := hj
                have ha : a ∈ vs := Graph.mem_distinctVertices.2
                  (VertexCover.mem_properEdges.1 (hget ▸ List.getElem_mem hj)).2.1
                have hidx : vs.idxOf a < mV := List.idxOf_lt_length_of_mem ha
                exact ⟨by dsimp; omega, by dsimp; omega⟩
              · obtain ⟨hj, hget⟩ := List.mem_zipIdx' hmem
                have hjE : j < mE := hj
                have hb : b ∈ vs := Graph.mem_distinctVertices.2
                  (VertexCover.mem_properEdges.1 (hget ▸ List.getElem_mem hj)).2.2.1
                have hidx : vs.idxOf b < mV := List.idxOf_lt_length_of_mem hb
                exact ⟨by dsimp; omega, by dsimp; omega⟩
              · exact ⟨by dsimp; omega, by dsimp; omega⟩
          have hgt1 : 1 < N.numVertices := by omega
          have hthr_UW : ∀ v : Fin N.numVertices, v.val < mV + mE → N.thresholdAt v = 1 := by
            intro v hv
            rw [N.thresholdAt_eq_of_isValid hvalid v]
            have hlist : N.thresholds = List.replicate (mV + mE) 1 ++ List.replicate M mE := by
              simp [N, hinst]
            simp [hlist, List.getElem_append_left, hv]
          have hthr_Z : ∀ v : Fin N.numVertices, mV + mE ≤ v.val → N.thresholdAt v = mE := by
            intro v hv
            rw [N.thresholdAt_eq_of_isValid hvalid v]
            have hlist : N.thresholds = List.replicate (mV + mE) 1 ++ List.replicate M mE := by
              simp [N, hinst]
            simp [hlist, List.getElem_append_right, hv]
          have hadj_iff : ∀ u v : Fin N.numVertices, N.toDigraph.Adj u v ↔
              (∃ j : Fin mE, v.val = mV + j.val ∧
                (u.val = vs.idxOf es[j].1 ∨ u.val = vs.idxOf es[j].2)) ∨
              (mV ≤ u.val ∧ u.val < mV + mE ∧ mV + mE ≤ v.val) := by
            intro u v
            rw [N.toDigraph_adj_iff]
            have hedges : N.edges =
                (es.zipIdx.flatMap fun p =>
                    [(vs.idxOf p.1.1, mV + p.2), (vs.idxOf p.1.2, mV + p.2)]) ++
                  ((List.range M).flatMap fun r =>
                    (List.range mE).map fun j => (mV + j, mV + mE + r)) := by
              simp [N, hinst]
            rw [hedges]
            constructor
            · rintro ⟨e, he, hu, hv⟩
              simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                or_false, List.mem_map, List.mem_range] at he
              rcases he with ⟨⟨⟨a, b⟩, j⟩, hmem, rfl | rfl⟩ | ⟨r, hr, j, hj, rfl⟩
              · obtain ⟨hj, hget⟩ := List.mem_zipIdx' hmem
                refine Or.inl ⟨⟨j, hj⟩, hv.symm, Or.inl ?_⟩
                dsimp only at hu
                rw [Fin.getElem_fin, ← hu, ← congrArg Prod.fst hget]
              · obtain ⟨hj, hget⟩ := List.mem_zipIdx' hmem
                refine Or.inl ⟨⟨j, hj⟩, hv.symm, Or.inr ?_⟩
                dsimp only at hu
                rw [Fin.getElem_fin, ← hu, ← congrArg Prod.snd hget]
              · exact Or.inr ⟨by omega, by omega, by omega⟩
            · rintro (⟨j, hv, hu | hu⟩ | ⟨hu1, hu2, hv1⟩)
              · refine ⟨(vs.idxOf es[j].1, mV + j.val), ?_, hu.symm, hv.symm⟩
                simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                  or_false]
                exact Or.inl ⟨(es[j], j.val), mem_zipIdx_getElem es j.isLt, Or.inl rfl⟩
              · refine ⟨(vs.idxOf es[j].2, mV + j.val), ?_, hu.symm, hv.symm⟩
                simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                  or_false]
                exact Or.inl ⟨(es[j], j.val), mem_zipIdx_getElem es j.isLt, Or.inr rfl⟩
              · refine ⟨(u.val, v.val), ?_, rfl, rfl⟩
                simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
                exact Or.inr ⟨v.val - (mV + mE), by have := v.isLt; omega, u.val - mV,
                  by omega, Prod.ext (by omega) (by omega)⟩
          have hW_card :
              (Finset.univ.filter fun w : Fin N.numVertices => mV ≤ w.val ∧ w.val < mV + mE).card =
                mE :=
            card_filter_Ico_fin N.numVertices mV mE (by omega)
          have hZ_card :
              (Finset.univ.filter fun z : Fin N.numVertices => mV + mE ≤ z.val).card = M :=
            card_filter_ge_fin N.numVertices (mV + mE) M hnum
          constructor
          · -- YES case: vertex cover of size `k` activates all `W` in step 1 and all `Z` in step 2.
            intro hx
            rw [mem_yes_GapSharpThresholdInfluence]
            refine ⟨hvalid, hgt1, ?_⟩
            rw [SharpThresholdNetwork.le_optInfluence_iff]
            obtain ⟨C, hCV, hcov, hcard⟩ := mem_VertexCover_iff.1 hx
            have hcov' := VertexCover.covers_properEdges_iff.2 hcov
            let S : Finset (Fin N.numVertices) := coverSeedFinset G C N.numVertices
            have hScard : S.card = x.k :=
              (card_coverSeedFinset (by omega : mV ≤ N.numVertices) hCV).trans hcard
            have hbud : (vertexCoverToSharpThreshold d x).budget = x.k := by simp [hinst]
            have htgt : (vertexCoverToSharpThreshold d x).target = M := by simp [hinst]
            refine ⟨S, hbud ▸ hScard.le, ?_⟩
            rw [N.influence_eq_card_detFinal, htgt]
            -- Step 1: all `W` vertices activate.
            have hW_step1 : ∀ w : Fin N.numVertices,
                mV ≤ w.val → w.val < mV + mE → w ∈ N.detStep S := by
              intro w hw1 hw2
              rw [N.mem_detStep]
              right
              rw [hthr_UW w hw2]
              let j : Fin mE := ⟨w.val - mV, by omega⟩
              have hje : es[j] ∈ es := List.getElem_mem j.isLt
              rcases hcov' es[j] hje with ha | hb
              · have hmem : es[j].1 ∈ vs := Graph.mem_distinctVertices.2
                  (VertexCover.mem_properEdges.1 hje).2.1
                have hidx : vs.idxOf es[j].1 < mV := List.idxOf_lt_length_of_mem hmem
                let u : Fin N.numVertices := ⟨vs.idxOf es[j].1, by omega⟩
                refine Finset.one_le_card.2 ⟨u, Finset.mem_inter.2 ⟨
                  idxOf_mem_coverSeedFinset hmem ha _,
                  mem_inNeighbors.2 ((hadj_iff u w).2
                    (Or.inl ⟨j, by dsimp [j]; omega, Or.inl rfl⟩))⟩⟩
              · have hmem : es[j].2 ∈ vs := Graph.mem_distinctVertices.2
                  (VertexCover.mem_properEdges.1 hje).2.2.1
                have hidx : vs.idxOf es[j].2 < mV := List.idxOf_lt_length_of_mem hmem
                let u : Fin N.numVertices := ⟨vs.idxOf es[j].2, by omega⟩
                refine Finset.one_le_card.2 ⟨u, Finset.mem_inter.2 ⟨
                  idxOf_mem_coverSeedFinset hmem hb _,
                  mem_inNeighbors.2 ((hadj_iff u w).2
                    (Or.inl ⟨j, by dsimp [j]; omega, Or.inr rfl⟩))⟩⟩
            -- Step 2: all `Z` vertices activate.
            have hZ_sub : (Finset.univ.filter fun z : Fin N.numVertices => mV + mE ≤ z.val) ⊆
                N.detFinal S := by
              intro z hz
              have hz_ge : mV + mE ≤ z.val := (Finset.mem_filter.1 hz).2
              have hz_step2 : z ∈ N.detStep^[2] S := by
                rw [Function.iterate_succ_apply', Function.iterate_one, N.mem_detStep]
                right
                rw [hthr_Z z hz_ge]
                have hW_sub_in :
                    (Finset.univ.filter fun w : Fin N.numVertices => mV ≤ w.val ∧ w.val < mV + mE) ⊆
                      N.detStep S ∩ inNeighbors N.toDigraph z := by
                  intro w hw
                  rcases (Finset.mem_filter.1 hw).2 with ⟨hw1, hw2⟩
                  exact Finset.mem_inter.2 ⟨hW_step1 w hw1 hw2,
                    mem_inNeighbors.2 ((hadj_iff w z).2 (Or.inr ⟨hw1, hw2, hz_ge⟩))⟩
                exact hW_card ▸ Finset.card_le_card hW_sub_in
              exact N.detStep_iterate_mono S (by omega : 2 ≤ N.numVertices) hz_step2
            have hge : M ≤ (N.detFinal S).card := hZ_card ▸ Finset.card_le_card hZ_sub
            exact_mod_cast hge
          · -- NO case: no `k`-seed set can cover all `mE` edge nodes, so no amplifier activates.
            intro hnot
            rw [mem_no_GapSharpThresholdInfluence]
            have hbud : (vertexCoverToSharpThreshold d x).budget = x.k := by simp [hinst]
            have htgt : (vertexCoverToSharpThreshold d x).target = M := by simp [hinst]
            have hgap := gap_ineq_of_pow (L := L) (d := d) (n := N.numVertices) (ε := ε)
              hL4 hd hε0 hε1 hde hgt1 (by omega)
            rw [hbud, htgt]
            refine ⟨hvalid, hgt1, ?_, hgap.2⟩
            rw [SharpThresholdNetwork.optInfluence_le_iff]
            intro S hScard
            rw [N.influence_eq_card_detFinal]
            -- There must exist some edge `j₀` uncovered by `S ∩ (U ∪ W)`.
            have huncov : ∃ j₀ : Fin mE,
                (⟨mV + j₀.val, by omega⟩ : Fin N.numVertices) ∉ S ∧
                (⟨vs.idxOf es[j₀].1, by
                  have ha := Graph.mem_distinctVertices.2
                    (VertexCover.mem_properEdges.1 (List.getElem_mem j₀.isLt)).2.1
                  have hlt_a : vs.idxOf es[j₀].1 < mV := List.idxOf_lt_length_of_mem ha
                  omega⟩ : Fin N.numVertices) ∉ S ∧
                (⟨vs.idxOf es[j₀].2, by
                  have hb := Graph.mem_distinctVertices.2
                    (VertexCover.mem_properEdges.1 (List.getElem_mem j₀.isLt)).2.2.1
                  have hlt_b : vs.idxOf es[j₀].2 < mV := List.idxOf_lt_length_of_mem hb
                  omega⟩ : Fin N.numVertices) ∉ S := by
              by_contra hall
              push Not at hall
              let S_UW := S.filter fun i : Fin N.numVertices => i.val < mV + mE
              let mapNode : Fin N.numVertices → ℕ := fun i =>
                if i.val < mV then vs.getD i.val 0 else (es.getD (i.val - mV) (0, 0)).1
              let C : Finset ℕ := S_UW.image mapNode
              apply hnot
              rw [mem_VertexCover_iff_exists_card_le]
              refine ⟨by omega, C, ?_, VertexCover.covers_properEdges_iff.1 ?_,
                Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hScard)⟩
              · intro v hvC
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hvC
                have hilt : i.val < mV + mE := (Finset.mem_filter.1 hi).2
                dsimp only [mapNode]
                split_ifs with h1
                · rw [List.getD_eq_getElem _ _ h1]
                  exact Graph.mem_distinctVertices.1 (List.getElem_mem h1)
                · have hj : i.val - mV < mE := by omega
                  rw [List.getD_eq_getElem _ _ hj]
                  exact (VertexCover.mem_properEdges.1 (List.getElem_mem hj)).2.1
              · intro e he
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
                have hjE : j < mE := hj
                have hprop := VertexCover.mem_properEdges.1 (List.getElem_mem hjE)
                have ha : es[j].1 ∈ vs := Graph.mem_distinctVertices.2 hprop.2.1
                have hb : es[j].2 ∈ vs := Graph.mem_distinctVertices.2 hprop.2.2.1
                have hia : vs.idxOf es[j].1 < mV := List.idxOf_lt_length_of_mem ha
                have hib : vs.idxOf es[j].2 < mV := List.idxOf_lt_length_of_mem hb
                have hboundW : mV + j < N.numVertices := by omega
                have hboundA : vs.idxOf es[j].1 < N.numVertices := by omega
                have hboundB : vs.idxOf es[j].2 < N.numVertices := by omega
                by_cases hwS : (⟨mV + j, hboundW⟩ : Fin N.numVertices) ∈ S
                · left
                  refine Finset.mem_image.2 ⟨⟨mV + j, hboundW⟩,
                    Finset.mem_filter.2 ⟨hwS, by dsimp; omega⟩, ?_⟩
                  have hge : ¬ mV + j < mV := by omega
                  simp only [mapNode, hge, ↓reduceIte, Nat.add_sub_cancel_left]
                  exact congrArg Prod.fst (List.getD_eq_getElem es (0, 0) hjE)
                · by_cases haS : (⟨vs.idxOf es[j].1, hboundA⟩ : Fin N.numVertices) ∈ S
                  · left
                    refine Finset.mem_image.2 ⟨⟨vs.idxOf es[j].1, hboundA⟩,
                      Finset.mem_filter.2 ⟨haS, by dsimp; omega⟩, ?_⟩
                    simp only [mapNode, hia, ↓reduceIte, List.getD_eq_getElem _ _ hia,
                      List.getElem_idxOf hia]
                    rfl
                  · right
                    have hbS : (⟨vs.idxOf es[j].2, hboundB⟩ : Fin N.numVertices) ∈ S :=
                      hall ⟨j, hjE⟩ hwS haS
                    refine Finset.mem_image.2 ⟨⟨vs.idxOf es[j].2, hboundB⟩,
                      Finset.mem_filter.2 ⟨hbS, by dsimp; omega⟩, ?_⟩
                    simp only [mapNode, hib, ↓reduceIte, List.getD_eq_getElem _ _ hib,
                      List.getElem_idxOf hib]
                    rfl
            obtain ⟨j₀, hw0_not, ha0_not, hb0_not⟩ := huncov
            let B : Finset (Fin N.numVertices) :=
              (Finset.univ.filter fun i : Fin N.numVertices =>
                mV ≤ i.val ∧ i.val < mV + mE ∧ i.val ≠ mV + j₀.val) ∪ S
            have hfinal_sub : N.detFinal S ⊆ B := by
              refine N.detFinal_subset_of_closed Finset.subset_union_right fun v hvB => ?_
              by_cases hvU : v.val < mV
              · have hempty : inNeighbors N.toDigraph v = ∅ := by
                  ext u
                  simp only [mem_inNeighbors, Finset.notMem_empty, iff_false]
                  intro hadj
                  rcases (hadj_iff u v).1 hadj with ⟨j, hvj, _⟩ | ⟨_, _, hvz⟩ <;> omega
                rw [hempty, Finset.inter_empty, Finset.card_empty]
                exact N.one_le_thresholdAt v
              · by_cases hvW : v.val < mV + mE
                · have hv_eq : v.val = mV + j₀.val := by
                    by_contra hne
                    exact hvB (Finset.mem_union_left _
                      (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, hvW, hne⟩))
                  have hempty : B ∩ inNeighbors N.toDigraph v = ∅ := by
                    ext u
                    simp only [Finset.mem_inter, mem_inNeighbors, Finset.notMem_empty, iff_false,
                      not_and]
                    intro huB hadj
                    rcases (hadj_iff u v).1 hadj with ⟨j, hvj, hu_eq⟩ | ⟨_, _, hvz⟩
                    · have hjj : j = j₀ := Fin.ext (by omega)
                      subst hjj
                      have hu_lt : u.val < mV := by
                        have hprop := VertexCover.mem_properEdges.1 (List.getElem_mem j.isLt)
                        rcases hu_eq with h1 | h2
                        · rw [h1]; exact List.idxOf_lt_length_of_mem
                            (Graph.mem_distinctVertices.2 hprop.2.1)
                        · rw [h2]; exact List.idxOf_lt_length_of_mem
                            (Graph.mem_distinctVertices.2 hprop.2.2.1)
                      have huS : u ∈ S := by
                        rcases Finset.mem_union.1 huB with huF | huS
                        · have := (Finset.mem_filter.1 huF).2.1; omega
                        · exact huS
                      rcases hu_eq with h1 | h2
                      · have hueq : u = ⟨vs.idxOf es[j].1, by omega⟩ := Fin.ext h1
                        exact ha0_not (hueq ▸ huS)
                      · have hueq : u = ⟨vs.idxOf es[j].2, by omega⟩ := Fin.ext h2
                        exact hb0_not (hueq ▸ huS)
                    · omega
                  rw [hempty, Finset.card_empty]
                  exact N.one_le_thresholdAt v
                · -- `v ∈ Z`: missing `w₀ = mV + j₀` caps active in-neighbors below `mE`.
                  have hvZ : mV + mE ≤ v.val := by omega
                  rw [hthr_Z v hvZ]
                  let w₀ : Fin N.numVertices := ⟨mV + j₀.val, by omega⟩
                  have hw0_in : w₀ ∈ inNeighbors N.toDigraph v :=
                    mem_inNeighbors.2 ((hadj_iff w₀ v).2 (Or.inr ⟨by dsimp [w₀]; omega,
                      by dsimp [w₀]; omega, hvZ⟩))
                  have hw0_notB : w₀ ∉ B := by
                    intro hmem
                    rcases Finset.mem_union.1 hmem with hF | hS
                    · exact (Finset.mem_filter.1 hF).2.2.2 rfl
                    · exact hw0_not hS
                  have hssub : B ∩ inNeighbors N.toDigraph v ⊂ inNeighbors N.toDigraph v :=
                    Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_right, fun heq =>
                      hw0_notB (Finset.mem_inter.1 (heq.symm ▸ hw0_in)).1⟩
                  have hin_card : (inNeighbors N.toDigraph v).card = mE := by
                    have hEq : inNeighbors N.toDigraph v =
                        Finset.univ.filter
                          fun u : Fin N.numVertices => mV ≤ u.val ∧ u.val < mV + mE := by
                      ext u
                      simp only [mem_inNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
                      rw [hadj_iff]
                      exact ⟨fun h => h.elim (fun ⟨j, hvj, _⟩ => by omega)
                          (fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩),
                        fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2, hvZ⟩⟩
                    rw [hEq]
                    exact hW_card
                  exact (Finset.card_lt_card hssub).trans_eq hin_card
            have hB_card : B.card ≤ L := by
              have hF_le : (Finset.univ.filter fun i : Fin N.numVertices =>
                  mV ≤ i.val ∧ i.val < mV + mE ∧ i.val ≠ mV + j₀.val).card ≤ mE := by
                have hsub : (Finset.univ.filter fun i : Fin N.numVertices =>
                    mV ≤ i.val ∧ i.val < mV + mE ∧ i.val ≠ mV + j₀.val) ⊆
                    Finset.univ.filter fun i : Fin N.numVertices => mV ≤ i.val ∧ i.val < mV + mE :=
                  fun _ hi => Finset.mem_filter.2 ⟨Finset.mem_univ _,
                    (Finset.mem_filter.1 hi).2.1, (Finset.mem_filter.1 hi).2.2.1⟩
                exact (Finset.card_le_card hsub).trans_eq hW_card
              have hU := Finset.card_union_le
                (Finset.univ.filter fun i : Fin N.numVertices =>
                  mV ≤ i.val ∧ i.val < mV + mE ∧ i.val ≠ mV + j₀.val) S
              have hB_eq : B.card ≤
                  (Finset.univ.filter fun i : Fin N.numVertices =>
                    mV ≤ i.val ∧ i.val < mV + mE ∧ i.val ≠ mV + j₀.val).card + S.card := hU
              omega
            have hle : ((N.detFinal S).card : ℝ) ≤ (L : ℝ) := by
              exact_mod_cast (Finset.card_le_card hfinal_sub).trans hB_card
            exact hle.trans hgap.1
  exact ⟨fun x hx => (hmain x).1 hx, fun x hx => (hmain x).2 hx⟩

/-- For every fixed exponent `d`, `vertexCoverToSharpThreshold d` is computable in polynomial
time. -/
theorem computableInPolyTime_vertexCoverToSharpThreshold (d : ℕ) :
    ComputableInPolyTime (vertexCoverToSharpThreshold d)
      encVertexCoverInstance encSharpThresholdInstance := by
  have hg : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
      encVertexCoverInstance encGraph := by fun_prop
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat := by fun_prop
  have hvs : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices)
      encVertexCoverInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hg
  have hes : ComputableInPolyTime (fun x : VertexCoverInstance => VertexCover.properEdges x.graph)
      encVertexCoverInstance encEdgeList :=
    VertexCover.computableInPolyTime_properEdges.comp hg
  have hmV : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := (length_list encNat).comp hvs
  have hmE : ComputableInPolyTime
      (fun x : VertexCoverInstance => (VertexCover.properEdges x.graph).length)
      encVertexCoverInstance encUnary := (length_list (encPair encNat encNat)).comp hes
  have hmV_add_mE : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length)
      encVertexCoverInstance encUnary := unary_add.comp (hmV.prod hmE)
  have hL : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length + 4)
      encVertexCoverInstance encUnary := unary_add.comp (hmV_add_mE.prod (const 4))
  have hM : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length + 4) ^ d)
      encVertexCoverInstance encUnary := (unary_pow d).comp hL
  have hedgesUW : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (VertexCover.properEdges x.graph).zipIdx.flatMap fun p =>
          [(x.graph.distinctVertices.idxOf p.1.1, x.graph.distinctVertices.length + p.2),
            (x.graph.distinctVertices.idxOf p.1.2, x.graph.distinctVertices.length + p.2)])
      encVertexCoverInstance encEdgeList :=
    computableInPolyTime_bipartiteEdgesUW.comp hg
  have hedgesWZ : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (List.range ((x.graph.distinctVertices.length +
            (VertexCover.properEdges x.graph).length + 4) ^ d)).flatMap fun r =>
          (List.range (VertexCover.properEdges x.graph).length).map fun j =>
            (x.graph.distinctVertices.length + j,
              x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length + r))
      encVertexCoverInstance encEdgeList := by
    refine flatMapWithInput (range.comp hM) ?_
    refine mapWithInput (range.comp (hmE.comp (fst _ _))) ?_
    have hsrc : ComputableInPolyTime
        (fun s : (VertexCoverInstance × ℕ) × ℕ =>
          s.1.1.graph.distinctVertices.length + s.2)
        (encPair (encPair encVertexCoverInstance encUnary) encUnary) encNat :=
      unary_to_binary.comp (unary_add.comp ((hmV.comp (fst _ _)).comp (fst _ _) |>.prod (snd _ _)))
    have hdst : ComputableInPolyTime
        (fun s : (VertexCoverInstance × ℕ) × ℕ =>
          s.1.1.graph.distinctVertices.length + (VertexCover.properEdges s.1.1.graph).length +
            s.1.2)
        (encPair (encPair encVertexCoverInstance encUnary) encUnary) encNat :=
      unary_to_binary.comp (unary_add.comp
        ((hmV_add_mE.comp (fst _ _)).comp (fst _ _) |>.prod ((snd _ _).comp (fst _ _))))
    exact hsrc.prod hdst
  have hthrs : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        List.replicate (x.graph.distinctVertices.length +
            (VertexCover.properEdges x.graph).length) 1 ++
          List.replicate ((x.graph.distinctVertices.length +
            (VertexCover.properEdges x.graph).length + 4) ^ d)
            (VertexCover.properEdges x.graph).length)
      encVertexCoverInstance (encList encNat) :=
    (listAppend encNat).comp
      ((replicate hmV_add_mE (const 1)).prod (replicate hM (unary_to_binary.comp hmE)))
  have hmain : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (⟨⟨x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length +
              (x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length + 4) ^ d,
            ((VertexCover.properEdges x.graph).zipIdx.flatMap fun p =>
                [(x.graph.distinctVertices.idxOf p.1.1, x.graph.distinctVertices.length + p.2),
                  (x.graph.distinctVertices.idxOf p.1.2, x.graph.distinctVertices.length + p.2)]) ++
              ((List.range ((x.graph.distinctVertices.length +
                  (VertexCover.properEdges x.graph).length + 4) ^ d)).flatMap fun r =>
                (List.range (VertexCover.properEdges x.graph).length).map fun j =>
                  (x.graph.distinctVertices.length + j,
                    x.graph.distinctVertices.length +
                      (VertexCover.properEdges x.graph).length + r)),
            List.replicate (x.graph.distinctVertices.length +
                (VertexCover.properEdges x.graph).length) 1 ++
              List.replicate ((x.graph.distinctVertices.length +
                (VertexCover.properEdges x.graph).length + 4) ^ d)
                (VertexCover.properEdges x.graph).length⟩,
          x.k,
          (x.graph.distinctVertices.length + (VertexCover.properEdges x.graph).length + 4) ^ d⟩ :
            SharpThresholdInstance))
      encVertexCoverInstance encSharpThresholdInstance :=
    encSharpThresholdInstance_mk_polyTime
      (encSharpThresholdNetwork_mk_polyTime
        (unary_add.comp (hmV_add_mE.prod hM))
        ((listAppend (encPair encNat encNat)).comp (hedgesUW.prod hedgesWZ))
        hthrs)
      hk (unary_to_binary.comp hM)
  have hite := ite' (binary_lt' (unary_to_binary.comp hmV) hk) (const (noGapInstance d))
    (ite' (decide_eq' hmE (const 0)) (const (yesGapInstance d))
      (ite' (decide_eq' hk (const 0)) (const (noGapInstance d)) hmain))
  exact hite.of_enc_eq fun x => congrArg encSharpThresholdInstance <| by
    dsimp only [vertexCoverToSharpThreshold, Function.comp_apply]
    by_cases h1 : x.graph.distinctVertices.length < x.k
    · simp [h1]
    · simp only [h1, ↓reduceIte, decide_false, Bool.false_eq_true]
      by_cases h2 : (VertexCover.properEdges x.graph).length = 0
      · simp [h2]
      · simp only [h2, ↓reduceIte, decide_false, Bool.false_eq_true]
        by_cases h3 : x.k = 0
        · simp [h3]
        · simp [h3]

/-- Polynomial-time gap reduction from `VertexCover` to `GapSharpThresholdInfluence ε` for every
`0 < ε < 1` ([Kleinberg2007], Exercise 24.3(b), p. 632). -/
theorem polyTimeReducible_VertexCover_GapSharpThresholdInfluence {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    PromiseProblem.PolyTimeReducible encVertexCoverInstance encSharpThresholdInstance
      (PromiseProblem.ofSet VertexCover) (GapSharpThresholdInfluence ε) := by
  let d : ℕ := max 2 (Nat.ceil (2 / ε))
  have hd : 2 ≤ d := le_max_left _ _
  have hde : 2 ≤ ((d + 1 : ℕ) : ℝ) * ε := by
    have hceil : 2 / ε ≤ (d : ℝ) :=
      (Nat.le_ceil (2 / ε)).trans (Nat.cast_le.2 (le_max_right 2 _))
    have hmul : 2 ≤ (d : ℝ) * ε := (div_le_iff₀ hε0).1 hceil
    push_cast
    nlinarith
  obtain ⟨hyes, hno⟩ := vertexCoverToSharpThreshold_maps hd hε0 hε1 hde
  exact ⟨vertexCoverToSharpThreshold d, computableInPolyTime_vertexCoverToSharpThreshold d,
    hyes, hno⟩

/-- **`GapSharpThresholdInfluence ε` is `NP`-hard** for every `0 < ε < 1` ([Kleinberg2007],
Section 24.4, p. 623, and Exercise 24.3(b), p. 632; [KempeKleinbergTardos2003]). -/
theorem GapSharpThresholdInfluence_npHard {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    PromiseProblem.NPHard encSharpThresholdInstance (GapSharpThresholdInfluence ε) :=
  (PromiseProblem.npHard_ofSet_iff.2 VertexCover_npHard).trans
    (polyTimeReducible_VertexCover_GapSharpThresholdInfluence hε0 hε1)

/-- **`SharpThresholdInfluence` is `NP`-hard** (via the `ε = 1 / 2` gap reduction). -/
theorem SharpThresholdInfluence_npHard :
    NPHard encSharpThresholdInstance SharpThresholdInfluence := by
  refine (GapSharpThresholdInfluence_npHard (ε := 1 / 2) (by norm_num)
      (by norm_num)).npHard_of_subset
    (fun x hx => ?_) (Set.disjoint_left.2 fun x hx hno => ?_)
  · rcases mem_yes_GapSharpThresholdInfluence.1 hx with ⟨hval, _, hle⟩
    exact ⟨hval, hle⟩
  · rcases mem_no_GapSharpThresholdInfluence.1 hno with ⟨_, _, hopt, hlt⟩
    exact (hopt.trans_lt hlt).not_ge hx.2

/-- **`SharpThresholdInfluence` is `NP`-complete** ([Kleinberg2007], Exercise 24.3(a), p. 632). -/
theorem SharpThresholdInfluence_npComplete :
    NPComplete encSharpThresholdInstance SharpThresholdInfluence :=
  ⟨SharpThresholdInfluence_mem_NP, SharpThresholdInfluence_npHard⟩

/-! ### Algorithmic `n ^ (1 - ε)`-inapproximability corollaries (`P = NP`) -/

private theorem exists_nat_rat_between_unit {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) :
    ∃ p q : ℕ, 0 < q ∧ a < (p : ℝ) / (q : ℝ) ∧ (p : ℝ) / (q : ℝ) < b := by
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hab
  rw [Rat.cast_def] at hr1 hr2
  have hden_pos : 0 < r.den := Nat.pos_of_ne_zero r.den_nz
  have hden_real : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hden_pos
  have hnum_nn : 0 ≤ r.num := by
    by_contra! h
    linarith [ha0, hr1, div_neg_of_neg_of_pos (Int.cast_lt_zero.2 h) hden_real]
  have hcast : (r.num.toNat : ℝ) = (r.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnum_nn
  exact ⟨r.num.toNat, r.den, hden_pos, hcast ▸ hr1, hcast ▸ hr2⟩

/-- **Inapproximability within `n ^ (1 - ε)` for value-approximating algorithms**
([Kleinberg2007], Section 24.4, p. 623, and Exercise 24.3(b), p. 632; [KempeKleinbergTardos2003]):
for every `ε > 0`, if a polynomial-time algorithm computes a rational estimate `V x` satisfying
`optInfluence / numVertices ^ (1 - ε) ≤ V x ≤ optInfluence` on every valid sharp-threshold
instance with `1 < numVertices`, then `P = NP`. -/
theorem P_eq_NP_of_sharpThreshold_valueApprox {ε : ℝ} (hε : 0 < ε)
    {V : SharpThresholdInstance → ℚ}
    (hV : ComputableInPolyTime V encSharpThresholdInstance encRat)
    (happrox : ∀ x : SharpThresholdInstance, x.network.IsValid → 1 < x.network.numVertices →
      x.network.optInfluence x.budget / (x.network.numVertices : ℝ) ^ (1 - ε) ≤ (V x : ℝ) ∧
        (V x : ℝ) ≤ x.network.optInfluence x.budget)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  set ε₁ : ℝ := min ε (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁_le_half : ε₁ ≤ 1 / 2 := min_le_right _ _
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  set ε₂ : ℝ := ε₁ / 2 with hε₂_def
  have hε₂_pos : 0 < ε₂ := by rw [hε₂_def]; linarith
  have hε₂_lt1 : ε₂ < 1 := by rw [hε₂_def]; linarith
  obtain ⟨p, q, hq, hp_low, hp_high⟩ :=
    exists_nat_rat_between_unit (a := 1 - ε₁) (b := 1 - ε₂) (by linarith)
      (by rw [hε₂_def]; linarith)
  have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- Decider: `0 ≤ (V x).num ∧ (x.target * (V x).den) ^ q ≤ ((V x).num.natAbs) ^ q * n ^ p`.
  let dec : SharpThresholdInstance → Bool := fun x =>
    decide (0 ≤ (V x).num) &&
      decide ((x.target * (V x).den) ^ q ≤ (V x).num.natAbs ^ q * x.network.numVertices ^ p)
  have hdec : ComputableInPolyTime dec encSharpThresholdInstance encBool := by
    have hnum : ComputableInPolyTime (fun x => (V x).num) encSharpThresholdInstance encIntBin :=
      rat_num.comp hV
    have hden : ComputableInPolyTime (fun x => (V x).den) encSharpThresholdInstance encNat :=
      rat_den.comp hV
    have hn : ComputableInPolyTime (fun x : SharpThresholdInstance => x.network.numVertices)
        encSharpThresholdInstance encNat :=
      unary_to_binary.comp ((encSharpThresholdNetwork_numVertices_polyTime .id').comp
        (encSharpThresholdInstance_network_polyTime .id'))
    have htgt : ComputableInPolyTime SharpThresholdInstance.target
        encSharpThresholdInstance encNat := by fun_prop
    have hnn : ComputableInPolyTime (fun x => decide (0 ≤ (V x).num))
        encSharpThresholdInstance encBool :=
      (intBin_le' (const (0 : ℤ)) hnum).of_enc_eq fun _ => rfl
    have habs : ComputableInPolyTime (fun x => (V x).num.natAbs)
        encSharpThresholdInstance encNat := intBin_natAbs.comp hnum
    have hlhs : ComputableInPolyTime (fun x => (x.target * (V x).den) ^ q)
        encSharpThresholdInstance encNat :=
      binary_pow' (binary_mul' htgt hden) (const q)
    have hrhs : ComputableInPolyTime (fun x => (V x).num.natAbs ^ q * x.network.numVertices ^ p)
        encSharpThresholdInstance encNat :=
      binary_mul' (binary_pow' habs (const q)) (binary_pow' hn (const p))
    exact bool_and' hnn (binary_le' hlhs hrhs)
  have hmemP : GapSharpThresholdInfluence ε₂ ∈ PromiseP encSharpThresholdInstance := by
    refine mem_PromiseP_iff.2 ⟨dec, hdec, fun x hx => ?_, fun x hx => ?_⟩
    · rcases mem_yes_GapSharpThresholdInfluence.1 hx with ⟨hval, hn1, hopt⟩
      obtain ⟨hlb, _⟩ := happrox x hval hn1
      have hn_gt1 : (1 : ℝ) < (x.network.numVertices : ℝ) := by exact_mod_cast hn1
      have hV_nn : (0 : ℝ) ≤ (V x : ℝ) := by
        have hpow_pos : (0 : ℝ) < (x.network.numVertices : ℝ) ^ (1 - ε) :=
          Real.rpow_pos_of_pos (by linarith) _
        have hopt_nn : 0 ≤ x.network.optInfluence x.budget :=
          (Nat.cast_nonneg x.target).trans hopt
        exact (div_nonneg hopt_nn hpow_pos.le).trans hlb
      have hnum_nn : 0 ≤ (V x).num := by
        have hden_pos : (0 : ℝ) < ((V x).den : ℝ) := by exact_mod_cast (V x).pos
        rw [Rat.cast_def] at hV_nn
        have : (0 : ℝ) ≤ ((V x).num : ℝ) := (div_nonneg_iff.1 hV_nn).elim (fun h => h.1)
          (fun h => absurd h.2 (not_le.2 hden_pos))
        exact_mod_cast this
      have hpow_le : (x.network.numVertices : ℝ) ^ (1 - ε) ≤
          (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
      have hpow_pos : (0 : ℝ) < (x.network.numVertices : ℝ) ^ (1 - ε) :=
        Real.rpow_pos_of_pos (by linarith) _
      have hbase : (x.target : ℝ) ≤
          (V x : ℝ) * (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
        calc (x.target : ℝ)
            ≤ x.network.optInfluence x.budget := hopt
          _ = (x.network.optInfluence x.budget / (x.network.numVertices : ℝ) ^ (1 - ε)) *
                (x.network.numVertices : ℝ) ^ (1 - ε) := (div_mul_cancel₀ _ hpow_pos.ne').symm
          _ ≤ (V x : ℝ) * (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
              mul_le_mul hlb hpow_le hpow_pos.le hV_nn
      have hden_pos : (0 : ℝ) < ((V x).den : ℝ) := by exact_mod_cast (V x).pos
      have habs_eq : (((V x).num.natAbs : ℕ) : ℝ) = ((V x).num : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nn]
      have hmul : (x.target : ℝ) * ((V x).den : ℝ) ≤
          (((V x).num.natAbs : ℕ) : ℝ) * (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
        rw [Rat.cast_def, ← habs_eq] at hbase
        have := mul_le_mul_of_nonneg_right hbase hden_pos.le
        have hsimp : (((V x).num.natAbs : ℕ) : ℝ) / ((V x).den : ℝ) *
            (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) * ((V x).den : ℝ) =
            (((V x).num.natAbs : ℕ) : ℝ) * (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
          field_simp [hden_pos.ne']
        linarith
      have hpow_q : ((x.target : ℝ) * ((V x).den : ℝ)) ^ q ≤
          (((V x).num.natAbs : ℕ) : ℝ) ^ q * (x.network.numVertices : ℝ) ^ p := by
        have h1 := pow_le_pow_left₀ (by positivity) hmul q
        conv_rhs at h1 =>
          rw [mul_pow, ← Real.rpow_natCast ((x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ))) q,
            ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hq_real.ne', Real.rpow_natCast]
        exact h1
      have hnat : (x.target * (V x).den) ^ q ≤
          (V x).num.natAbs ^ q * x.network.numVertices ^ p := by
        exact_mod_cast hpow_q
      simp only [dec, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hnum_nn, hnat⟩
    · rcases mem_no_GapSharpThresholdInfluence.1 hx with ⟨hval, hn1, hopt, hlt_tgt⟩
      obtain ⟨_, hub⟩ := happrox x hval hn1
      have hn_gt1 : (1 : ℝ) < (x.network.numVertices : ℝ) := by exact_mod_cast hn1
      simp only [dec, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]
      by_cases hnum_nn : 0 ≤ (V x).num
      · right
        have htgt_pos : (0 : ℝ) < (x.target : ℝ) := by
          by_contra! h0
          have ht0 : x.target = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
          simp [ht0] at hlt_tgt
        have hpow_lt : (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) <
            (x.network.numVertices : ℝ) ^ (1 - ε₂) :=
          Real.rpow_lt_rpow_of_exponent_lt hn_gt1 hp_high
        have hpow2_pos : (0 : ℝ) < (x.network.numVertices : ℝ) ^ (1 - ε₂) :=
          Real.rpow_pos_of_pos (by linarith) _
        have hpow_pq_pos : (0 : ℝ) < (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
          Real.rpow_pos_of_pos (by linarith) _
        have hV_le : (V x : ℝ) ≤ (x.target : ℝ) / (x.network.numVertices : ℝ) ^ (1 - ε₂) :=
          hub.trans hopt
        have hstrict : (V x : ℝ) * (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) <
            (x.target : ℝ) := by
          calc (V x : ℝ) * (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ))
              ≤ ((x.target : ℝ) / (x.network.numVertices : ℝ) ^ (1 - ε₂)) *
                  (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
                mul_le_mul_of_nonneg_right hV_le hpow_pq_pos.le
            _ < ((x.target : ℝ) / (x.network.numVertices : ℝ) ^ (1 - ε₂)) *
                  (x.network.numVertices : ℝ) ^ (1 - ε₂) :=
                mul_lt_mul_of_pos_left hpow_lt (div_pos htgt_pos hpow2_pos)
            _ = (x.target : ℝ) := div_mul_cancel₀ _ hpow2_pos.ne'
        have hden_pos : (0 : ℝ) < ((V x).den : ℝ) := by exact_mod_cast (V x).pos
        have habs_eq : (((V x).num.natAbs : ℕ) : ℝ) = ((V x).num : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nn]
        have hmul : (((V x).num.natAbs : ℕ) : ℝ) *
            (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) <
            (x.target : ℝ) * ((V x).den : ℝ) := by
          rw [Rat.cast_def, ← habs_eq] at hstrict
          have := mul_lt_mul_of_pos_right hstrict hden_pos
          have hsimp : (((V x).num.natAbs : ℕ) : ℝ) / ((V x).den : ℝ) *
              (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) * ((V x).den : ℝ) =
              (((V x).num.natAbs : ℕ) : ℝ) * (x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
            field_simp [hden_pos.ne']
          linarith
        have hpow_q : (((V x).num.natAbs : ℕ) : ℝ) ^ q * (x.network.numVertices : ℝ) ^ p <
            ((x.target : ℝ) * ((V x).den : ℝ)) ^ q := by
          have h1 := pow_lt_pow_left₀ hmul (by positivity) hq.ne'
          conv_lhs at h1 =>
            rw [mul_pow, ← Real.rpow_natCast ((x.network.numVertices : ℝ) ^ ((p : ℝ) / (q : ℝ))) q,
              ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hq_real.ne', Real.rpow_natCast]
          exact h1
        exact_mod_cast hpow_q
      · exact Or.inl (lt_of_not_ge hnum_nn)
  exact (GapSharpThresholdInfluence_npHard hε₂_pos hε₂_lt1).P_eq_NP_of_mem_PromiseP hmemP enc

/-- **Inapproximability within `n ^ (1 - ε)` for seed-selecting algorithms** ([Kleinberg2007],
Section 24.4, p. 623, and Exercise 24.3(b), p. 632; [KempeKleinbergTardos2003]):
for every `ε > 0`, if a polynomial-time algorithm `A` outputs a seed list whose in-bounds vertex
set `S = seedFinset numVertices (A x)` satisfies `S.card ≤ budget` and
`optInfluence / numVertices ^ (1 - ε) ≤ influence S` (under `GeneralThresholdModel.influence`,
equivalently `CascadeModel.influence`) on every valid sharp-threshold instance with
`1 < numVertices`, then `P = NP`. -/
theorem P_eq_NP_of_sharpThreshold_approx {ε : ℝ} (hε : 0 < ε)
    {A : SharpThresholdInstance → List ℕ}
    (hA : ComputableInPolyTime A encSharpThresholdInstance (encList encNat))
    (happrox : ∀ x : SharpThresholdInstance, x.network.IsValid → 1 < x.network.numVertices →
      (SharpThresholdNetwork.seedFinset x.network.numVertices (A x)).card ≤ x.budget ∧
        x.network.optInfluence x.budget / (x.network.numVertices : ℝ) ^ (1 - ε) ≤
          x.network.toGeneralThresholdModel.influence
            (SharpThresholdNetwork.seedFinset x.network.numVertices (A x)))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  let V : SharpThresholdInstance → ℚ := fun x =>
    (((x.network.detFinalBits (SharpThresholdNetwork.seedMask x.network.numVertices (A x))).countP
      id : ℕ) : ℚ)
  have hV : ComputableInPolyTime V encSharpThresholdInstance encRat :=
    rat_natCast.comp (unary_to_binary.comp
      (SharpThresholdNetwork.computableInPolyTime_detFinalCount.comp
        ((encSharpThresholdInstance_network_polyTime .id').prod hA)))
  refine P_eq_NP_of_sharpThreshold_valueApprox hε hV (fun x hval hn1 => ?_) enc
  obtain ⟨hcard, hlb⟩ := happrox x hval hn1
  have hval_eq : (V x : ℝ) =
      x.network.toGeneralThresholdModel.influence
        (SharpThresholdNetwork.seedFinset x.network.numVertices (A x)) := by
    simp only [V, Rat.cast_natCast, SharpThresholdNetwork.countP_detFinalBits_seedMask,
      SharpThresholdNetwork.influence_eq_card_detFinal]
  rw [hval_eq]
  exact ⟨hlb, x.network.influence_le_optInfluence hcard⟩

end Cslib.Complexity
