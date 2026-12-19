/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.GameTheory.Network.InfluenceMaximization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum

/-!
# Deterministic Sharp-Threshold General Threshold / Cascade Networks

This module formalizes deterministic sharp-threshold networks ([Kleinberg2007], Section 24.3
case (i), p. 621), their exact deterministic influence evaluation, polynomial-time Boolean-vector
simulation, and `NP` membership of `SharpThresholdInfluence`:

* `Cslib.Complexity.SharpThresholdNetwork`, `Cslib.Complexity.SharpThresholdInstance`,
  `Cslib.Complexity.SharpThresholdInfluence`: encoded sharp-threshold directed networks and the
  associated decision problem.
* `Cslib.Complexity.SharpThresholdNetwork.toCascadeModel_prob_eq`,
  `Cslib.Complexity.SharpThresholdNetwork.influence_eq_card_detFinal`,
  `Cslib.Complexity.SharpThresholdNetwork.cascade_influence_eq_card_detFinal`: exact match with
  [Kleinberg2007], Section 24.3 case (i), and deterministic evaluation of expected influence under
  both `GeneralThresholdModel` and `CascadeModel`.
* `Cslib.Complexity.SharpThresholdNetwork.countP_detFinalBits_seedMask`,
  `Cslib.Complexity.SharpThresholdNetwork.computableInPolyTime_detFinalCount`,
  `Cslib.Complexity.SharpThresholdInfluence_mem_NP`: executable polynomial-time simulator and
  placement of `SharpThresholdInfluence` in `NP`.

## References

* [KempeKleinbergTardos2003]
* [Kleinberg2007]
-/

public section

namespace Cslib.Complexity

open Cslib.GameTheory.Network MeasureTheory
open Turing.MultiTapeTM ComputableInPolyTime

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
    ComputableInPolyTime isValidBool encSharpThresholdNetwork encBool :=
  bool_and'
    (bool_and' (decide_eq' (by polytime) (by polytime))
      (allWithInput (by polytime) (binary_le' (const 1) (snd _ _))))
    (allWithInput (encA := encProd encNat encNat) (by polytime)
      (bool_and'
        (binary_lt' (by polytime) (unary_to_binary.comp (by polytime)))
        (binary_lt' (by polytime) (unary_to_binary.comp (by polytime)))))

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
  rw [thresholdAt, List.getD_eq_getElem _ _ hv, max_eq_right (hN.2.1 _ (List.getElem_mem hv))]

/-- Embed `SharpThresholdNetwork` as a `GeneralThresholdModel` on `N.toDigraph`
([Kleinberg2007], Section 24.3, pp. 619–621): `g_v(X) = 1` if at least `thresholdAt v` incoming
neighbors of `v` lie in `X`, and `0` otherwise. -/
@[expose] def toGeneralThresholdModel (N : SharpThresholdNetwork) :
    GeneralThresholdModel N.toDigraph where
  thresholdFn v X := if N.thresholdAt v ≤ (X ∩ N.toDigraph.inNeighbors v).card then 1 else 0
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
neighbor `u` of `v`, `N.toCascadeModel.prob v u X = 1` iff
`(X ∩ N.toDigraph.inNeighbors v).card + 1 = τ_v`, and `0` otherwise. -/
theorem toCascadeModel_prob_eq (N : SharpThresholdNetwork) {v u : Fin N.numVertices}
    {X : Finset (Fin N.numVertices)} (hu_in : u ∈ N.toDigraph.inNeighbors v) (huX : u ∉ X) :
    N.toCascadeModel.prob v u X =
      if (X ∩ N.toDigraph.inNeighbors v).card + 1 = N.thresholdAt v then 1 else 0 := by
  have hcard : (insert u X ∩ N.toDigraph.inNeighbors v).card =
      (X ∩ N.toDigraph.inNeighbors v).card + 1 := by
    rw [Finset.insert_inter_of_mem hu_in,
      Finset.card_insert_of_notMem fun h => huX (Finset.mem_inter.1 h).1]
  rw [toCascadeModel, GeneralThresholdModel.toCascadeModel_prob]
  dsimp only [toGeneralThresholdModel]
  rw [hcard]
  split_ifs <;> (try omega) <;> norm_num

/-- One deterministic sharp-threshold activation step on `Fin N.numVertices`. -/
@[expose] def detStep (N : SharpThresholdNetwork) (A : Finset (Fin N.numVertices)) :
    Finset (Fin N.numVertices) :=
  A ∪ Finset.univ.filter fun v => N.thresholdAt v ≤ (A ∩ N.toDigraph.inNeighbors v).card

@[simp]
theorem mem_detStep (N : SharpThresholdNetwork) {A : Finset (Fin N.numVertices)}
    {v : Fin N.numVertices} :
    v ∈ N.detStep A ↔ v ∈ A ∨ N.thresholdAt v ≤ (A ∩ N.toDigraph.inNeighbors v).card := by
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

/-- Iterates of `N.detStep` from `S` form an increasing sequence of active sets. -/
theorem detStep_iterate_mono (N : SharpThresholdNetwork)
    (S : Finset (Fin N.numVertices)) : Monotone fun t => N.detStep^[t] S :=
  monotone_nat_of_le_succ fun t => by
    rw [Function.iterate_succ_apply']
    exact N.subset_detStep _

theorem subset_detFinal (N : SharpThresholdNetwork) (S : Finset (Fin N.numVertices)) :
    S ⊆ N.detFinal S :=
  N.detStep_iterate_mono S (Nat.zero_le N.numVertices)

theorem detFinal_subset_of_closed (N : SharpThresholdNetwork)
    {S B : Finset (Fin N.numVertices)} (hSB : S ⊆ B)
    (hclosed : ∀ v ∉ B, (B ∩ N.toDigraph.inNeighbors v).card < N.thresholdAt v) :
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
  exact ⟨S, (Finset.mem_filter.1 hSmem).2,
    by rw [N.influence_eq_card_detFinal, optInfluence, hSsup]⟩

theorem le_optInfluence_iff (N : SharpThresholdNetwork) (k : ℕ) (t : ℝ) :
    t ≤ N.optInfluence k ↔
      ∃ S : Finset (Fin N.numVertices),
        S.card ≤ k ∧ t ≤ N.toGeneralThresholdModel.influence S := by
  refine ⟨fun ht => ?_, fun ⟨S, hS, ht⟩ => ht.trans (N.influence_le_optInfluence hS)⟩
  obtain ⟨S, hS, hEq⟩ := N.exists_seed_influence_eq_optInfluence k
  exact ⟨S, hS, hEq ▸ ht⟩

theorem optInfluence_le_iff (N : SharpThresholdNetwork) (k : ℕ) (t : ℝ) :
    N.optInfluence k ≤ t ↔
      ∀ S : Finset (Fin N.numVertices),
        S.card ≤ k → N.toGeneralThresholdModel.influence S ≤ t := by
  refine ⟨fun ht S hS => (N.influence_le_optInfluence hS).trans ht, fun h => ?_⟩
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
  have hlt : v.val < (N.detStepBits state).length := by rw [length_detStepBits]; exact v.isLt
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [detStepBits, List.getElem_map, List.getElem_range, Bool.or_eq_true,
    decide_eq_true_eq, h v, N.mem_detStep, List.countP_range_eq_card_filter, thresholdAt]
  refine or_congr_right (Eq.to_iff <| congrArg (N.thresholdAt v ≤ ·) <| congrArg Finset.card ?_)
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Finset.mem_inter,
    Digraph.mem_inNeighbors, h u]
  rfl

/-- Counting `true` bits in `N.detFinalBits (seedMask N.numVertices l)` equals
`|(N.detFinal (seedFinset N.numVertices l))|`. -/
theorem countP_detFinalBits_seedMask (N : SharpThresholdNetwork) (l : List ℕ) :
    (N.detFinalBits (seedMask N.numVertices l)).countP id =
      (N.detFinal (seedFinset N.numVertices l)).card := by
  have hiter : ∀ t (v : Fin N.numVertices),
      (N.detStepBits^[t] (seedMask N.numVertices l)).getD v.val false = true ↔
        v ∈ N.detStep^[t] (seedFinset N.numVertices l) := by
    intro t
    induction t with
    | zero =>
      intro v
      have hlt : v.val < (seedMask N.numVertices l).length := by simp [seedMask, v.isLt]
      rw [Function.iterate_zero_apply, Function.iterate_zero_apply, List.getD_eq_getElem _ _ hlt]
      simp [seedMask, seedFinset]
    | succ t ih =>
      intro v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact N.detStepBits_corresponds ih v
  have hlen : (N.detFinalBits (seedMask N.numVertices l)).length = N.numVertices := by
    rcases Nat.eq_zero_or_pos N.numVertices with h0 | hpos
    · simp [detFinalBits, h0, seedMask]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [detFinalBits, hm, Function.iterate_succ_apply', length_detStepBits, ← hm]
  set bits := N.detFinalBits (seedMask N.numVertices l) with hbits_def
  rw [List.countP_eq_card_filter_getElem]
  refine Finset.card_bij (fun i _ => ⟨i.val, hlen ▸ i.isLt⟩) (fun i hi => ?_)
    (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq)) fun v hv => ?_
  · have hget : bits.getD i.val false = true := by
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact (Finset.mem_filter.1 hi).2
    exact (hiter N.numVertices ⟨i.val, hlen ▸ i.isLt⟩).1
      (by simpa only [hbits_def, detFinalBits] using hget)
  · have hlt : v.val < bits.length := hlen.symm ▸ v.isLt
    have hmem : bits.getD v.val false = true := by
      simpa only [hbits_def, detFinalBits] using (hiter N.numVertices v).2 hv
    refine ⟨⟨v.val, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    simpa only [id_eq, Fin.getElem_fin, List.getD_eq_getElem _ _ hlt] using hmem

@[local fun_prop]
private theorem computableInPolyTime_detStepBits :
    ComputableInPolyTime (fun p : SharpThresholdNetwork × List Bool => p.1.detStepBits p.2)
      (encProd encSharpThresholdNetwork (encList encBool)) (encList encBool) := by
  refine mapWithInput (by polytime) ?_
  have hget : ComputableInPolyTime
      (fun q : (SharpThresholdNetwork × List Bool) × ℕ => q.1.1.thresholds.getD q.2 1)
      (encProd (encProd encSharpThresholdNetwork (encList encBool)) encUnary) encNat :=
    listGetDWithInput (by polytime) (by polytime) 1
  have hthr := (ite' (binary_le' (const 1) hget) hget (const 1)).of_enc_eq
    (g := fun q => max 1 (q.1.1.thresholds.getD q.2 1)) fun q =>
      congrArg encNat <| by
        generalize q.1.1.thresholds.getD q.2 1 = t
        simp only [max_def, decide_eq_true_eq]
  exact bool_or' (listGetDWithInput (by polytime) (by polytime) false)
    (binary_le' hthr (unary_to_binary.comp (countPWithInput (by polytime)
      (bool_and' (listGetDWithInput (by polytime) (by polytime) false)
        (anyWithInput (encA := encProd encNat encNat) (by polytime) (by polytime))))))

/-- Computing the exact final active count `(N.detFinalBits (seedMask N.numVertices l)).countP id`
from a network and a binary seed list is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_detFinalCount :
    ComputableInPolyTime
      (fun p : SharpThresholdNetwork × List ℕ =>
        (p.1.detFinalBits (seedMask p.1.numVertices p.2)).countP id)
      (encProd encSharpThresholdNetwork (encList encNat)) encUnary := by
  have hn : ComputableInPolyTime (fun p : SharpThresholdNetwork × List ℕ => p.1.numVertices)
      (encProd encSharpThresholdNetwork (encList encNat)) encUnary := by polytime
  exact countPWithInput
    (iterateWith (bound := fun p => 3 * p.1.numVertices) (fst _ _) hn (by polytime [seedMask])
      computableInPolyTime_detStepBits (by have := hn.polyBounded; growth_poly) fun p i _ => by
        rw [length_encList_encBool]
        cases i with
        | zero => simp [seedMask]
        | succ i => rw [Function.iterate_succ_apply', length_detStepBits])
    (snd _ _)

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
  have hvs : ComputableInPolyTime vs encSharpThresholdInstance (encList encUnary) := by polytime
  have hcheck : ComputableInPolyTime check
      (encProd encSharpThresholdInstance (encList encUnary)) encBool :=
    bool_and' (bool_and' (by polytime) (by polytime))
      (binary_le' (by polytime)
        (unary_to_binary.comp (SharpThresholdNetwork.computableInPolyTime_detFinalCount.comp
          ((encSharpThresholdInstance_network_polyTime (fst _ _)).prod
            (reencodeList (snd _ _) unary_to_binary)))))
  let P : SharpThresholdInstance → Finset ℕ → Prop := fun x I =>
    x.network.IsValid ∧ I.card ≤ x.budget ∧
      (x.target : ℝ) ≤ x.network.toGeneralThresholdModel.influence
        (Finset.univ.filter fun v : Fin x.network.numVertices => v.val ∈ I)
  have hP : ∀ (x : SharpThresholdInstance) (l : List ℕ), l.Nodup → (∀ v ∈ l, v ∈ vs x) →
      (check (x, l) = true ↔ P x l.toFinset) := fun x l hnd _ => by
    have hfilt : SharpThresholdNetwork.seedFinset x.network.numVertices l =
        Finset.univ.filter fun v : Fin x.network.numVertices => v.val ∈ l.toFinset := by
      ext v
      simp [SharpThresholdNetwork.seedFinset]
    simp only [check, P, Bool.and_eq_true, decide_eq_true_eq,
      SharpThresholdNetwork.isValidBool_eq_true_iff, List.toFinset_card_of_nodup hnd,
      SharpThresholdNetwork.countP_detFinalBits_seedMask, hfilt,
      SharpThresholdNetwork.influence_eq_card_detFinal, Nat.cast_le, and_assoc]
  have hEq : SharpThresholdInfluence = {x | ∃ I : Finset ℕ, (∀ v ∈ I, v ∈ vs x) ∧ P x I} := by
    ext x
    rw [mem_SharpThresholdInfluence_iff, SharpThresholdNetwork.le_optInfluence_iff]
    refine ⟨fun ⟨hval, S, hScard, hinf⟩ => ⟨S.image Fin.val, fun v hv => ?_, hval,
        Finset.card_image_le.trans hScard, ?_⟩, fun ⟨I, _, hval, hIcard, hinf⟩ =>
        ⟨hval, Finset.univ.filter fun v : Fin x.network.numVertices => v.val ∈ I, ?_, hinf⟩⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
      exact List.mem_range.2 i.isLt
    · convert hinf using 2
      ext i
      simp [Fin.val_inj]
    · exact (Finset.card_le_card_of_injOn Fin.val (fun _ hi => (Finset.mem_filter.1 hi).2)
        (fun _ _ _ _ h => Fin.ext h)).trans hIcard
  rw [hEq]
  exact mem_NP_of_subsetWitness (encγ := encUnary) (P := P) hvs hcheck hP

end Cslib.Complexity
