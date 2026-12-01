/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.PCP.Approximation.IndependentSet
public import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.SingleMinded
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Complexity and inapproximability of single-minded combinatorial auctions

This module formalizes the computational hardness results for winner determination among
single-minded bidders from §11.2.1 of [BlumrosenNisan2007] (Definition 11.4, **Proposition 11.5**,
and the reduction and constant-factor hardness step toward **Proposition 11.6**, pp. 271–272):

1. **Decision and optimization model (`SingleMindedWDPInstance`, `SingleMindedWDP`,
   `GapSingleMindedWDP`)**: an encoded instance consists of a list of integer-valued single-minded
   bids `(S_i*, v_i*)` (`SingleMindedWDP.Bid`, encoded in binary via `enc_structure`) and a binary
   target social welfare `target : ℕ`. Each instance maps directly into
   `Cslib.GameTheory.CombinatorialAuction.SingleMinded` via `SingleMindedWDPInstance.toProfile`, so
   feasible winner sets are exactly `SingleMinded.IsCompatible x.toProfile W`, optimal welfare is
   `x.optWelfare`, and `SingleMindedWDP` is the decision language `{x | x.target ≤ x.optWelfare}`.
2. **Proposition 11.5 (`SingleMindedWDP_npComplete`)**: `SingleMindedWDP` is **NP-complete** with
   respect to `encSingleMindedWDP`:
   * **Membership in `NP`** (`SingleMindedWDP.mem_NP`): verified in polynomial time by
     `SingleMindedWDP.verifier`, a mask verifier (`Cslib.Complexity.maskVerifier`) checking pairwise
     disjointness of selected bundles (distinguishing identical bids by position, so repeated empty
     bundles remain compatible while repeated nonempty bundles conflict) and binary total welfare
     at least `x.target`.
   * **NP-hardness** (`SingleMindedWDP_npHard`, `polyTimeReducible_IndependentSet_SingleMindedWDP`):
     polynomial-time reduction `IndependentSet.toSingleMindedWDP` mapping each declared vertex
     `v ∈ G.distinctVertices` to a bidder of value `1` desiring the canonicalized incident edges
     `Nat.pair (min i j) (max i j)` (for adjacent distinct declared vertices `i, j`), proving exact
     equality `(IndependentSet.toSingleMindedWDP x).optWelfare = x.graph.indepNum`
     (`optWelfare_toSingleMindedWDP`).
3. **Reduction and constant-factor inapproximability toward Proposition 11.6**:
   * **Gap-preserving reduction** (`polyTimeReducible_GapIndependentSet_GapSingleMindedWDP`):
     `IndependentSet.toSingleMindedWDP` reduces `GapIndependentSet s` to `GapSingleMindedWDP s` in
     polynomial time for every `s : ℝ`, while mapping `n` distinct declared vertices to `n` bidders
     and at most `n * (n - 1) / 2 ≤ n ^ 2` distinct items (`card_items_toSingleMindedWDP_le_sq`,
     `two_mul_card_items_toSingleMindedWDP_le`).
   * **Constant-factor NP-hardness** (`GapSingleMindedWDP_npHard`,
     `GapSingleMindedWDP_notMem_PromiseP`): composing with `GapIndependentSet_npHard`
     proves that for every fixed constant `0 < s < 1`, approximating single-minded WDP within factor
     `1 / s` (distinguishing `optWelfare ≥ k` from `optWelfare ≤ s * k`) is NP-hard and outside
     `PromiseP` unless `P = NP`. Strengthening this constant-factor bound to the size-dependent
     `m^(1 / 2 - ε)` bound of Proposition 11.6 depends on the open size-dependent `n^(1 - ε)`
     Independent Set PCP gap (#4772, #4711; tracked under #7789).

## Main definitions

* `Cslib.GameTheory.CombinatorialAuction.SingleMindedWDP.Bid`, `encBid`: binary-encoded
  integer single-minded bid `(bundle, value)`.
* `Cslib.GameTheory.CombinatorialAuction.SingleMindedWDPInstance`, `encSingleMindedWDP`: binary-
  encoded single-minded WDP instance `(bids, target)`.
* `Cslib.GameTheory.CombinatorialAuction.SingleMindedWDPInstance.toProfile`, `optWelfare`,
  `items`: bridge to `SingleMinded.SingleMindedBid`, exact optimal welfare, and distinct item set.
* `Cslib.GameTheory.CombinatorialAuction.SingleMindedWDP`,
  `Cslib.GameTheory.CombinatorialAuction.SingleMindedWDP.verifier`: decision problem and polynomial-
  time NP verifier.
* `Cslib.GameTheory.CombinatorialAuction.GapSingleMindedWDP`: constant-factor gap promise problem
  for single-minded WDP.
* `Cslib.GameTheory.CombinatorialAuction.IndependentSet.toSingleMindedWDP`: polynomial-time
  reduction from `IndependentSet` to `SingleMindedWDP`.

## Main results

* `Cslib.GameTheory.CombinatorialAuction.SingleMindedWDP.mem_NP`:
  `SingleMindedWDP ∈ NP encSingleMindedWDP`.
* `Cslib.GameTheory.CombinatorialAuction.IndependentSet.optWelfare_toSingleMindedWDP`,
  `Cslib.GameTheory.CombinatorialAuction.IndependentSet.two_mul_card_items_toSingleMindedWDP_le`,
  `Cslib.GameTheory.CombinatorialAuction.IndependentSet.card_items_toSingleMindedWDP_le_sq`:
  exact welfare preservation and quadratic item-count bound `2 m ≤ n (n - 1)`.
* `Cslib.GameTheory.CombinatorialAuction.polyTimeReducible_IndependentSet_SingleMindedWDP`,
  `Cslib.GameTheory.CombinatorialAuction.SingleMindedWDP_npHard`,
  `Cslib.GameTheory.CombinatorialAuction.SingleMindedWDP_npComplete`: **Proposition 11.5**
  ([BlumrosenNisan2007], p. 271) — single-minded WDP is NP-complete.
* `Cslib.GameTheory.CombinatorialAuction.polyTimeReducible_GapIndependentSet_GapSingleMindedWDP`,
  `Cslib.GameTheory.CombinatorialAuction.GapSingleMindedWDP_npHard`,
  `Cslib.GameTheory.CombinatorialAuction.GapSingleMindedWDP_notMem_PromiseP`: gap-preserving
  reduction and constant-factor NP-hardness step toward **Proposition 11.6** ([BlumrosenNisan2007],
  p. 272).

## References

* [L. Blumrosen and N. Nisan, *Combinatorial Auctions*][BlumrosenNisan2007], Chapter 11, §11.2.1,
  pp. 271–272.
-/

public section

namespace Cslib.GameTheory.CombinatorialAuction

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ## 1. Encoded single-minded WDP instances and bridge to `SingleMinded` -/

namespace SingleMindedWDP

/-- A single-minded bid `(S*, v*)` for encoded winner determination, with desired item list `bundle`
(treated as a finite set `bundle.toFinset`) and nonnegative integer value `value`
([BlumrosenNisan2007], Definition 11.4, p. 271). -/
@[ext]
structure Bid where
  /-- Item identifiers desired by the bidder. -/
  bundle : List ℕ
  /-- Integer valuation for receiving all items in `bundle`. -/
  value : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `SingleMindedWDP.Bid` as `(bundle, value)`: framed list of binary item IDs
followed by binary value. -/
enc_structure encBid : Bid where
  bundle : (encList encNat),
  value : encNat

attribute [fun_prop] encBid_bundle_polyTime encBid_value_polyTime encBid_mk_polyTime

end SingleMindedWDP

/-- An encoded decision/optimization instance of the single-minded winner determination problem
([BlumrosenNisan2007], Definition 11.4 and Proposition 11.5, p. 271): a list of bids `bids` and a
welfare threshold `target`. -/
@[ext]
structure SingleMindedWDPInstance where
  /-- The list of single-minded bids, one per bidder `i : Fin bids.length`. -/
  bids : List SingleMindedWDP.Bid
  /-- Target total social welfare `k`. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `SingleMindedWDPInstance` as `(bids, target)`: framed list of binary bids
followed by binary target. -/
enc_structure encSingleMindedWDP : SingleMindedWDPInstance where
  bids : (encList SingleMindedWDP.encBid),
  target : encNat

attribute [fun_prop] encSingleMindedWDP_bids_polyTime encSingleMindedWDP_target_polyTime
  encSingleMindedWDP_mk_polyTime

namespace SingleMindedWDPInstance

/-- Real-valued single-minded bid profile (`SingleMinded.SingleMindedBid ℕ`) induced by an encoded
instance `x` on bidder index type `Fin x.bids.length`. -/
@[expose] def toProfile (x : SingleMindedWDPInstance) :
    Fin x.bids.length → SingleMinded.SingleMindedBid ℕ :=
  fun i => ⟨(x.bids.get i).bundle.toFinset, ((x.bids.get i).value : ℝ)⟩

/-- Total integer social welfare achieved by winner set `W : Finset (Fin x.bids.length)`. -/
@[expose] def winnerWelfare (x : SingleMindedWDPInstance) (W : Finset (Fin x.bids.length)) : ℕ :=
  ∑ i ∈ W, (x.bids.get i).value

/-- Optimal integer social welfare over all compatible winner sets of `x`. -/
noncomputable def optWelfare (x : SingleMindedWDPInstance) : ℕ :=
  open Classical in
  ((Finset.univ : Finset (Fin x.bids.length)).powerset.filter
    (SingleMinded.IsCompatible x.toProfile)).sup x.winnerWelfare

/-- The set of all distinct item identifiers requested by at least one bidder in `x`. -/
def items (x : SingleMindedWDPInstance) : Finset ℕ :=
  Finset.univ.biUnion fun i : Fin x.bids.length => (x.bids.get i).bundle.toFinset

theorem winnerWelfare_le_optWelfare {x : SingleMindedWDPInstance}
    {W : Finset (Fin x.bids.length)} (hW : SingleMinded.IsCompatible x.toProfile W) :
    x.winnerWelfare W ≤ x.optWelfare := by
  classical
  unfold optWelfare
  exact Finset.le_sup (f := x.winnerWelfare)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ W), hW⟩)

theorem exists_isCompatible_winnerWelfare_eq_optWelfare (x : SingleMindedWDPInstance) :
    ∃ W : Finset (Fin x.bids.length),
      SingleMinded.IsCompatible x.toProfile W ∧ x.winnerWelfare W = x.optWelfare := by
  classical
  have hne : ((Finset.univ : Finset (Fin x.bids.length)).powerset.filter
      (SingleMinded.IsCompatible x.toProfile)).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), by
      simp [SingleMinded.IsCompatible]⟩⟩
  obtain ⟨W, hWmem, hWmax⟩ := Finset.exists_max_image _ x.winnerWelfare hne
  have hWcomp : SingleMinded.IsCompatible x.toProfile W := (Finset.mem_filter.1 hWmem).2
  refine ⟨W, hWcomp, le_antisymm (winnerWelfare_le_optWelfare hWcomp) ?_⟩
  unfold optWelfare
  exact Finset.sup_le fun U hU => hWmax U hU

theorem le_optWelfare_iff {x : SingleMindedWDPInstance} {k : ℕ} :
    k ≤ x.optWelfare ↔
      ∃ W : Finset (Fin x.bids.length),
        SingleMinded.IsCompatible x.toProfile W ∧ k ≤ x.winnerWelfare W := by
  constructor
  · intro hk
    obtain ⟨W, hW, heq⟩ := x.exists_isCompatible_winnerWelfare_eq_optWelfare
    exact ⟨W, hW, heq ▸ hk⟩
  · rintro ⟨W, hW, hk⟩
    exact hk.trans (winnerWelfare_le_optWelfare hW)

end SingleMindedWDPInstance

/-- The decision problem **Single-Minded Winner Determination** (`SingleMindedWDP`,
[BlumrosenNisan2007], Proposition 11.5, p. 271): instances `(bids, target)` admitting a compatible
winner set of total social welfare at least `target`. -/
@[expose] def SingleMindedWDP : Set SingleMindedWDPInstance :=
  {x | x.target ≤ x.optWelfare}

theorem mem_SingleMindedWDP_iff {x : SingleMindedWDPInstance} :
    x ∈ SingleMindedWDP ↔
      ∃ W : Finset (Fin x.bids.length),
        SingleMinded.IsCompatible x.toProfile W ∧ x.target ≤ x.winnerWelfare W :=
  SingleMindedWDPInstance.le_optWelfare_iff

/-- Constant-factor gap promise problem for single-minded winner determination: yes-instances have
`optWelfare ≥ target`, and no-instances have `optWelfare ≤ s * target` (matching
`Cslib.Complexity.GapIndependentSet s`). -/
@[expose] noncomputable def GapSingleMindedWDP (s : ℝ) : PromiseProblem SingleMindedWDPInstance :=
  PromiseProblem.gapMax (fun x => (x.optWelfare : ℝ)) (fun x => (x.target : ℝ))
    (fun x => s * (x.target : ℝ))

theorem yes_GapSingleMindedWDP (s : ℝ) : (GapSingleMindedWDP s).yes = SingleMindedWDP := by
  ext x
  simp only [GapSingleMindedWDP, PromiseProblem.mem_yes_gapMax, Nat.cast_le, SingleMindedWDP,
    Set.mem_ofPred_eq]

/-! ## 2. Membership in NP (`SingleMindedWDP ∈ NP encSingleMindedWDP`) -/

namespace SingleMindedWDP

/-- Executable disjointness check for two single-minded bids: no item of `b₁.bundle` appears in
`b₂.bundle`. -/
@[expose] def bidsDisjointBool (b₁ b₂ : Bid) : Bool :=
  b₁.bundle.all fun a => !b₂.bundle.contains a

private theorem bidsDisjointBool_eq_true_iff (b₁ b₂ : Bid) :
    bidsDisjointBool b₁ b₂ = true ↔ Disjoint b₁.bundle.toFinset b₂.bundle.toFinset := by
  simp only [bidsDisjointBool, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, List.contains_iff_mem, Finset.disjoint_left, List.mem_toFinset]

/-- Executable pairwise compatibility check on a list of selected bids: distinct list positions
have disjoint bundles (allowing repeated empty bundles while rejecting repeated nonempty bundles).
-/
@[expose] def allCompatibleBool (l : List Bid) : Bool :=
  l.zipIdx.all fun p => l.zipIdx.all fun q =>
    decide (p.2 = q.2) || bidsDisjointBool p.1 q.1

private theorem allCompatibleBool_eq_true_iff (l : List Bid) :
    allCompatibleBool l = true ↔
      l.Pairwise (fun b₁ b₂ => Disjoint b₁.bundle.toFinset b₂.bundle.toFinset) := by
  rw [List.pairwise_iff_getElem]
  simp only [allCompatibleBool, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    bidsDisjointBool_eq_true_iff]
  constructor
  · intro h i j hi hj hij
    have hpi : (l[i], i) ∈ l.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hi]
    have hpj : (l[j], j) ∈ l.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hj]
    rcases h (l[i], i) hpi (l[j], j) hpj with heq | hdisj
    · omega
    · exact hdisj
  · intro h p hp q hq
    rw [List.mem_zipIdx_iff_getElem?] at hp hq
    have hp_lt : p.2 < l.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hp
      exact Option.some_ne_none _ hp.symm
    have hq_lt : q.2 < l.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hq
      exact Option.some_ne_none _ hq.symm
    have hp_eq : l[p.2] = p.1 := Option.some.inj (by rwa [List.getElem?_eq_getElem hp_lt] at hp)
    have hq_eq : l[q.2] = q.1 := Option.some.inj (by rwa [List.getElem?_eq_getElem hq_lt] at hq)
    rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
    · exact Or.inr (hp_eq ▸ hq_eq ▸ h p.2 q.2 hp_lt hq_lt hlt)
    · exact Or.inl heq
    · exact Or.inr ((hp_eq ▸ hq_eq ▸ h q.2 p.2 hq_lt hp_lt hgt).symm)

/-- Executable check on selected bids: pairwise bundle disjointness and total value ≥ `x.target`. -/
@[expose] def checkSelected (p : SingleMindedWDPInstance × List Bid) : Bool :=
  allCompatibleBool p.2 && decide (p.1.target ≤ (p.2.map Bid.value).sum)

/-- Polynomial-time mask verifier for `SingleMindedWDP`: selects winning bids from `x.bids` via the
certificate mask `w` (`Cslib.Complexity.maskVerifier`) and runs `checkSelected`. -/
@[expose] def verifier : SingleMindedWDPInstance × List Bool → Bool :=
  maskVerifier SingleMindedWDPInstance.bids checkSelected

private theorem maskSelect_eq_finRange_map (l : List Bid) (w : List Bool) :
    maskSelect l w =
      ((List.finRange l.length).filter fun i => w.getD i.val false).map l.get := by
  rw [maskSelect_eq_map_filter_range l w default]
  have hrange : List.range l.length = (List.finRange l.length).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  rw [hrange, List.filter_map, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp

private theorem maskSelect_pairwise_iff (x : SingleMindedWDPInstance) (w : List Bool) :
    (maskSelect x.bids w).Pairwise (fun b₁ b₂ => Disjoint b₁.bundle.toFinset b₂.bundle.toFinset) ↔
      SingleMinded.IsCompatible x.toProfile
        (Finset.univ.filter fun i : Fin x.bids.length => w.getD i.val false = true) := by
  rw [maskSelect_eq_finRange_map, List.pairwise_map]
  have hnodup : ((List.finRange x.bids.length).filter fun i => w.getD i.val false).Nodup :=
    (List.nodup_finRange _).filter _
  constructor
  · intro hpair i hi j hj hne
    have hi_mem : i ∈ (List.finRange x.bids.length).filter fun k => w.getD k.val false :=
      List.mem_filter.2 ⟨List.mem_finRange i, (Finset.mem_filter.1 hi).2⟩
    have hj_mem : j ∈ (List.finRange x.bids.length).filter fun k => w.getD k.val false :=
      List.mem_filter.2 ⟨List.mem_finRange j, (Finset.mem_filter.1 hj).2⟩
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hi_mem
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hj_mem
    have hab : a ≠ b := fun h => hne (by subst h; rfl)
    rw [List.pairwise_iff_getElem] at hpair
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hpair a b ha hb hlt
    · exact (hpair b a hb ha hgt).symm
  · intro hcomp
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    set fl := (List.finRange x.bids.length).filter fun k => w.getD k.val false
    have hia : fl[a] ∈ Finset.univ.filter fun i : Fin x.bids.length =>
        w.getD i.val false = true :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (List.mem_filter.1 (List.getElem_mem ha)).2⟩
    have hib : fl[b] ∈ Finset.univ.filter fun i : Fin x.bids.length =>
        w.getD i.val false = true :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (List.mem_filter.1 (List.getElem_mem hb)).2⟩
    have hne : fl[a] ≠ fl[b] := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.1 hnodup
      have hfin : (⟨a, ha⟩ : Fin fl.length) = ⟨b, hb⟩ := hinj heq
      exact (Nat.ne_of_lt hab) (congrArg Fin.val hfin)
    exact hcomp hia hib hne

private theorem maskSelect_value_sum (x : SingleMindedWDPInstance) (w : List Bool) :
    ((maskSelect x.bids w).map Bid.value).sum =
      x.winnerWelfare
        (Finset.univ.filter fun i : Fin x.bids.length => w.getD i.val false = true) := by
  rw [maskSelect_eq_finRange_map, List.map_map]
  set fl := (List.finRange x.bids.length).filter fun i => w.getD i.val false
  have hnodup : fl.Nodup := (List.nodup_finRange _).filter _
  have htoFinset : fl.toFinset =
      Finset.univ.filter fun i : Fin x.bids.length => w.getD i.val false = true := by
    ext i
    simp [fl]
  rw [SingleMindedWDPInstance.winnerWelfare, ← htoFinset, ← List.sum_toFinset _ hnodup]
  rfl

/-- `SingleMindedWDP.verifier` verifies `SingleMindedWDP` with certificates of length equal to the
encoded instance length (`Polynomial.X`). -/
theorem isVerifier :
    IsVerifier encSingleMindedWDP Polynomial.X verifier SingleMindedWDP := by
  intro x
  rw [Polynomial.eval_X, mem_SingleMindedWDP_iff]
  constructor
  · rintro ⟨W, hWcomp, hWval⟩
    have hlen : x.bids.length ≤ (encSingleMindedWDP x).length :=
      (length_le_length_encList encBid x.bids).trans (by enc_len [encSingleMindedWDP_apply])
    let w : List Bool :=
      (List.finRange x.bids.length).map (fun i => decide (i ∈ W)) ++
        List.replicate ((encSingleMindedWDP x).length - x.bids.length) false
    have hw_len : w.length = (encSingleMindedWDP x).length := by
      simp only [w, List.length_append, List.length_map, List.length_finRange,
        List.length_replicate]
      omega
    have hW_eq :
        (Finset.univ.filter fun i : Fin x.bids.length => w.getD i.val false = true) = W := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [i.isLt]), List.getElem?_eq_getElem (by simp [i.isLt])]
      simp
    refine ⟨w, hw_len, ?_⟩
    simp only [verifier, maskVerifier, checkSelected, Bool.and_eq_true,
      allCompatibleBool_eq_true_iff, decide_eq_true_eq, maskSelect_pairwise_iff,
      maskSelect_value_sum, hW_eq]
    exact ⟨hWcomp, hWval⟩
  · rintro ⟨w, -, hacc⟩
    simp only [verifier, maskVerifier, checkSelected, Bool.and_eq_true,
      allCompatibleBool_eq_true_iff, decide_eq_true_eq, maskSelect_pairwise_iff,
      maskSelect_value_sum] at hacc
    exact ⟨_, hacc.1, hacc.2⟩

/-- Checking disjointness of two binary-encoded bids is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bidsDisjointBool :
    ComputableInPolyTime (fun p : Bid × Bid => bidsDisjointBool p.1 p.2)
      (encPair encBid encBid) encBool := by
  unfold bidsDisjointBool
  fun_prop

/-- Checking pairwise compatibility of a list of binary-encoded bids is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_allCompatibleBool :
    ComputableInPolyTime allCompatibleBool (encList encBid) encBool := by
  unfold allCompatibleBool
  have hcomp : ComputableInPolyTime
      (fun p : (Bid × ℕ) × (Bid × ℕ) =>
        match p with | ((b₁, i), (b₂, j)) => decide (i = j) || bidsDisjointBool b₁ b₂)
      (encPair (encPair encBid encUnary) (encPair encBid encUnary)) encBool := by
    have heq := unary_beq (snd encBid encUnary |>.comp (fst _ _))
      (snd encBid encUnary |>.comp (snd _ _))
    have hdisj := computableInPolyTime_bidsDisjointBool.comp
      ((fst encBid encUnary |>.comp (fst _ _)).prod (fst encBid encUnary |>.comp (snd _ _)))
    exact bool_or' heq hdisj
  have hinner : ComputableInPolyTime
      (fun x : List (Bid × ℕ) × (Bid × ℕ) =>
        match x with | (l, (b₁, i)) => l.all fun q => decide (i = q.2) || bidsDisjointBool b₁ q.1)
      (encPair (encList (encPair encBid encUnary)) (encPair encBid encUnary)) encBool :=
    allWith hcomp (snd _ _) (fst _ _)
  have houter : ComputableInPolyTime
      (fun z : List (Bid × ℕ) =>
        z.all fun p => z.all fun q => decide (p.2 = q.2) || bidsDisjointBool p.1 q.1)
      (encList (encPair encBid encUnary)) encBool :=
    allWith hinner id' id'
  exact houter.comp (zipIdx encBid)

/-- `SingleMindedWDP.verifier` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encPair encSingleMindedWDP encBits) encBool := by
  have hsum : ComputableInPolyTime (fun l : List Bid => (l.map Bid.value).sum)
      (encList encBid) encNat :=
    binary_sum.comp (map (encBid_value_polyTime id'))
  have hcheck : ComputableInPolyTime checkSelected
      (encWithEntries encSingleMindedWDP encBid) encBool :=
    bool_and'
      (computableInPolyTime_allCompatibleBool.comp (snd encSingleMindedWDP (encList encBid)))
      (binary_le' (encSingleMindedWDP_target_polyTime (fst _ _))
        (hsum.comp (snd encSingleMindedWDP (encList encBid))))
  exact computableInPolyTime_maskVerifier (encSingleMindedWDP_bids_polyTime id') hcheck

/-- **`SingleMindedWDP` belongs to `NP`** ([BlumrosenNisan2007], Proposition 11.5, p. 271). -/
theorem mem_NP : SingleMindedWDP ∈ NP encSingleMindedWDP :=
  ⟨Polynomial.X, verifier, computableInPolyTime_verifier, isVerifier⟩

end SingleMindedWDP

/-! ## 3. Polynomial-time reduction from `IndependentSet` (Propositions 11.5 & 11.6) -/

namespace IndependentSet

/-- The canonical undirected edge item identifier `Nat.pair (min i j) (max i j)` for two vertex
indices `i, j` in `G.distinctVertices`. -/
private def edgeItem (i j : ℕ) : ℕ :=
  Nat.pair (min i j) (max i j)

private theorem edgeItem_comm (i j : ℕ) : edgeItem i j = edgeItem j i := by
  simp [edgeItem, min_comm, max_comm]

private theorem edgeItem_eq_iff {i₁ j₁ i₂ j₂ : ℕ} :
    edgeItem i₁ j₁ = edgeItem i₂ j₂ ↔
      (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
  simp only [edgeItem, Nat.pair_eq_pair]
  constructor
  · intro ⟨hmin, hmax⟩
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨min_comm _ _, max_comm _ _⟩

/-- Polynomial-time reduction from `IndependentSet` to `SingleMindedWDP` ([BlumrosenNisan2007],
proof of Proposition 11.5, p. 271): each distinct declared vertex `i` of `x.graph` becomes a
unit-value bidder desiring all canonicalized incident edges `edgeItem i j` to adjacent distinct
declared vertices `j`, with the same welfare target `x.m`. -/
def toSingleMindedWDP (x : IndependentSetInstance) : SingleMindedWDPInstance :=
  let indexed := x.graph.distinctVertices.zipIdx
  ⟨indexed.map fun p =>
      ⟨(indexed.filter fun q => x.graph.adjBool p.1 q.1).map fun q => edgeItem p.2 q.2, 1⟩,
    x.m⟩

theorem length_bids_toSingleMindedWDP (x : IndependentSetInstance) :
    (toSingleMindedWDP x).bids.length = x.graph.distinctVertices.length := by
  simp [toSingleMindedWDP]

theorem target_toSingleMindedWDP (x : IndependentSetInstance) :
    (toSingleMindedWDP x).target = x.m := by
  rfl

private theorem mem_bundle_toSingleMindedWDP_iff (x : IndependentSetInstance)
    (i : Fin (toSingleMindedWDP x).bids.length) (a : ℕ) :
    a ∈ ((toSingleMindedWDP x).bids.get i).bundle ↔
      ∃ j : Fin x.graph.distinctVertices.length,
        x.graph.toSimpleGraph.Adj (x.graph.distinctVertices.get ⟨i.val,
          by simpa [length_bids_toSingleMindedWDP] using i.isLt⟩)
          (x.graph.distinctVertices.get j) ∧
        a = edgeItem i.val j.val := by
  have hi : i.val < x.graph.distinctVertices.length := by
    simpa [length_bids_toSingleMindedWDP] using i.isLt
  rw [List.get_eq_getElem]
  have hget : (toSingleMindedWDP x).bids[i.val].bundle =
      (x.graph.distinctVertices.zipIdx.filter fun q =>
        x.graph.adjBool x.graph.distinctVertices[i.val] q.1).map fun q => edgeItem i.val q.2 := by
    simp [toSingleMindedWDP]
  rw [hget]
  simp only [List.mem_map, List.mem_filter, Graph.adjBool_eq_true_iff, List.get_eq_getElem]
  constructor
  · rintro ⟨⟨w, k⟩, ⟨hmem, hadj⟩, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    have hk_lt : k < x.graph.distinctVertices.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmem
      exact Option.some_ne_none _ hmem.symm
    have hw_eq : x.graph.distinctVertices[k] = w :=
      Option.some.inj (by rwa [List.getElem?_eq_getElem hk_lt] at hmem)
    exact ⟨⟨k, hk_lt⟩, hw_eq.symm ▸ hadj, rfl⟩
  · rintro ⟨j, hadj, rfl⟩
    refine ⟨(x.graph.distinctVertices[j.val], j.val), ⟨?_, hadj⟩, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [j.isLt]

private theorem disjoint_bundles_toSingleMindedWDP_iff (x : IndependentSetInstance)
    {i j : Fin (toSingleMindedWDP x).bids.length} (hij : i ≠ j) :
    Disjoint ((toSingleMindedWDP x).bids.get i).bundle.toFinset
      ((toSingleMindedWDP x).bids.get j).bundle.toFinset ↔
      ¬ x.graph.toSimpleGraph.Adj
        (x.graph.distinctVertices.get
          ⟨i.val, by simpa [length_bids_toSingleMindedWDP] using i.isLt⟩)
        (x.graph.distinctVertices.get
          ⟨j.val, by simpa [length_bids_toSingleMindedWDP] using j.isLt⟩) := by
  have hi : i.val < x.graph.distinctVertices.length := by
    simpa [length_bids_toSingleMindedWDP] using i.isLt
  have hj : j.val < x.graph.distinctVertices.length := by
    simpa [length_bids_toSingleMindedWDP] using j.isLt
  rw [Finset.disjoint_left]
  constructor
  · intro hdisj hadj
    have hmem_i : edgeItem i.val j.val ∈ ((toSingleMindedWDP x).bids.get i).bundle :=
      (mem_bundle_toSingleMindedWDP_iff x i _).2 ⟨⟨j.val, hj⟩, hadj, rfl⟩
    have hmem_j : edgeItem i.val j.val ∈ ((toSingleMindedWDP x).bids.get j).bundle :=
      (mem_bundle_toSingleMindedWDP_iff x j _).2 ⟨⟨i.val, hi⟩, hadj.symm, edgeItem_comm i.val j.val⟩
    exact hdisj (List.mem_toFinset.2 hmem_i) (List.mem_toFinset.2 hmem_j)
  · intro hnot a hai haj
    obtain ⟨k₁, hadj₁, rfl⟩ := (mem_bundle_toSingleMindedWDP_iff x i a).1 (List.mem_toFinset.1 hai)
    obtain ⟨k₂, hadj₂, heq⟩ := (mem_bundle_toSingleMindedWDP_iff x j _).1 (List.mem_toFinset.1 haj)
    rcases edgeItem_eq_iff.1 heq with ⟨hij', _⟩ | ⟨hik₂, hk₁j⟩
    · exact hij (Fin.ext hij')
    · have hk₁_eq : k₁ = ⟨j.val, hj⟩ := Fin.ext hk₁j
      exact hnot (hk₁_eq ▸ hadj₁)

/-- **Exact optimal-welfare preservation** ([BlumrosenNisan2007], proof of Propositions 11.5 and
11.6, pp. 271–272): the optimal single-minded social welfare of `toSingleMindedWDP x` equals the
independence number `x.graph.indepNum`. -/
theorem optWelfare_toSingleMindedWDP (x : IndependentSetInstance) :
    (toSingleMindedWDP x).optWelfare = x.graph.indepNum := by
  have hlen : (toSingleMindedWDP x).bids.length = x.graph.distinctVertices.length :=
    length_bids_toSingleMindedWDP x
  let eFin : Fin (toSingleMindedWDP x).bids.length ≃ Fin x.graph.distinctVertices.length :=
    finCongr hlen
  let eVert : Fin (toSingleMindedWDP x).bids.length ≃ {v // v ∈ x.graph.vertices} :=
    eFin.trans x.graph.vertexEquiv
  have hval (i : Fin (toSingleMindedWDP x).bids.length) :
      ((toSingleMindedWDP x).bids.get i).value = 1 := by
    rw [List.get_eq_getElem]
    simp [toSingleMindedWDP]
  have hwelf (W : Finset (Fin (toSingleMindedWDP x).bids.length)) :
      (toSingleMindedWDP x).winnerWelfare W = W.card := by
    rw [SingleMindedWDPInstance.winnerWelfare]
    simp only [hval, Finset.sum_const, smul_eq_mul, mul_one]
  have hvert_eq (i : Fin (toSingleMindedWDP x).bids.length) :
      (eVert i : ℕ) = x.graph.distinctVertices.get (eFin i) := by
    simp only [eVert, Equiv.trans_apply, Graph.vertexEquiv_apply, List.get_eq_getElem,
      List.getD_eq_getElem _ _ (eFin i).isLt]
  refine Nat.le_antisymm ?_ ?_
  · obtain ⟨W, hWcomp, hWeq⟩ :=
      (toSingleMindedWDP x).exists_isCompatible_winnerWelfare_eq_optWelfare
    rw [← hWeq, hwelf W]
    have hmem : (⟨x.graph, W.card⟩ : IndependentSetInstance) ∈ Complexity.IndependentSet := by
      refine ⟨W.map eVert.toEmbedding, ?_, Finset.card_map _⟩
      intro u hu w hw huw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hw
      have hij : i ≠ j := fun h => huw (by subst h; rfl)
      simp only [Equiv.coe_toEmbedding, Graph.induced_adj, hvert_eq]
      exact (disjoint_bundles_toSingleMindedWDP_iff x hij).1 (hWcomp hi hj hij)
    exact Graph.le_indepNum_iff.2 hmem
  · obtain ⟨S, hS_indep, hS_card⟩ := x.graph.indepNum_mem_IndependentSet
    let W : Finset (Fin (toSingleMindedWDP x).bids.length) := S.map eVert.symm.toEmbedding
    have hWcomp : SingleMinded.IsCompatible (toSingleMindedWDP x).toProfile W := by
      intro i hi j hj hij
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hi
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hj
      have huw : u ≠ w := fun h => hij (by subst h; rfl)
      refine (disjoint_bundles_toSingleMindedWDP_iff x hij).2 ?_
      have hadj : ¬ x.graph.toSimpleGraph.Adj u.val w.val := hS_indep hu hw huw
      have hu_eq : x.graph.distinctVertices.get
          ⟨(eVert.symm u).val, by simpa [length_bids_toSingleMindedWDP] using (eVert.symm u).isLt⟩ =
          u.val :=
        (hvert_eq (eVert.symm u)).symm.trans (congrArg Subtype.val (Equiv.apply_symm_apply eVert u))
      have hw_eq : x.graph.distinctVertices.get
          ⟨(eVert.symm w).val, by simpa [length_bids_toSingleMindedWDP] using (eVert.symm w).isLt⟩ =
          w.val :=
        (hvert_eq (eVert.symm w)).symm.trans (congrArg Subtype.val (Equiv.apply_symm_apply eVert w))
      simpa only [Equiv.coe_toEmbedding, hu_eq, hw_eq] using hadj
    have hWcard : W.card = x.graph.indepNum := by
      rw [Finset.card_map, hS_card]
    exact hWcard ▸ (hwelf W ▸ SingleMindedWDPInstance.winnerWelfare_le_optWelfare hWcomp)

/-- Correctness of `toSingleMindedWDP` on the decision problems: `x ∈ IndependentSet` iff
`toSingleMindedWDP x ∈ SingleMindedWDP`. -/
theorem toSingleMindedWDP_mem_iff (x : IndependentSetInstance) :
    toSingleMindedWDP x ∈ SingleMindedWDP ↔ x ∈ Complexity.IndependentSet := by
  rw [SingleMindedWDP, Set.mem_ofPred_eq, target_toSingleMindedWDP, optWelfare_toSingleMindedWDP]
  rcases x with ⟨G, m⟩
  exact Graph.le_indepNum_iff

/-- **Quadratic item-count bound** ([BlumrosenNisan2007], proof of Proposition 11.6, p. 272):
the reduced instance `toSingleMindedWDP x` has `n` bidders (`n = G.distinctVertices.length`) and
at most `n * (n - 1) / 2` distinct items (`2 * m ≤ n * (n - 1)`). -/
theorem two_mul_card_items_toSingleMindedWDP_le (x : IndependentSetInstance) :
    2 * (toSingleMindedWDP x).items.card ≤
      (toSingleMindedWDP x).bids.length * ((toSingleMindedWDP x).bids.length - 1) := by
  set n := x.graph.distinctVertices.length
  have hlen : (toSingleMindedWDP x).bids.length = n := length_bids_toSingleMindedWDP x
  rw [hlen]
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1.val < p.2.val
  have hsub : (toSingleMindedWDP x).items ⊆ pairs.image fun p => Nat.pair p.1.val p.2.val := by
    intro a ha
    obtain ⟨i, -, hai⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨j, hadj, rfl⟩ := (mem_bundle_toSingleMindedWDP_iff x i a).1 (List.mem_toFinset.1 hai)
    have hi : i.val < n := hlen ▸ i.isLt
    have hne : i.val ≠ j.val := by
      intro heq
      have hv : x.graph.distinctVertices.get ⟨i.val, hi⟩ = x.graph.distinctVertices.get j := by
        congr 1; exact Fin.ext heq
      exact x.graph.toSimpleGraph.ne_of_adj hadj hv
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine Finset.mem_image.2 ⟨(⟨i.val, hi⟩, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      simp [edgeItem, min_eq_left hlt.le, max_eq_right hlt.le]
    · refine Finset.mem_image.2 ⟨(j, ⟨i.val, hi⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩, ?_⟩
      simp [edgeItem, min_eq_right hgt.le, max_eq_left hgt.le]
  have hcard_le : (toSingleMindedWDP x).items.card ≤ pairs.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have htwo_pairs : 2 * pairs.card = n * (n - 1) := by
    let revPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2.val < p.1.val
    let diag : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1.val = p.2.val
    have hrev_card : revPairs.card = pairs.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq; exact ⟨(q.2, q.1), Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 hq).2⟩, rfl⟩
    have hdiag_card : diag.card = n := by
      have hdiag_eq : diag = Finset.univ.image fun i : Fin n => (i, i) := by
        ext ⟨a, b⟩
        simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        exact ⟨fun h => ⟨a, rfl, Fin.ext h⟩, fun ⟨_, ha, hb⟩ => by rw [← ha, ← hb]⟩
      rw [hdiag_eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    have hdisj1 : Disjoint pairs revPairs :=
      Finset.disjoint_filter.2 fun _ _ h₁ h₂ => by omega
    have hdisj2 : Disjoint (pairs ∪ revPairs) diag := by
      rw [Finset.disjoint_left]
      intro p hp hd
      have heq := (Finset.mem_filter.1 hd).2
      rcases Finset.mem_union.1 hp with h₁ | h₂
      · have := (Finset.mem_filter.1 h₁).2; omega
      · have := (Finset.mem_filter.1 h₂).2; omega
    have hunion : (pairs ∪ revPairs) ∪ diag = Finset.univ := by
      ext p
      simp only [pairs, revPairs, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      omega
    have htot : pairs.card + revPairs.card + diag.card = n * n := by
      rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hmul : n * n = n * (n - 1) + n := by
      cases n with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  omega

/-- Coarse quadratic item-count bound `m ≤ n ^ 2` matching the `m ≤ n²` display in
[BlumrosenNisan2007], p. 272. -/
theorem card_items_toSingleMindedWDP_le_sq (x : IndependentSetInstance) :
    (toSingleMindedWDP x).items.card ≤ (toSingleMindedWDP x).bids.length ^ 2 := by
  have h := two_mul_card_items_toSingleMindedWDP_le x
  have hsq : (toSingleMindedWDP x).bids.length * ((toSingleMindedWDP x).bids.length - 1) ≤
      (toSingleMindedWDP x).bids.length * (toSingleMindedWDP x).bids.length :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
  rw [sq]
  omega

/-- `IndependentSet.toSingleMindedWDP` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toSingleMindedWDP :
    ComputableInPolyTime toSingleMindedWDP encIndependentSetInstance encSingleMindedWDP := by
  have hedgeItem : ComputableInPolyTime (fun p : ℕ × ℕ => edgeItem p.1 p.2)
      (encPair encUnary encUnary) encNat := by
    unfold edgeItem
    exact unary_to_binary.comp (unary_pair.comp (unary_min.prod unary_max))
  have hidx : ComputableInPolyTime
      (fun x : IndependentSetInstance => x.graph.distinctVertices.zipIdx)
      encIndependentSetInstance (encList (encPair encNat encUnary)) :=
    (zipIdx encNat).comp (Graph.computableInPolyTime_distinctVertices.comp
      (encIndependentSetInstance_graph_polyTime id'))
  let encEntry : ℕ × ℕ ↪ List Bool := encPair encNat encUnary
  let encPar : Graph × List (ℕ × ℕ) ↪ List Bool := encPair encGraph (encList encEntry)
  let encOuter : (Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↪ List Bool := encPair encPar encEntry
  have hadj : ComputableInPolyTime
      (fun y : ((Graph × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        match y with | (((G, _), (v, _)), (w, _)) => G.adjBool v w)
      (encPair encOuter encEntry) encBool := by
    exact Graph.computableInPolyTime_adjBool_comp
      (fst encGraph (encList encEntry) |>.comp (fst encPar encEntry |>.comp (fst _ _)))
      (fst encNat encUnary |>.comp (snd encPar encEntry |>.comp (fst _ _)))
      (fst encNat encUnary |>.comp (snd _ _))
  have hfilt : ComputableInPolyTime
      (fun u : (Graph × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        match u with | ((G, idxs), (v, _)) => idxs.filter fun q => G.adjBool v q.1)
      encOuter (encList encEntry) :=
    filterWith hadj id' (snd encGraph (encList encEntry) |>.comp (fst _ _))
  have hmapItem : ComputableInPolyTime
      (fun y : ((Graph × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        match y with | (((_, _), (_, i)), (_, j)) => edgeItem i j)
      (encPair encOuter encEntry) encNat :=
    hedgeItem.comp
      ((snd encNat encUnary |>.comp (snd encPar encEntry |>.comp (fst _ _))).prod
        (snd encNat encUnary |>.comp (snd _ _)))
  have hbundle : ComputableInPolyTime
      (fun u : (Graph × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        match u with
        | ((G, idxs), (v, i)) =>
          (idxs.filter fun q => G.adjBool v q.1).map fun q => edgeItem i q.2)
      encOuter (encList encNat) :=
    mapWith hmapItem id' hfilt
  have hbid : ComputableInPolyTime
      (fun u : (Graph × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        match u with
        | ((G, idxs), (v, i)) =>
          (⟨(idxs.filter fun q => G.adjBool v q.1).map fun q => edgeItem i q.2, 1⟩ :
            SingleMindedWDP.Bid))
      encOuter SingleMindedWDP.encBid :=
    SingleMindedWDP.encBid_mk_polyTime hbundle (const 1)
  have hbids : ComputableInPolyTime
      (fun x : IndependentSetInstance => (toSingleMindedWDP x).bids)
      encIndependentSetInstance (encList SingleMindedWDP.encBid) :=
    mapWith hbid ((encIndependentSetInstance_graph_polyTime id').prod hidx) hidx
  exact encSingleMindedWDP_mk_polyTime hbids (encIndependentSetInstance_m_polyTime id')

end IndependentSet

/-! ## 4. Proposition 11.5 (NP-completeness) and Proposition 11.6 step (gap NP-hardness) -/

/-- `IndependentSet` reduces to `SingleMindedWDP` in polynomial time via
`IndependentSet.toSingleMindedWDP` ([BlumrosenNisan2007], Proposition 11.5, p. 271). -/
theorem polyTimeReducible_IndependentSet_SingleMindedWDP :
    PolyTimeReducible encIndependentSetInstance encSingleMindedWDP
      Complexity.IndependentSet SingleMindedWDP :=
  ⟨IndependentSet.toSingleMindedWDP, IndependentSet.computableInPolyTime_toSingleMindedWDP,
    fun x => (IndependentSet.toSingleMindedWDP_mem_iff x).symm⟩

/-- `SingleMindedWDP` is `NP`-hard ([BlumrosenNisan2007], Proposition 11.5, p. 271). -/
theorem SingleMindedWDP_npHard : NPHard encSingleMindedWDP SingleMindedWDP :=
  IndependentSet_npHard.trans polyTimeReducible_IndependentSet_SingleMindedWDP

/-- **Proposition 11.5** ([BlumrosenNisan2007], §11.2.1, p. 271): the decision problem of whether
single-minded bidders admit a compatible allocation of total social welfare at least `k` is
**NP-complete**. -/
theorem SingleMindedWDP_npComplete : NPComplete encSingleMindedWDP SingleMindedWDP :=
  ⟨SingleMindedWDP.mem_NP, SingleMindedWDP_npHard⟩

/-- **Gap-preserving polynomial-time reduction** from `GapIndependentSet s` to
`GapSingleMindedWDP s` (a reduction step toward [BlumrosenNisan2007], Proposition 11.6, p. 272):
since `optWelfare (toSingleMindedWDP x) = x.graph.indepNum` and `target = x.m`, every gap `s`
transfers verbatim (with `2 * m ≤ n * (n - 1) ≤ n ^ 2`). -/
theorem polyTimeReducible_GapIndependentSet_GapSingleMindedWDP (s : ℝ) :
    PromiseProblem.PolyTimeReducible encIndependentSetInstance encSingleMindedWDP
      (GapIndependentSet s) (GapSingleMindedWDP s) := by
  refine ⟨IndependentSet.toSingleMindedWDP, IndependentSet.computableInPolyTime_toSingleMindedWDP,
    fun x hx => ?_, fun x hx => ?_⟩
  · simpa only [GapSingleMindedWDP, GapIndependentSet, PromiseProblem.mem_yes_gapMax,
      IndependentSet.optWelfare_toSingleMindedWDP, IndependentSet.target_toSingleMindedWDP]
      using hx
  · simpa only [GapSingleMindedWDP, GapIndependentSet, PromiseProblem.mem_no_gapMax,
      IndependentSet.optWelfare_toSingleMindedWDP, IndependentSet.target_toSingleMindedWDP]
      using hx

/-- **Constant-factor inapproximability step toward Proposition 11.6** (after [BlumrosenNisan2007],
§11.2.1, p. 272, via `Cslib.Complexity.GapIndependentSet_npHard`): for every fixed constant
`0 < s < 1`, distinguishing single-minded WDP instances with `optWelfare ≥ k` from instances with
`optWelfare ≤ s * k` is NP-hard. (The stronger size-dependent `m^(1 / 2 - ε)` bound of
Proposition 11.6 depends on the open `n^(1 - ε)` Independent Set PCP gap tracked under #4772, #4711,
and #7789.) -/
theorem GapSingleMindedWDP_npHard {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    PromiseProblem.NPHard encSingleMindedWDP (GapSingleMindedWDP s) :=
  (GapIndependentSet_npHard hs0 hs1).trans
    (polyTimeReducible_GapIndependentSet_GapSingleMindedWDP s)

/-- Unless `P = NP`, for every fixed constant `0 < s < 1`, no polynomial-time algorithm separates
`GapSingleMindedWDP s`. -/
theorem GapSingleMindedWDP_notMem_PromiseP {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {β : Type}
    {enc : β ↪ List Bool} (h : P enc ≠ NP enc) :
    GapSingleMindedWDP s ∉ PromiseP encSingleMindedWDP :=
  (GapSingleMindedWDP_npHard hs0 hs1).notMem_PromiseP h

end Cslib.GameTheory.CombinatorialAuction
