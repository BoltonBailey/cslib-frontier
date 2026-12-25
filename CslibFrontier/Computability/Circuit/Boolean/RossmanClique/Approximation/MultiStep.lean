/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation.LayerExpect
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation.State
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation.ShrinkBatch
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# Unified one-layer DNF bounds and `d`-layer inductive error accumulation

This module completes the bottom-up constant-depth `SignedPairDNF` circuit approximation engine
for Rossman's `k`-clique lower bound [Rossman2008] by:

1. Bounding truncation and high-potential node events of `diffExpand`, `approxAndRaw`, and
   `restrictRawSigned` uniformly for both unplanted (`bernProb`) and planted
   (`bernExpect ∘ cUProb`) distributions via a subadditive `EventMeasure` abstraction.
2. Defining the combined unplanted and planted error predicates `BadUnplanted` and `BadPlanted`.
3. Proving the unified one-layer error decomposition (`oneStep_layerErr_le`) and `m`-layer
   inductive error accumulation (`multiStep_unplanted_le`, `multiStep_planted_le`) over
   `layerExpect (stepApproxState prog P)`.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.BadUnplanted`: combined unplanted failure event
  (`allGood = false` or failure of `AllAgree` on `E_X = ∅`).
* `Cslib.Circuits.Boolean.RossmanClique.BadPlanted`: combined planted failure event
  (`allGood = false`, failure of `AllAgree`, or failure of `AllSmall` on `cliqueEdges X`).

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.multiStep_unplanted_le`: accumulates per-layer unplanted
  error `δ_layer / 3` across `m` nested vertex-subsampling layers.
* `Cslib.Circuits.Boolean.RossmanClique.multiStep_planted_le`: accumulates planted-weighted error
  across `m` nested vertex-subsampling layers, tracking both the vertex-weight factor
  `(P.q ^ P.k) ^ m * U.card.choose P.k` and the ambient shrinkage term
  `(P.q ^ P.k) ^ P.d * n.choose P.k`.

## Implementation notes

* `EventMeasure` abstracts the four subadditivity laws shared by the unplanted measure
  `unpMeas` (`bernProb` at `E_X = ∅`) and the planted measure `plMeas` (`bernExpect ∘ cUProb`,
  a private classical-decidability wrapper around `sliceProb` at `E_X = cliqueEdges X`), allowing
  `oneStep_rawDNF_le`, `oneStep_rawBadEval_le`, and `oneStep_restrBad_le` to be proved once and
  specialized cleanly.
* `oneStep_layerErr_le` and `multiStep_layerErr_le` likewise unify the unplanted (`scale = 1`,
  `W _ = 1`) and planted (`scale = P.q ^ P.k`, `W U = U.card.choose P.k`) inductions.
* `RestrGateNodeBounds` (private `Prop`-valued `structure`) and `BranchDNFBounds` (from
  `Approximation.ShrinkBatch`) replace multi-conjunct tuple return types, keeping all proofs
  free of positional projection chains.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset Cslib.Circuits
  Cslib.Circuits.Boolean

variable {n : ℕ}

/-! ### Section 1: Gate-level DNF node and weight bounds -/

section GateDNFBounds

variable {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)

/-- Raw width `rRaw s r` dominates `(s + 1) * r` whenever `1 ≤ s`. -/
private theorem succ_mul_le_rRaw {s r : ℕ} (hs : 1 ≤ s) : (s + 1) * r ≤ rRaw s r :=
  ((Nat.le_add_right _ r).trans (Nat.le_mul_of_pos_left _ hs)).trans (Nat.le_add_left _ _)

/-- Shared node-size, support, truncation-inclusion, and weight bounds for `diffExpand` of a gate
at depth `≤ st.level`. -/
private theorem diffGate_bounds {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    (j : Fin g) (hjd : prog.depthsWith Unbounded.andOrCost j ≤ st.level) :
    BranchDNFBounds (cliqueEdges U) P.p (P.rRawAt st.level)
      (P.γ * ((2 : ℝ) ^ P.rPosAt st.level * P.γ) ^ P.s)
      (P.γ * (1 + (2 : ℝ) ^ P.rPosAt st.level * P.γ) ^ P.s)
      (diffExpand P.s (st.wireApprox (.gate j)).body.dom (st.wireApprox (.gate j)).body ∅).trunc
      (diffExpand P.s (st.wireApprox (.gate j)).body.dom
        (st.wireApprox (.gate j)).body ∅).nodes := by
  set r := widthAt P.s st.level
  set F := (st.wireApprox (.gate j)).body
  obtain ⟨hdom_wf, hdom_sp, hneg_wf⟩ := hval.wellFormed hgood (.gate j) hjd
  have hF_sp := And.intro hdom_sp (And.intro (fun A hA => (hdom_wf A hA).2.1)
    fun A hA => And.intro (hneg_wf A hA).2.1 fun C hC => ((hneg_wf A hA).1 C hC).2.1)
  have hadd : r + P.s * r = (P.s + 1) * r := by ring
  have hdom := weightSum_le_of_isSpread (fun A hA => (hdom_wf A hA).1) hdom_sp
  have hnodes : ∀ x ∈ (diffExpand P.s F.dom F ∅).nodes,
      x.card ≤ P.rRawAt st.level ∧ x ⊆ cliqueEdges U := fun x hx =>
    let ⟨_, hc, hs⟩ := diffExpand_nodes_props (V := cliqueEdges U) (r₀ := r) (r := r)
      (fun B hB => ⟨(hdom_wf B hB).2.1, (hdom_wf B hB).2.2⟩)
      ⟨fun A hA => ⟨(hdom_wf A hA).2.1, (hdom_wf A hA).2.2⟩,
       fun A hA C hC => ⟨((hneg_wf A hA).1 C hC).2.1, ((hneg_wf A hA).1 C hC).2.2⟩⟩ x hx
    ⟨hc.trans (hadd.trans_le (succ_mul_le_rRaw hP.hs)), hs⟩
  have := hP.hγ0
  exact ⟨fun x hx => (hnodes x hx).1, fun x hx => (hnodes x hx).2,
    fun _ hx => diffExpand_trunc_subset_nodes P.s _ _ ∅ hx,
    (hadd ▸ diffExpand_trunc_weight_le (s := P.s) (r₀ := r) (r := r) hP.hp0 hP.hγ0 hF_sp.2.1
      hF_sp).trans (mul_le_mul_of_nonneg_right hdom (by positivity)),
    (hadd ▸ diffExpand_nodes_weight_le (s := P.s) (r₀ := r) (r := r) hP.hp0 hP.hγ0 hF_sp.2.1
      hF_sp).trans (mul_le_mul_of_nonneg_right hdom (by positivity))⟩

/-- Width and support bounds for the three restriction DNFs of a non-`.not` gate. -/
private structure RestrGateNodeBounds (U' : Finset (Fin n)) (G_step : Finset (Edge n))
    (s rNext : ℕ) (F : PairDNF n) : Prop where
  fiber_card_le : ∀ y ∈ restrictFiberNodes U' G_step s F, y.card ≤ rNext
  fiber_subset : ∀ y ∈ restrictFiberNodes U' G_step s F, y ⊆ cliqueEdges U'
  zero_card_le : ∀ y ∈ (posBranch s (restrictZeroList U' G_step F)).nodes, y.card ≤ rNext
  zero_subset : ∀ y ∈ (posBranch s (restrictZeroList U' G_step F)).nodes, y ⊆ cliqueEdges U'
  diff_card_le : ∀ y ∈ (diffExpand s (restrictDZero U' G_step s F)
    (restrictPosPair U' G_step s F) ∅).nodes, y.card ≤ rNext
  diff_subset : ∀ y ∈ (diffExpand s (restrictDZero U' G_step s F)
    (restrictPosPair U' G_step s F) ∅).nodes, y ⊆ cliqueEdges U'

/-- Shared node-size and support bounds for the three restriction DNFs of a non-`.not` gate. -/
private theorem restrGate_nodes_bounds {P : ApproxParams} (hP : ParamsStepOK n P)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (k : Fin g) (hkd : prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1)
    (hne : (prog.lines k).op ≠ .not) :
    RestrGateNodeBounds U' G_step P.s (widthAt P.s (st.level + 1))
      (rawGateAt prog P U st k).body := by
  set rOut := P.rRawAt st.level
  set rNext := widthAt P.s (st.level + 1)
  set F := (rawGateAt prog P U st k).body
  obtain ⟨hdom_raw, _, hneg_raw⟩ := rawGateAt_wellFormed prog hP hval hlt hgood k hkd hne
  have hlist_props : ∀ {S : Finset (Finset (Edge n))}, (∀ A₀ ∈ S, A₀ ∈ F.dom) →
      ∀ D ∈ S.toList.map (fun A₀ => restrictPosDNF U' G_step (F.neg A₀)),
        ∀ C ∈ D, C.card ≤ rOut ∧ C ⊆ cliqueEdges U' := fun hS _ hD _ hC =>
    let ⟨A₀, hA₀, hDeq⟩ := List.mem_map.mp hD
    let ⟨B₀, hB₀, hCeq⟩ := mem_image.mp (hDeq ▸ hC)
    hCeq ▸ ⟨(card_le_card inter_subset_left).trans
      (((hneg_raw A₀ (hS A₀ (mem_toList.mp hA₀))).1 B₀ (mem_filter.mp hB₀).1).2.1),
      inter_subset_right⟩
  have hfib_props := fun A' => hlist_props (S := (restrictSurv U' G_step F).filter
    (· ∩ cliqueEdges U' = A')) fun _ hA => (mem_filter.mp (mem_filter.mp hA).1).1
  have hzero_props := hlist_props (S := restrictZeroA U' G_step F)
    fun _ hA => (mem_filter.mp (mem_filter.mp hA).1).1
  have hdom_card : ∀ A' ∈ restrictPosDom U' G_step F, A'.card ≤ rOut ∧ A' ⊆ cliqueEdges U' :=
    fun _ hA' => let ⟨A, hA, h⟩ := mem_image.mp hA'
      h ▸ ⟨(card_le_card inter_subset_left).trans
        (hdom_raw A (mem_filter.mp (mem_filter.mp hA).1).1).1, inter_subset_right⟩
  have hfib : ∀ y ∈ restrictFiberNodes U' G_step P.s F, y.card ≤ rNext ∧ y ⊆ cliqueEdges U' :=
    fun _ hy =>
      let ⟨A', hA', hyA⟩ := mem_biUnion.mp hy
      let ⟨B, hB0, h⟩ := mem_image.mp hyA
      let hp := posBranch_nodes_props (V := cliqueEdges U') (r := rOut) (hfib_props A') B hB0
      h ▸ ⟨(card_union_le A' B).trans ((Nat.add_le_add (hdom_card A' hA').1 hp.1).trans
        ((Nat.add_le_add_right (Nat.le_mul_of_pos_left rOut hP.hs) _).trans
          (by
            dsimp only [rNext, widthAt, rOut, ApproxParams.rRawAt]
            nlinarith [hP.hs]))), union_subset (hdom_card A' hA').2 hp.2⟩
  have hzero (y) (hy : y ∈ (posBranch P.s (restrictZeroList U' G_step F)).nodes) :=
    posBranch_nodes_props (V := cliqueEdges U') (r := rOut) hzero_props y hy
  have hdiff (y) (hy : y ∈ (diffExpand P.s (restrictDZero U' G_step P.s F)
      (restrictPosPair U' G_step P.s F) ∅).nodes) :=
    diffExpand_nodes_props (V := cliqueEdges U') (r₀ := P.s * rOut) (r := P.s * rOut)
      (fun B hB0 => posBranch_nodes_props (V := cliqueEdges U') (r := rOut) hzero_props B
        (posBranch_accept_subset_nodes P.s _ hB0))
      ⟨fun A' hA' => ⟨(hdom_card A' hA').1.trans (Nat.le_mul_of_pos_left rOut hP.hs),
          (hdom_card A' hA').2⟩,
       fun A' _ C hC => posBranch_nodes_props (V := cliqueEdges U') (r := rOut) (hfib_props A') C
          (posBranch_accept_subset_nodes P.s _ hC)⟩ y hy
  exact ⟨fun y hy => (hfib y hy).1, fun y hy => (hfib y hy).2,
    fun y hy => (hzero y hy).1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos P.s)),
    fun y hy => (hzero y hy).2,
    fun y hy => (hdiff y hy).2.1.trans_eq (by
      dsimp only [rNext, widthAt]
      ring),
    fun y hy => (hdiff y hy).2.2⟩

end GateDNFBounds

/-! ### Section 2: Subadditive `EventMeasure` and unified one-layer DNF bounds -/

section EventMeasures

/-- Subadditive measure on graph/clique events `(G, E_X) ↦ Prop` unifying unplanted (`bernProb`)
and planted (`bernExpect ∘ cUProb`) one-layer error bounds. -/
private structure EventMeasure (n : ℕ) where
  eval : (Finset (Edge n) → Finset (Edge n) → Prop) → ℝ
  mono : ∀ {P Q}, (∀ G E_X, P G E_X → Q G E_X) → eval P ≤ eval Q
  or_le : ∀ P Q, eval (fun G E_X => P G E_X ∨ Q G E_X) ≤ eval P + eval Q
  exists_le : ∀ {ι : Type} (I : Finset ι) (P : ι → Finset (Edge n) → Finset (Edge n) → Prop),
    eval (fun G E_X => ∃ i ∈ I, P i G E_X) ≤ ∑ i ∈ I, eval (P i)
  eq_zero : ∀ {P}, (∀ G E_X, ¬P G E_X) → eval P = 0

private theorem EventMeasure.or3_le (μ : EventMeasure n)
    (P Q R : Finset (Edge n) → Finset (Edge n) → Prop) :
    μ.eval (fun G E_X => P G E_X ∨ Q G E_X ∨ R G E_X) ≤ μ.eval P + μ.eval Q + μ.eval R :=
  ((μ.or_le P fun G E_X => Q G E_X ∨ R G E_X).trans (add_le_add le_rfl (μ.or_le Q R))).trans_eq
    (add_assoc ..).symm

private theorem EventMeasure.or_guard_left_le (μ : EventMeasure n) (c : Prop)
    (P Q : Finset (Edge n) → Finset (Edge n) → Prop) :
    μ.eval (fun G E_X => (c ∧ P G E_X) ∨ Q G E_X) ≤ μ.eval P + μ.eval Q :=
  (μ.mono fun _ _ h => h.imp And.right id).trans (μ.or_le P Q)

private theorem EventMeasure.or3_guard_mid_le (μ : EventMeasure n) (c : Prop)
    (P Q R : Finset (Edge n) → Finset (Edge n) → Prop) :
    μ.eval (fun G E_X => P G E_X ∨ (c ∧ Q G E_X) ∨ R G E_X) ≤ μ.eval P + μ.eval Q + μ.eval R :=
  (μ.mono fun _ _ h => h.imp id (fun h' => h'.imp And.right id)).trans (μ.or3_le P Q R)

private theorem EventMeasure.exists_andOr_guarded_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g) (μ : EventMeasure n)
    {c : Fin g → Prop} {Q : Fin g → Finset (Edge n) → Finset (Edge n) → Prop}
    {B : ℝ} (hB0 : 0 ≤ B) (hbound : ∀ k, c k → (prog.lines k).op ≠ .not → μ.eval (Q k) ≤ B) :
    μ.eval (fun G E_X => ∃ k : Fin g, c k ∧ (prog.lines k).op ≠ .not ∧ Q k G E_X) ≤
      (prog.cost Unbounded.andOrCost : ℝ) * B := by
  classical
  let I : Finset (Fin g) := univ.filter fun k => (prog.lines k).op ≠ .not
  refine ((μ.mono (Q := fun G E_X => ∃ k ∈ I, c k ∧ Q k G E_X) fun _ _ ⟨k, hc, hne, hq⟩ =>
      ⟨k, mem_filter.mpr ⟨mem_univ k, hne⟩, hc, hq⟩).trans
    (μ.exists_le I fun k G E_X => c k ∧ Q k G E_X)).trans
    ((sum_le_sum fun k hk => if hc : c k then
      (μ.mono fun _ _ h => h.2).trans (hbound k hc (mem_filter.mp hk).2)
    else (μ.eq_zero fun _ _ h => hc h.1).trans_le hB0).trans_eq <| by
      rw [sum_const, nsmul_eq_mul, Unbounded.cost_andOrCost_eq_card])

private noncomputable def unpMeas (U : Finset (Fin n)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    EventMeasure n where
  eval Q := bernProb (cliqueEdges U) p (fun G => Q G ∅)
  mono h := bernProb_mono hp0 hp1 fun G _ hG => h G ∅ hG
  or_le P Q := bernProb_or_le (cliqueEdges U) hp0 hp1 (fun G => P G ∅) (fun G => Q G ∅)
  exists_le I Q := bernProb_exists_le I (cliqueEdges U) hp0 hp1 (fun i G => Q i G ∅)
  eq_zero h := by
    unfold bernProb
    rw [bernExpect_congr (g := fun _ => 0) fun G _ => by simp [h G ∅], bernExpect_const]

/-- Classical-decidability wrapper around `sliceProb` avoiding `DecidablePred` diamond overhead. -/
private noncomputable def cUProb (U : Finset (Fin n)) (k : ℕ) (P : Finset (Fin n) → Prop) : ℝ :=
  @sliceProb (Fin n) U k P (fun X => Classical.propDecidable (P X))

private theorem cUProb_eq_sliceProb (U : Finset (Fin n)) (k : ℕ)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    cUProb U k P = sliceProb U k P := by
  unfold cUProb sliceProb
  congr 3
  ext X
  simp

private theorem cUProb_mul_choose_eq (U : Finset (Fin n)) (k : ℕ) (P : Finset (Fin n) → Prop)
    [DecidablePred P] :
    (U.card.choose k : ℝ) * cUProb U k P =
      ∑ X ∈ U.powersetCard k, if P X then (1 : ℝ) else 0 := by
  by_cases hch : U.card.choose k = 0
  · simp [hch, card_eq_zero.mp (card_powersetCard k U ▸ hch)]
  · rw [cUProb_eq_sliceProb, sliceProb, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hch),
      card_filter, Nat.cast_sum]
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp

open scoped Classical in
private noncomputable def plMeas (U : Finset (Fin n)) (k : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : EventMeasure n where
  eval Q := bernExpect (cliqueEdges U) p (fun G => cUProb U k (fun X => Q G (cliqueEdges X)))
  mono h := bernExpect_le_bernExpect hp0 hp1 fun G _ => by
    rw [cUProb_eq_sliceProb, cUProb_eq_sliceProb]
    exact sliceProb_mono U k fun X _ hX => h G _ hX
  or_le P Q := by
    rw [← bernExpect_add]
    refine bernExpect_le_bernExpect hp0 hp1 fun G _ => ?_
    rw [cUProb_eq_sliceProb, cUProb_eq_sliceProb, cUProb_eq_sliceProb]
    exact sliceProb_or_le U k _ _
  exists_le I Q := by
    rw [← bernExpect_sum]
    refine bernExpect_le_bernExpect hp0 hp1 fun G _ => ?_
    rw [cUProb_eq_sliceProb, sum_congr rfl fun _ _ => cUProb_eq_sliceProb U k _]
    exact sliceProb_exists_le I U k _
  eq_zero h := by
    rw [bernExpect_congr (g := fun _ => 0) fun G _ => by
      rw [cUProb_eq_sliceProb, sliceProb, filter_eq_empty_iff.mpr fun X _ => h G _, card_empty,
        Nat.cast_zero, zero_div], bernExpect_const]

private def dnfEvalEv (D : PosDNF n) (G E_X : Finset (Edge n)) : Prop :=
  D.eval (G ∪ E_X)

private def dnfHighPotEv (k : ℕ) (D : PosDNF n) (G E_X : Finset (Edge n)) : Prop :=
  ∃ y ∈ D, y ⊆ G ∪ E_X ∧ ((k : ℝ) + 1) / 4 ≤ potential k (y ∩ E_X)

/-- Helper: `1 ≤ 2 ^ R * (2 * k) ^ k * n ^ (β * k)` for `n ≥ 1` and `β ≥ 0`. -/
private theorem one_le_plantFactor {n k R : ℕ} {β : ℝ} (hn : 1 ≤ n) (hβ : 0 ≤ β) :
    (1 : ℝ) ≤ (2 : ℝ) ^ R * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ (β * (k : ℝ)) := by
  refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    ?_) (Real.one_le_rpow (Nat.one_le_cast.mpr hn) (mul_nonneg hβ (Nat.cast_nonneg k)))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * k))

open scoped Classical in
private theorem unpMeas_eval_le {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} (R : ℕ) {D : PosDNF n}
    (hsub : ∀ F ∈ D, F ⊆ cliqueEdges U) :
    (unpMeas U hP.hp0 hP.hp1).eval (dnfEvalEv D) ≤
      ((2 : ℝ) ^ R * (2 * (P.k : ℝ)) ^ P.k *
        (n : ℝ) ^ (((P.d + 1 : ℕ) : ℝ) * P.βStep * (P.k : ℝ))) * weightSum P.p D :=
  ((by simpa only [unpMeas, dnfEvalEv, union_empty] using
      bernProb_posDNF_eval_le hP.hp0 hP.hp1 hsub : _ ≤ weightSum P.p D)).trans
    (le_mul_of_one_le_left (sum_nonneg fun _ _ => pow_nonneg hP.hp0 _)
      (one_le_plantFactor hP.one_le_n (mul_nonneg (Nat.cast_nonneg _) hP.hβ0)))

private theorem plMeas_dnf_le {g : ℕ} {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n g P δ_layer) {U : Finset (Fin n)} {ℓ R : ℕ}
    (hℓ : ℓ ≤ P.d) (hkU : P.k ≤ U.card) (hsz : sizeThresh n P.βStep ℓ ≤ (U.card : ℝ))
    (useHP : Bool) {D : PosDNF n}
    (hcard : ∀ F ∈ D, F.card ≤ R) (hsub : ∀ F ∈ D, F ⊆ cliqueEdges U) :
    (plMeas U P.k hB.hp0 hB.hp1).eval (cond useHP (dnfHighPotEv P.k D) (dnfEvalEv D)) ≤
      ((2 : ℝ) ^ R * (2 * (P.k : ℝ)) ^ P.k *
        (n : ℝ) ^ (cond useHP (((P.d + 1 : ℕ) : ℝ) * P.βStep * (P.k : ℝ) - ((P.k : ℝ) + 1) / 4)
          (((P.d + 1 : ℕ) : ℝ) * P.βStep * (P.k : ℝ)))) * weightSum P.p D := by
  have hβ0 : 0 ≤ ((P.d + 1 : ℕ) : ℝ) * P.βStep := mul_nonneg (Nat.cast_nonneg _) hB.hβ0
  have hU_ge := (half_rpow_le_sizeThresh hB.one_le_n hB.hβ0 hℓ hB.hsize_beta).trans hsz
  cases useHP <;> dsimp only [plMeas, cond, dnfEvalEv, dnfHighPotEv] <;>
    rw [bernExpect_congr fun _ _ => cUProb_eq_sliceProb .., hB.hp_eq]
  · exact bernExpect_plant_posDNF_eval_le hB.one_le_n hB.two_le_k hβ0 hkU hU_ge
      fun F hF => ⟨hcard F hF, hsub F hF⟩
  · exact bernExpect_plant_highPotential_le hB.one_le_n hB.two_le_k hβ0 hkU hU_ge
      fun F hF => ⟨hcard F hF, hsub F hF⟩

end EventMeasures

section OneStepBounds

variable {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)

/-- Unified one-layer DNF bound for `RawBadEval` (`useNodes = false`) and `RawBadSmall`
(`useNodes = true`) under any subadditive event measure `μ` with linear weight factor `C`. -/
private theorem oneStep_rawDNF_le {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    (μ : EventMeasure n) (ev : PosDNF n → Finset (Edge n) → Finset (Edge n) → Prop)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ {D : PosDNF n},
      (∀ F ∈ D, F.card ≤ P.rRawAt st.level) → (∀ F ∈ D, F ⊆ cliqueEdges U) →
      μ.eval (ev D) ≤ C * weightSum P.p D)
    (useNodes : Bool) :
    μ.eval (fun G E_X =>
      (∃ j : Fin g, prog.depthsWith Unbounded.andOrCost j ≤ st.level ∧
        (prog.lines j).op ≠ .not ∧
        (st.wireApprox (.gate j)).body.hasNeg = true ∧
        ev (cond useNodes
          (diffExpand P.s (st.wireApprox (.gate j)).body.dom
            (st.wireApprox (.gate j)).body ∅).nodes
          (diffExpand P.s (st.wireApprox (.gate j)).body.dom
            (st.wireApprox (.gate j)).body ∅).trunc) G E_X) ∨
      (∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 ∧
        (prog.lines k).op ≠ .not ∧
        ((andRawPosList (gateChildren prog st.wireApprox k) ≠ [] ∧
          ev (cond useNodes
            (posBranch P.s (andRawPosList (gateChildren prog st.wireApprox k))).nodes
            (posBranch P.s (andRawPosList (gateChildren prog st.wireApprox k))).trunc) G E_X) ∨
        ev (cond useNodes
          (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
            (gateChildren prog st.wireApprox k)).nodes
          (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
            (gateChildren prog st.wireApprox k)).trunc) G E_X))) ≤
      (prog.cost Unbounded.andOrCost : ℝ) *
        (C * cond useNodes (P.rawNodesWeight st.level) (P.rawTruncWeight st.level)) := by
  set r := widthAt P.s st.level
  set rPos := P.rPosAt st.level
  set M := P.cleanBound st.level
  set D0W := P.d0Weight st.level
  set W := P.cleanStepWeight st.level
  have := hP.hγ0
  have := hP.hτ0
  have : 0 ≤ M := cleanSpreadBound_nonneg rPos (by linarith [P.thresh_nonneg hP.hL1 0])
  have hbd : ∀ {R' wT wN tr nd}, R' ≤ P.rRawAt st.level →
      BranchDNFBounds (cliqueEdges U) P.p R' wT wN tr nd →
      μ.eval (ev (cond useNodes nd tr)) ≤ C * cond useNodes wN wT := fun hR' hb => by
    cases useNodes
    · exact (hC (fun x hx => (hb.card_le x (hb.trunc_subset_nodes x hx)).trans hR')
        (fun x hx => hb.subset x (hb.trunc_subset_nodes x hx))).trans
        (mul_le_mul_of_nonneg_left hb.trunc_weight_le hC0)
    · exact (hC (fun x hx => (hb.card_le x hx).trans hR') hb.subset).trans
        (mul_le_mul_of_nonneg_left hb.nodes_weight_le hC0)
  refine (μ.or_le _ _).trans <| (add_le_add
    (μ.exists_andOr_guarded_le prog
      (B := C * cond useNodes (P.γ * (1 + (2 : ℝ) ^ rPos * P.γ) ^ P.s)
        (P.γ * ((2 : ℝ) ^ rPos * P.γ) ^ P.s))
      (by cases useNodes <;> dsimp only [cond] <;> positivity) fun j hjd _ =>
        (μ.mono fun _ _ h => h.2).trans (hbd le_rfl (diffGate_bounds prog hP hval hgood j hjd)))
    (μ.exists_andOr_guarded_le prog
      (B := C * cond useNodes
        ((1 + (2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * ((1 + M) * (1 + W) ^ P.s))
        (((2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * W ^ P.s))
      (by cases useNodes <;> dsimp only [cond, D0W, W] <;> positivity) fun k hke hne =>
        let hch := gateChildren_wellFormed prog hval hgood hke hne
        (μ.or_guard_left_le (andRawPosList (gateChildren prog st.wireApprox k) ≠ []) _ _).trans
          ((add_le_add
              (hbd (Nat.le_add_right _ _) (posBranch_andRawPosList_bounds hP.hp0 hP.hγ0 hch))
              (hbd le_rfl (approxAndRawOut_bounds hP hch))).trans_eq
            (by cases useNodes <;> dsimp only [cond] <;> ring)))).trans_eq <| by
    cases useNodes <;> dsimp only [ApproxParams.rawNodesWeight, ApproxParams.rawTruncWeight, cond,
      r, rPos, M, D0W, W] <;> ring

/-- Unified one-layer bound for `RawBadEval` combining `oneStep_rawDNF_le` with a per-gate batch
failure bound under any subadditive event measure `μ`. -/
private theorem oneStep_rawBadEval_le {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    (μ : EventMeasure n) {C B_batch : ℝ} (hC0 : 0 ≤ C) (hB0 : 0 ≤ B_batch)
    (hC : ∀ {D : PosDNF n},
      (∀ F ∈ D, F.card ≤ P.rRawAt st.level) → (∀ F ∈ D, F ⊆ cliqueEdges U) →
      μ.eval (dnfEvalEv D) ≤ C * weightSum P.p D)
    (hbatch : ∀ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 →
      (prog.lines k).op ≠ .not →
      μ.eval (fun G E_X =>
        ∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
          (gateChildren prog st.wireApprox k)).nodes,
          ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ (P.rPosAt st.level) P.thresh
            (andRawItems P.s (gateChildren prog st.wireApprox k)) x).batches,
            ¬b.GoodOn G E_X) ≤ B_batch) :
    μ.eval (RawBadEval prog P U st) ≤
      (prog.cost Unbounded.andOrCost : ℝ) * (C * P.rawTruncWeight st.level) +
        (prog.cost Unbounded.andOrCost : ℝ) * B_batch :=
  ((μ.mono fun _ _ h => match h with
      | Or.inl h1 => Or.inl (Or.inl h1)
      | Or.inr ⟨k, hke, hne, Or.inl h2⟩ => Or.inl (Or.inr ⟨k, hke, hne, Or.inl h2⟩)
      | Or.inr ⟨k, hke, hne, Or.inr (Or.inl h3)⟩ => Or.inl (Or.inr ⟨k, hke, hne, Or.inr h3⟩)
      | Or.inr ⟨k, hke, hne, Or.inr (Or.inr h4)⟩ => Or.inr ⟨k, hke, hne, h4⟩).trans
    (μ.or_le _ _)).trans (add_le_add (oneStep_rawDNF_le prog hP hval hgood μ dnfEvalEv hC0 hC false)
      (μ.exists_andOr_guarded_le prog hB0 hbatch))

/-- Unified one-layer bound for `RestrBadEval` (`useNodes = false`) and `RestrBadSmall`
(`useNodes = true`) under any subadditive event measure `μ` with linear weight factor `C`. -/
private theorem oneStep_restrBad_le {P : ApproxParams} (hP : ParamsStepOK n P)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (hstep : StepGood prog P U U' G_step st)
    (μ : EventMeasure n) (ev : PosDNF n → Finset (Edge n) → Finset (Edge n) → Prop)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ {D : PosDNF n},
      (∀ F ∈ D, F.card ≤ widthAt P.s (st.level + 1)) → (∀ F ∈ D, F ⊆ cliqueEdges U') →
      μ.eval (ev D) ≤ C * weightSum P.p D)
    (useNodes : Bool) :
    μ.eval (fun G_in E_X => ∃ k : Fin g,
      prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧ (prog.lines k).op ≠ .not ∧
      (ev (cond useNodes (restrictFiberNodes U' G_step P.s (rawGateAt prog P U st k).body)
          (restrictFiberTrunc U' G_step P.s (rawGateAt prog P U st k).body)) G_in E_X ∨
        (restrictZeroA U' G_step (rawGateAt prog P U st k).body ≠ ∅ ∧
          ev (cond useNodes
            (posBranch P.s (restrictZeroList U' G_step (rawGateAt prog P U st k).body)).nodes
            (posBranch P.s (restrictZeroList U' G_step (rawGateAt prog P U st k).body)).trunc)
            G_in E_X) ∨
        (restrictZeroA U' G_step (rawGateAt prog P U st k).body ≠ ∅ ∧
          ev (cond useNodes
            (diffExpand P.s (restrictDZero U' G_step P.s (rawGateAt prog P U st k).body)
              (restrictPosPair U' G_step P.s (rawGateAt prog P U st k).body) ∅).nodes
            (diffExpand P.s (restrictDZero U' G_step P.s (rawGateAt prog P U st k).body)
              (restrictPosPair U' G_step P.s (rawGateAt prog P U st k).body) ∅).trunc)
            G_in E_X))) ≤
      (prog.cost Unbounded.andOrCost : ℝ) * (C * cond useNodes
        (P.restrNodesWeight st.level) (P.restrTruncWeight st.level)) := by
  have hγsh0 := hP.hγsh0
  refine μ.exists_andOr_guarded_le prog
    (by cases useNodes <;> dsimp only [ApproxParams.restrNodesWeight, ApproxParams.restrTruncWeight,
      cond] <;> positivity) fun k hkd hne => ?_
  set F := (rawGateAt prog P U st k).body
  obtain ⟨⟨hfib_t, hfib_n, hzero_t, hzero_n⟩, hdiff_w⟩ := restrictRawPairDNF_weights_le hP.hp0
    hγsh0.le hP.hs (hP.hγ_sh_sm st.level hlt)
    (rawGateAt_wellFormed prog hP hval hlt hgood k hkd hne) (hstep.shrinkGood k hkd hne)
  have hgp := restrGate_nodes_bounds (U' := U') (G_step := G_step) prog hP hval hlt hgood k hkd hne
  have hbd : ∀ {wT wN tr nd}, (∀ y ∈ nd, y.card ≤ widthAt P.s (st.level + 1)) →
      (∀ y ∈ nd, y ⊆ cliqueEdges U') → (∀ y ∈ tr, y ∈ nd) →
      weightSum P.p tr ≤ wT → weightSum P.p nd ≤ wN →
      μ.eval (ev (cond useNodes nd tr)) ≤ C * cond useNodes wN wT := fun hc hs hsub ht hn => by
    cases useNodes
    · exact (hC (fun y hy => hc y (hsub y hy)) (fun y hy => hs y (hsub y hy))).trans
        (mul_le_mul_of_nonneg_left ht hC0)
    · exact (hC hc hs).trans (mul_le_mul_of_nonneg_left hn hC0)
  have h1 := hbd hgp.fiber_card_le hgp.fiber_subset (fun _ hy =>
    let ⟨A', hA', hyA⟩ := mem_biUnion.mp hy
    let ⟨B, hB0, h⟩ := mem_image.mp hyA
    h ▸ mem_biUnion.mpr ⟨A', hA', mem_image.mpr ⟨B, posBranch_trunc_subset_nodes P.s _ hB0, rfl⟩⟩)
    hfib_t hfib_n
  have h2 := hbd hgp.zero_card_le hgp.zero_subset
    (fun _ hy => posBranch_trunc_subset_nodes P.s _ hy) hzero_t hzero_n
  let D3 := diffExpand P.s (restrictDZero U' G_step P.s F) (restrictPosPair U' G_step P.s F) ∅
  have h3 := if hz : restrictZeroA U' G_step F ≠ ∅ then
      (μ.mono fun _ _ h => h.2).trans (hbd hgp.diff_card_le hgp.diff_subset
        (fun _ hy => diffExpand_trunc_subset_nodes P.s _ _ ∅ hy) (hdiff_w hz).1 (hdiff_w hz).2)
    else (μ.eq_zero (P := fun G_in E_X =>
        restrictZeroA U' G_step F ≠ ∅ ∧ ev (cond useNodes D3.nodes D3.trunc) G_in E_X)
        fun _ _ h => hz h.1).trans_le
      (by cases useNodes <;> dsimp only [cond] <;> positivity : (0 : ℝ) ≤ C * cond useNodes
        (P.shrunkStepSpread st.level *
          (1 + (2 : ℝ) ^ widthAt P.s (st.level + 1) * P.shrunkStepSpread st.level) ^ P.s)
        (P.shrunkStepSpread st.level *
          ((2 : ℝ) ^ widthAt P.s (st.level + 1) * P.shrunkStepSpread st.level) ^ P.s))
  refine (μ.or3_guard_mid_le (restrictZeroA U' G_step F ≠ ∅) _ _ _).trans ?_
  cases useNodes <;>
    dsimp only [ApproxParams.restrNodesWeight, ApproxParams.restrTruncWeight,
      ApproxParams.shrunkStepSpread, widthAt, ApproxParams.rRawAt, cond, F, D3] at h1 h2 h3 ⊢ <;>
    exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)

/-- `bernProb` bound for `RawBadEval` in the unplanted case (`E_X = ∅`). -/
private theorem oneStep_rawBadEval_unplanted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true) :
    bernProb (cliqueEdges U) P.p (fun G => RawBadEval prog P U st G ∅) ≤ δ_layer / 12 := by
  have hτ0 := hB.hτ0
  have hE := oneStep_rawBadEval_le prog hB.toParamsStepOK hval hgood
    (unpMeas U hB.hp0 hB.hp1) (by positivity) (by positivity)
    (fun _ hsub => unpMeas_eval_le hB.toParamsStepOK (P.rRawAt st.level) hsub)
    (fun k hke hne => oneGate_batches_bad_prob_le prog hB hval hlt hgood k hke hne
      (by simp : (∅ : Finset (Edge n)).card ≤ P.k.choose 2))
  have hbud := hB.hraw_eval_err st.level hlt
  simp only [unpMeas, mul_assoc] at hE hbud
  exact hE.trans hbud

/-- Unplanted bound for `RestrBadEval` at one layer `ℓ < P.d` when `StepGood` holds. -/
private theorem oneStep_restrBadEval_unplanted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (hstep : StepGood prog P U U' G_step st) :
    bernProb (cliqueEdges U') P.p (fun G_in => RestrBadEval prog P U U' G_step st G_in ∅) ≤
      δ_layer / 12 := by
  have hE := oneStep_restrBad_le prog hB.toParamsStepOK hval hlt hgood hstep
    (unpMeas U' hB.hp0 hB.hp1) dnfEvalEv (by positivity)
    (fun _ hsub => unpMeas_eval_le hB.toParamsStepOK (widthAt P.s (st.level + 1)) hsub) false
  have hbud := hB.hrestr_eval_err st.level hlt
  simp only [unpMeas, dnfEvalEv, cond, mul_assoc] at hE hbud
  exact hE.trans hbud

/-- Planted average of `oneGate_batches_bad_prob_le` over uniform `X ∈ U.powersetCard P.k`. -/
private theorem oneGate_batches_bad_planted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (k : Fin g) (heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1)
    (hne : (prog.lines k).op ≠ .not) :
    bernExpect (cliqueEdges U) P.p (fun G => cUProb U P.k fun X =>
      ∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
          (gateChildren prog st.wireApprox k)).nodes,
        ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ (P.rPosAt st.level) P.thresh
          (andRawItems P.s (gateChildren prog st.wireApprox k)) x).batches,
          ¬b.GoodOn G (cliqueEdges X)) ≤ P.batchCount n st.level * P.batchErr n st.level := by
  classical
  rw [← mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos (hval.k_le_card hgood))),
    ← bernExpect_mul_const, bernExpect_congr fun _ _ => cUProb_mul_choose_eq U P.k _,
    bernExpect_sum]
  refine (sum_le_sum fun X hX => (bernExpect_congr fun _ _ => by split_ifs <;> rfl).trans_le
    ((bernExpect_ite_eq_bernProb _).trans_le
      (oneGate_batches_bad_prob_le prog hB hval hlt hgood k heq hne
        ((card_cliqueEdges X).trans_le (by rw [(mem_powersetCard.mp hX).2]))))).trans_eq <| by
    rw [sum_const, card_powersetCard, nsmul_eq_mul]

/-- Combined planted bound for `RawBadEval ∨ RawBadSmall` on `U` at one layer `ℓ < P.d`. -/
private theorem oneStep_rawBad_planted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true) :
    bernExpect (cliqueEdges U) P.p (fun G => cUProb U P.k (fun X =>
      RawBadEval prog P U st G (cliqueEdges X) ∨
        RawBadSmall prog P U st G (cliqueEdges X))) ≤ δ_layer / 6 := by
  have hτ0 := hB.hτ0
  have hE := oneStep_rawBadEval_le prog hB.toParamsStepOK hval hgood
    (plMeas U P.k hB.hp0 hB.hp1) (by positivity) (by positivity)
    (fun hcard hsub => plMeas_dnf_le hB hlt.le (hval.k_le_card hgood) (hval.size_ge hgood) false
      hcard hsub)
    (fun k hke hne => oneGate_batches_bad_planted_le prog hB hval hlt hgood k hke hne)
  have hS := oneStep_rawDNF_le prog hB.toParamsStepOK hval hgood
    (plMeas U P.k hB.hp0 hB.hp1) (dnfHighPotEv P.k) (by positivity)
    (fun hcard hsub => plMeas_dnf_le hB hlt.le (hval.k_le_card hgood) (hval.size_ge hgood) true
      hcard hsub) true
  have hbudE := hB.hraw_eval_err st.level hlt
  have hbudS := hB.hraw_small_err st.level hlt
  have hsplit := (plMeas U P.k hB.hp0 hB.hp1).or_le
    (RawBadEval prog P U st) (RawBadSmall prog P U st)
  dsimp only [plMeas, cond, dnfHighPotEv] at hE hS hsplit
  have hS' : bernExpect (cliqueEdges U) P.p (fun G => cUProb U P.k (fun X =>
      RawBadSmall prog P U st G (cliqueEdges X))) ≤ _ := hS
  simp only [mul_assoc] at hE hS' hbudE hbudS
  linarith

/-- Combined planted bound for `RestrBadEval ∨ RestrBadSmall` on `(U', G_step)`. -/
private theorem oneStep_restrBad_planted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (hstep : StepGood prog P U U' G_step st) :
    bernExpect (cliqueEdges U') P.p (fun G_in => cUProb U' P.k (fun X =>
      RestrBadEval prog P U U' G_step st G_in (cliqueEdges X) ∨
        RestrBadSmall prog P U U' G_step st G_in (cliqueEdges X))) ≤ δ_layer / 6 := by
  have hE := oneStep_restrBad_le prog hB.toParamsStepOK hval hlt hgood hstep
    (plMeas U' P.k hB.hp0 hB.hp1) dnfEvalEv (by positivity)
    (fun hcard hsub => plMeas_dnf_le hB hlt hstep.k_le_card hstep.size_ge false hcard hsub) false
  have hS := oneStep_restrBad_le prog hB.toParamsStepOK hval hlt hgood hstep
    (plMeas U' P.k hB.hp0 hB.hp1) (dnfHighPotEv P.k) (by positivity)
    (fun hcard hsub => plMeas_dnf_le hB hlt hstep.k_le_card hstep.size_ge true hcard hsub) true
  have hbudE := hB.hrestr_eval_err st.level hlt
  have hbudS := hB.hrestr_small_err st.level hlt
  have hsplit := (plMeas U' P.k hB.hp0 hB.hp1).or_le
    (RestrBadEval prog P U U' G_step st) (RestrBadSmall prog P U U' G_step st)
  dsimp only [plMeas, cond, dnfEvalEv, dnfHighPotEv] at hE hS hsplit
  have hE' : bernExpect (cliqueEdges U') P.p (fun G_in => cUProb U' P.k (fun X =>
      RestrBadEval prog P U U' G_step st G_in (cliqueEdges X))) ≤ _ := hE
  have hS' : bernExpect (cliqueEdges U') P.p (fun G_in => cUProb U' P.k (fun X =>
      RestrBadSmall prog P U U' G_step st G_in (cliqueEdges X))) ≤ _ := hS
  simp only [mul_assoc] at hE' hS' hbudE hbudS
  linarith

end OneStepBounds

/-! ### Section 3: `BadUnplanted`, `BadPlanted`, and `d`-layer inductive accumulation -/

private theorem bernExpect_sum_ind_powersetCard_le_choose (U' : Finset (Fin n)) (k : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q : Finset (Edge n) → Finset (Fin n) → Prop)
    [∀ G X, Decidable (Q G X)] :
    bernExpect (cliqueEdges U') p (fun G_in =>
      ∑ X ∈ U'.powersetCard k, if Q G_in X then (1 : ℝ) else 0) ≤ (U'.card.choose k : ℝ) :=
  (bernExpect_le_bernExpect hp0 hp1 fun _ _ =>
    (sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num).trans_eq
      (by rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_one])).trans_eq
    (bernExpect_const _ _ _)

section MultiStep

variable {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)

/-- Combined unplanted error predicate on `(G_ext, G_in, st)`. -/
@[expose] def BadUnplanted (G_ext G_in : Finset (Edge n)) (st : ApproxState n g) : Prop :=
  st.allGood = false ∨ ¬AllAgree prog G_ext G_in ∅ st

/-- Combined planted error predicate on `(G_ext, G_in, X, st)`. -/
@[expose] def BadPlanted (k : ℕ) (G_ext G_in : Finset (Edge n)) (X : Finset (Fin n))
    (st : ApproxState n g) : Prop :=
  st.allGood = false ∨ ¬AllAgree prog G_ext G_in (cliqueEdges X) st ∨
    ¬AllSmall prog k G_in (cliqueEdges X) st

open scoped Classical in
/-- Unified one-layer error decomposition covering both unplanted (`scale = 1`, `W _ = 1`) and
planted (`scale = P.q ^ P.k`, `W U = U.card.choose P.k`) error functionals. -/
private theorem oneStep_layerErr_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    {scale sgB rawB cRestr err : ℝ}
    (W : Finset (Fin n) → ℝ)
    (bad : Finset (Fin n) → Finset (Edge n) → ApproxState n g → ℝ)
    (prevStep rawStep restrRate : Finset (Fin n) → Finset (Edge n) → ℝ)
    (hW0 : ∀ U', 0 ≤ W U')
    (hW_exp : bernExpect U P.q W = scale * W U)
    (hcRestr0 : 0 ≤ cRestr)
    (herr_nn : 0 ≤ err)
    (herr_ge : sgB + rawB + cRestr * (scale * W U) ≤ err)
    (hbad_le : ∀ U' G_step,
      bad U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st) ≤ W U')
    (hbad_false : st.allGood = false → bad U G_ext st = W U)
    (hprev0 : ∀ U' G_step, 0 ≤ prevStep U' G_step)
    (hraw0 : ∀ U' G_step, 0 ≤ rawStep U' G_step)
    (hcov_sg : st.allGood = true → ∀ U' ⊆ U, ∀ G_step ⊆ cliqueEdges U \ cliqueEdges U',
      StepGood prog P U U' G_step st →
      bad U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st) ≤
        prevStep U' G_step + rawStep U' G_step + W U' * restrRate U' G_step)
    (hprev_col : bernExpect U P.q (fun U' =>
      bernExpect (cliqueEdges U \ cliqueEdges U') P.p (prevStep U')) = scale * bad U G_ext st)
    (hsg_b : st.allGood = true → bernExpect U P.q (fun U' => W U' *
      bernProb (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => ¬StepGood prog P U U' G_step st)) ≤ sgB)
    (hraw_b : st.allGood = true → bernExpect U P.q (fun U' =>
      bernExpect (cliqueEdges U \ cliqueEdges U') P.p (rawStep U')) ≤ rawB)
    (hrestr_b : st.allGood = true → ∀ U' G_step, StepGood prog P U U' G_step st →
      restrRate U' G_step ≤ cRestr) :
    bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
      bad U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st))) ≤
      scale * bad U G_ext st + err := by
  by_cases hgood : st.allGood = true
  · have hm1 := bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' hU' =>
      bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_step hGstep =>
        (by
          by_cases hsg : StepGood prog P U U' G_step st
          · simp only [hsg, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
            exact hcov_sg hgood U' hU' G_step hGstep hsg
          · simp only [hsg, not_false_eq_true, ↓reduceIte, mul_one, add_zero]
            linarith only [hbad_le U' G_step, hprev0 U' G_step, hraw0 U' G_step] :
          bad U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st) ≤
            W U' * (if ¬StepGood prog P U U' G_step st then (1 : ℝ) else 0) +
            prevStep U' G_step + rawStep U' G_step +
            (if StepGood prog P U U' G_step st then W U' * restrRate U' G_step else 0))
    simp_rw [bernExpect_add, bernExpect_mul_const, bernExpect_ite_eq_bernProb] at hm1
    have hrestr_exp : (bernExpect U P.q fun R =>
        bernExpect (cliqueEdges U \ cliqueEdges R) P.p fun R_1 =>
          if StepGood prog P U R R_1 st then W R * restrRate R R_1 else 0) ≤
        cRestr * (scale * W U) :=
      (bernExpect_le_bernExpect hB.hq0 hB.hq1 (g := fun U' => cRestr * W U')
        fun U' _ => (bernExpect_le_bernExpect hB.hp0 hB.hp1 (g := fun _ => cRestr * W U')
          fun G_step _ => by
            split_ifs with hsg
            · exact (mul_le_mul_of_nonneg_left
                (hrestr_b hgood U' G_step hsg) (hW0 U')).trans_eq (mul_comm _ _)
            · exact mul_nonneg hcRestr0 (hW0 U')).trans_eq (bernExpect_const ..)).trans_eq
        (by rw [bernExpect_mul_const, hW_exp])
    linarith only [hm1, hprev_col, hsg_b hgood, hraw_b hgood, hrestr_exp, herr_ge]
  · rw [hbad_false (Bool.eq_false_iff.mpr hgood)]
    linarith only [(bernExpect_le_bernExpect (s := U) hB.hq0 hB.hq1 fun U' _ =>
      (bernExpect_le_bernExpect (s := cliqueEdges U \ cliqueEdges U') hB.hp0 hB.hp1 fun G_step _ =>
        hbad_le U' G_step).trans_eq (bernExpect_const ..)).trans_eq hW_exp, herr_nn]

/-- Unified `m`-layer induction for `layerExpect` given a one-step bound with vertex-weight
scaling `scale ∈ [0, 1]` and per-layer budgets `c₁`, `c₂`. -/
private theorem multiStep_layerErr_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {scale c₁ c₂ : ℝ} (hscale0 : 0 ≤ scale) (hscale1 : scale ≤ 1) (hc₂0 : 0 ≤ c₂)
    (W : Finset (Fin n) → ℝ) (hW_exp : ∀ U, bernExpect U P.q W = scale * W U)
    (bad : Finset (Fin n) → Finset (Edge n) → ApproxState n g → ℝ)
    (hstep : ∀ {U G_ext st}, StateValid prog P U G_ext st → st.level < P.d →
      bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
        bad U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st))) ≤
      scale * bad U G_ext st + c₁ * (scale * W U) + c₂)
    (m : ℕ) {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hm : st.level + m ≤ P.d) :
    layerExpect (stepApproxState prog P) m P.p P.q U G_ext st bad ≤
      scale ^ m * bad U G_ext st + (m : ℝ) * (c₁ * (scale ^ m * W U) + c₂) := by
  induction m generalizing U G_ext st with
  | zero => simp [layerExpect]
  | succ m ih =>
    have hlt : st.level < P.d := by omega
    simp only [layerExpect]
    have h1 : (bernExpect U P.q fun U' =>
          bernExpect (cliqueEdges U \ cliqueEdges U') P.p fun G_step =>
            layerExpect (stepApproxState prog P) m P.p P.q U' (G_ext ∪ G_step)
              (stepApproxState prog P U U' G_ext G_step st) bad) ≤
        scale ^ m * (bernExpect U P.q fun U' =>
          bernExpect (cliqueEdges U \ cliqueEdges U') P.p fun G_step =>
            bad U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st)) +
          (m : ℝ) * (c₁ * (scale ^ (m + 1) * W U) + c₂) :=
      (bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' hU' =>
          bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_step hGstep =>
            ih (stepApproxState_valid prog hB.toParamsStepOK hU' hGstep hval hlt)
              (stepApproxState_level .. ▸ by omega)).trans_eq <| by
        simp_rw [bernExpect_add, bernExpect_mul_const, bernExpect_const]
        rw [bernExpect_add, bernExpect_mul_const, bernExpect_mul_const, bernExpect_const,
          hW_exp U, pow_succ']
        ring
    cast_linarith only [h1,
      (mul_le_mul_of_nonneg_left (hstep hval hlt) (pow_nonneg hscale0 m)).trans_eq
        (show _ = scale ^ (m + 1) * bad U G_ext st + c₁ * (scale ^ (m + 1) * W U) +
          scale ^ m * c₂ by
          rw [pow_succ']
          ring),
      mul_le_of_le_one_left hc₂0 (pow_le_one₀ (n := m) hscale0 hscale1)]

open scoped Classical in
/-- Single-layer unplanted error bound for `multiStep_unplanted_le`. -/
private theorem oneStep_unplanted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) :
    bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => bernProb (cliqueEdges U') P.p
        (fun G_in => BadUnplanted prog (G_ext ∪ G_step) G_in
          (stepApproxState prog P U U' G_ext G_step st)))) ≤
      bernProb (cliqueEdges U) P.p (fun G_in => BadUnplanted prog G_ext G_in st) +
        δ_layer / 3 := by
  have hcollapse : ∀ Q : Finset (Edge n) → Prop,
      bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
        bernProb (cliqueEdges U') P.p (fun G_in => Q (G_step ∪ G_in)))) =
      bernProb (cliqueEdges U) P.p Q := fun Q =>
    (bernExpect_congr fun _ hU' =>
      bernExpect_cliqueEdges_sdiff_union hU' P.p fun G => if Q G then 1 else 0).trans
      (bernExpect_const _ _ _)
  simpa only [one_mul] using oneStep_layerErr_le prog hB (scale := 1) (sgB := δ_layer / 6)
    (rawB := δ_layer / 12) (cRestr := δ_layer / 12) (err := δ_layer / 3) (W := fun _ => 1)
    (bad := fun U' G' st' =>
      bernProb (cliqueEdges U') P.p (fun G_in => BadUnplanted prog G' G_in st'))
    (prevStep := fun U' G_step =>
      bernProb (cliqueEdges U') P.p (fun G_in => BadUnplanted prog G_ext (G_step ∪ G_in) st))
    (rawStep := fun U' G_step =>
      bernProb (cliqueEdges U') P.p (fun G_in => RawBadEval prog P U st (G_step ∪ G_in) ∅))
    (restrRate := fun U' G_step =>
      bernProb (cliqueEdges U') P.p (fun G_in => RestrBadEval prog P U U' G_step st G_in ∅))
    (fun _ => zero_le_one) (by simp [bernExpect_const]) (by linarith only [hB.hδ_pos])
    (by linarith only [hB.hδ_pos]) (by linarith only)
    (fun _ _ => bernProb_le_one _ hB.hp0 hB.hp1 _)
    (fun hf => (bernProb_congr fun _ _ => by simp [BadUnplanted, hf]).trans (bernProb_true _ _))
    (fun _ _ => bernProb_nonneg _ hB.hp0 hB.hp1 _) (fun _ _ => bernProb_nonneg _ hB.hp0 hB.hp1 _)
    (fun hgood U' hU' G_step hGstep hsg => by
      rw [one_mul]
      exact ((bernProb_mono hB.hp0 hB.hp1 fun G_in hGin hbad => by_contra fun h => by
          push Not at h
          rcases hbad with hf | hna
          · exact Bool.false_ne_true (hf.symm.trans
              ((stepApproxState_allGood_eq_true_iff ..).mpr ⟨hgood, hsg⟩))
          · exact hna (step_allAgree_of_not_bad prog hB.toParamsStepOK hU' hGstep hGin
              (empty_subset _) hval hgood (not_not.mp fun ha => h.1 (Or.inr ha)) h.2.1 h.2.2)).trans
        ((bernProb_or_le _ hB.hp0 hB.hp1 _ _).trans (add_le_add le_rfl
          (bernProb_or_le _ hB.hp0 hB.hp1 _ _)))).trans_eq (add_assoc ..).symm)
    ((hcollapse (fun G => BadUnplanted prog G_ext G st)).trans (one_mul _).symm)
    (fun hgood => by simpa only [one_mul] using oneStep_not_stepGood_prob_le prog hB hval hlt hgood)
    (fun hgood => (hcollapse (fun G => RawBadEval prog P U st G ∅)).trans_le
      (oneStep_rawBadEval_unplanted_le prog hB hval hlt hgood))
    (fun hgood _ _ hsg => oneStep_restrBadEval_unplanted_le prog hB hval hlt hgood hsg)

open scoped Classical in
/-- Multi-layer unplanted error accumulation over `m` steps starting from `(U, G_ext, st)`. -/
theorem multiStep_unplanted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    (m : ℕ) {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hm : st.level + m ≤ P.d) :
    layerExpect (stepApproxState prog P) m P.p P.q U G_ext st
        (fun U_f G_f st_f => bernProb (cliqueEdges U_f) P.p
          (fun G_in => BadUnplanted prog G_f G_in st_f)) ≤
      bernProb (cliqueEdges U) P.p (fun G_in => BadUnplanted prog G_ext G_in st) +
        (m : ℝ) * (δ_layer / 3) := by
  have h := multiStep_layerErr_le prog hB (scale := 1) (c₁ := 0) (c₂ := δ_layer / 3)
    zero_le_one le_rfl (by linarith only [hB.hδ_pos]) (fun _ => 1)
    (fun U' => by simp [bernExpect_const])
    (fun U' G' st' => bernProb (cliqueEdges U') P.p (fun G_in => BadUnplanted prog G' G_in st'))
    (fun hval' hlt' => by simpa only [one_mul, zero_mul, add_zero] using
      oneStep_unplanted_le prog hB hval' hlt')
    m hval hm
  simpa only [one_pow, one_mul, zero_mul, zero_add] using h

open scoped Classical in
/-- Single-layer planted error bound for `multiStep_planted_le`. -/
private theorem oneStep_planted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) :
    bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => bernExpect (cliqueEdges U') P.p (fun G_in =>
        ∑ X ∈ U'.powersetCard P.k,
          if BadPlanted prog P.k (G_ext ∪ G_step) G_in X
            (stepApproxState prog P U U' G_ext G_step st) then (1 : ℝ) else 0))) ≤
      P.q ^ P.k * bernExpect (cliqueEdges U) P.p (fun G_in =>
          ∑ X ∈ U.powersetCard P.k,
            if BadPlanted prog P.k G_ext G_in X st then (1 : ℝ) else 0) +
        (5 / 12 * δ_layer) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) +
        (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)) := by
  have hcol (f) := by simpa only [layerExpect, empty_union, pow_one] using
    layerExpect_planted (stepApproxState prog P) 1 P.k P.p P.q U ∅ st f
  let RawBad : Finset (Edge n) → Finset (Fin n) → Prop := fun G X =>
    RawBadEval prog P U st G (cliqueEdges X) ∨ RawBadSmall prog P U st G (cliqueEdges X)
  let EInd (U' : Finset (Fin n)) (Q : _ → _ → Prop) [∀ G X, Decidable (Q G X)] : ℝ :=
    bernExpect (cliqueEdges U') P.p fun G => ∑ X ∈ U'.powersetCard P.k, if Q G X then 1 else 0
  set cU : ℝ := P.q ^ P.k * (U.card.choose P.k : ℝ)
  set cN : ℝ := (P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)
  have hδ0 := hB.hδ_pos
  have hq0 := hB.hq0
  have hE0 : ∀ U' Q [∀ G X, Decidable (Q G X)], 0 ≤ EInd U' Q := fun _ _ _ =>
    bernExpect_nonneg hB.hp0 hB.hp1 fun _ _ => sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  have hite {p q r s : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable s]
      (h : p → q ∨ r ∨ s) : (if p then (1 : ℝ) else 0) ≤
      (if q then 1 else 0) + (if r then 1 else 0) + (if s then 1 else 0) := by split_ifs <;> grind
  have h := oneStep_layerErr_le prog hB (scale := P.q ^ P.k)
    (sgB := (δ_layer / 12) * cU + (δ_layer / 12) * cN) (rawB := (δ_layer / 6) * cU)
    (cRestr := δ_layer / 6) (err := (5 / 12 * δ_layer) * cU + (δ_layer / 12) * cN)
    (W := fun U' => (U'.card.choose P.k : ℝ))
    (bad := fun U' G' st' => EInd U' fun G X => BadPlanted prog P.k G' G X st')
    (prevStep := fun U' Gs => EInd U' fun G X => BadPlanted prog P.k G_ext (Gs ∪ G) X st)
    (rawStep := fun U' Gs => EInd U' fun G X => RawBad (Gs ∪ G) X)
    (restrRate := fun U' Gs => bernExpect (cliqueEdges U') P.p fun G_in =>
      cUProb U' P.k fun X => RestrBadEval prog P U U' Gs st G_in (cliqueEdges X) ∨
        RestrBadSmall prog P U U' Gs st G_in (cliqueEdges X))
    (fun _ => Nat.cast_nonneg _) (bernExpect_choose U P.k P.q) (by positivity) (by positivity)
    (by linarith only)
    (fun U' _ => bernExpect_sum_ind_powersetCard_le_choose U' P.k hB.hp0 hB.hp1 _)
    (fun hf => (bernExpect_congr (g := fun _ => (U.card.choose P.k : ℝ)) fun _ _ => by
      simp [BadPlanted, hf]).trans (bernExpect_const _ _ _))
    (fun _ _ => hE0 _ _) (fun _ _ => hE0 _ _)
    (fun hgood U' hU' G_step hGstep hsg => by
      dsimp only [EInd]
      rw [← bernExpect_mul_const, bernExpect_congr fun _ _ => cUProb_mul_choose_eq U' P.k _,
        ← bernExpect_add, ← bernExpect_add]
      refine bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_in hGin => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun X hX => hite fun h1 => by_contra fun hc => ?_
      push Not at hc
      rcases h1 with hf | hna | hns
      · exact Bool.false_ne_true
          (hf.symm.trans ((stepApproxState_allGood_eq_true_iff ..).mpr ⟨hgood, hsg⟩))
      · exact hna (step_allAgree_of_not_bad prog hB.toParamsStepOK hU' hGstep hGin
          (cliqueEdges_mono (mem_powersetCard.mp hX).1) hval hgood
          (not_not.mp fun ha => hc.1 (Or.inr (Or.inl ha))) (fun h => hc.2.1 (Or.inl h)) hc.2.2.1)
      · exact hns (step_allSmall_of_not_bad prog hB.toParamsStepOK
          (cliqueEdges_mono (mem_powersetCard.mp hX).1) hval hgood
          (not_not.mp fun hs => hc.1 (Or.inr (Or.inr hs))) (fun h => hc.2.1 (Or.inl h))
          (fun h => hc.2.1 (Or.inr h)) hc.2.2.2))
    (hcol fun G X => if BadPlanted prog P.k G_ext G X st then (1 : ℝ) else 0)
    (oneStep_not_stepGood_plant_le prog hB hval hlt)
    (fun hgood => (hcol fun G X => if RawBad G X then (1 : ℝ) else 0).trans_le <|
      (mul_le_mul_of_nonneg_left (((bernExpect_congr fun G _ =>
          (cUProb_mul_choose_eq U P.k (fun X => RawBad G X)).symm).trans
        (bernExpect_mul_const ..)).trans_le (mul_le_mul_of_nonneg_left
          (oneStep_rawBad_planted_le prog hB hval hlt hgood) (Nat.cast_nonneg _)))
        (pow_nonneg hq0 _)).trans_eq ((mul_assoc ..).symm.trans (mul_comm _ _)))
    (fun hgood _ _ => oneStep_restrBad_planted_le prog hB hval hlt hgood)
  linarith only [h]

open scoped Classical in
/-- Multi-layer planted error accumulation over `m` steps starting from `(U, G_ext, st)`. -/
theorem multiStep_planted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    (m : ℕ) {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hm : st.level + m ≤ P.d) :
    layerExpect (stepApproxState prog P) m P.p P.q U G_ext st
        (fun U_f G_f st_f => bernExpect (cliqueEdges U_f) P.p (fun G_in =>
          ∑ X ∈ U_f.powersetCard P.k,
            if BadPlanted prog P.k G_f G_in X st_f then (1 : ℝ) else 0)) ≤
      (P.q ^ P.k) ^ m * bernExpect (cliqueEdges U) P.p (fun G_in =>
          ∑ X ∈ U.powersetCard P.k,
            if BadPlanted prog P.k G_ext G_in X st then (1 : ℝ) else 0) +
        (m : ℝ) * ((5 / 12 * δ_layer) * ((P.q ^ P.k) ^ m * (U.card.choose P.k : ℝ)) +
          (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ))) := by
  have hδ0 := hB.hδ_pos
  have hq0 := hB.hq0
  exact multiStep_layerErr_le prog hB (scale := P.q ^ P.k) (c₁ := 5 / 12 * δ_layer)
    (c₂ := (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)))
    (pow_nonneg hq0 _) (pow_le_one₀ hq0 hB.hq1) (by positivity)
    (fun U' => (U'.card.choose P.k : ℝ)) (fun U' => bernExpect_choose U' P.k P.q)
    (fun U' G' st' => bernExpect (cliqueEdges U') P.p (fun G_in =>
      ∑ X ∈ U'.powersetCard P.k, if BadPlanted prog P.k G' G_in X st' then (1 : ℝ) else 0))
    (fun hval' hlt' => oneStep_planted_le prog hB hval' hlt') m hval hm

end MultiStep

end Cslib.Circuits.Boolean.RossmanClique
