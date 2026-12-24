/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Resolved
public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Solver
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.List.GetD

/-!
# Internal `solveBits`, `1`-WL transport, and joint `1`-WL completeness bridge

Privately imported implementation substrate for
`CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Completeness`. Proves correctness of
self-reducible bit extraction (`solveBits_spec`), graph-isomorphism transport of `wl1Class`,
`IsWL1Twin`, and `IsWL1Gadget`, and the equivalence between `jointWL1Final` colors and
`SimpleGraph.stableColoring` (`jointWL1Final_colorsG_eq_iff`, `classVerts_bij_wl1Class`,
`twinAffineEqRow_holds_iff`, `isTwinColor_iff`, `isGadgetColor_iff`).
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset.Internal

open SimpleGraph Finset Cslib.Complexity Cslib.Complexity.XORSAT.Dense
open Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset

/-! ### Self-reducible `solveBits` specification -/

private theorem dot_prefixUnitRow {w idx : ℕ} (hidx : idx < w) (a : List Bool) :
    Cslib.BitString.listDot (prefixUnitRow w idx false).coeffs a = a.getD idx false := by
  rw [Cslib.BitString.listDot_eq_sum_getD]
  have hlen : (prefixUnitRow w idx false).coeffs.length = w := by simp [prefixUnitRow]
  rw [Finset.sum_eq_single ⟨idx, by omega⟩]
  · rw [List.getD_eq_getElem _ _ (by omega)]
    simp [prefixUnitRow, Bool.mul_eq_and]
  · intro j _ hj
    rw [List.getD_eq_getElem _ _ j.isLt]
    simp [prefixUnitRow, show j.val ≠ idx from fun h => hj (Fin.ext h), Bool.mul_eq_and,
      Bool.zero_eq_false]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem width_withPrefix {q : Input} (hq : Width q.width q.rows) (acc : List Bool) :
    Width q.width (withPrefix q acc).rows := by
  intro e he
  rcases List.mem_append.1 he with h1 | h2
  · exact hq e h1
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h2
    simp [prefixUnitRow]

private theorem holds_withPrefix_iff {q : Input} {acc a : List Bool}
    (hacc : acc.length ≤ q.width) :
    Holds (withPrefix q acc).rows a ↔
      Holds q.rows a ∧ ∀ idx < acc.length, a.getD idx false = acc.getD idx false := by
  dsimp only [withPrefix, Holds]
  refine ⟨fun h => ⟨fun e he => h e (List.mem_append_left _ he), fun idx hidx =>
      (dot_prefixUnitRow (Nat.lt_of_lt_of_le hidx hacc) a).symm.trans
        (h _ (List.mem_append_right _ (List.mem_map.2 ⟨idx, List.mem_range.2 hidx, rfl⟩)))⟩,
    fun ⟨hrows, hpref⟩ e he => ?_⟩
  rcases List.mem_append.1 he with h1 | h2
  · exact hrows e h1
  · obtain ⟨idx, hidx_mem, rfl⟩ := List.mem_map.1 h2
    have hidx := List.mem_range.1 hidx_mem
    exact (dot_prefixUnitRow (Nat.lt_of_lt_of_le hidx hacc) a).trans (hpref idx hidx)

private theorem holds_withPrefix_append_singleton {q : Input} {acc a : List Bool} {b : Bool}
    (hacc : acc.length < q.width) :
    Holds (withPrefix q (acc ++ [b])).rows a ↔
      Holds (withPrefix q acc).rows a ∧ a.getD acc.length false = b := by
  have hlen : (acc ++ [b]).length ≤ q.width := by
    simp only [List.length_append, List.length_singleton]
    omega
  rw [holds_withPrefix_iff hlen, holds_withPrefix_iff (Nat.le_of_lt hacc), and_assoc]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun idx hidx => ?_, ?_⟩, fun ⟨hp, hb⟩ idx hidx => ?_⟩
  · have := h idx (Nat.lt_trans hidx (by simp))
    rwa [List.getD_append _ _ _ _ hidx] at this
  · have := h acc.length (by simp)
    rwa [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self] at this
  · simp only [List.length_append, List.length_singleton] at hidx
    rcases Nat.lt_succ_iff_lt_or_eq.1 hidx with hlt | rfl
    · rw [List.getD_append _ _ _ _ hlt]
      exact hp idx hlt
    · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      exact hb

/-- On any well-formed satisfiable system `q`, `solveBits q` returns a length-`q.width` solution. -/
theorem solveBits_spec {q : Input}
    (hq : Width q.width q.rows) (hsat : Satisfiable q.width q.rows) :
    (solveBits q).length = q.width ∧ Holds q.rows (solveBits q) := by
  have hinv : ∀ k ≤ q.width,
      let acc := ((List.range q.width).take k).foldl (solveBitsStep q) []
      acc.length = k ∧ Satisfiable q.width (withPrefix q acc).rows := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨a, ha, hh⟩ := hsat
      exact ⟨rfl, a, ha, (holds_withPrefix_iff (Nat.zero_le _)).2
        ⟨hh, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨hlen, a, ha, hh⟩ := ih (Nat.le_of_succ_le hk)
      set acc := ((List.range q.width).take k).foldl (solveBitsStep q) []
      have hlt : k < (List.range q.width).length := by
        rw [List.length_range]
        omega
      rw [List.take_succ_eq_append_getElem hlt, List.getElem_range,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (solveBitsStep q acc k).length = k + 1 ∧
        Satisfiable q.width (withPrefix q (solveBitsStep q acc k)).rows
      unfold solveBitsStep
      by_cases hd : XORSAT.Dense.decide (withPrefix q (acc ++ [false])) = true
      · simp only [hd, ↓reduceIte]
        exact ⟨by simp [hlen], ((XORSAT.Dense.decide_eq_true_iff _).1 hd).2⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp [hlen], a, ha, (holds_withPrefix_append_singleton (by omega)).2 ⟨hh, ?_⟩⟩
        by_contra hnot
        have hsat0 : Satisfiable q.width (withPrefix q (acc ++ [false])).rows :=
          ⟨a, ha, (holds_withPrefix_append_singleton (by omega)).2
            ⟨hh, Bool.eq_false_of_not_eq_true hnot⟩⟩
        exact hd ((XORSAT.Dense.decide_eq_true_iff _).2 ⟨width_withPrefix hq _, hsat0⟩)
  obtain ⟨hlen, a, ha, hh⟩ := hinv q.width le_rfl
  rw [show (List.range q.width).take q.width = List.range q.width by simp] at hlen hh
  change (solveBits q).length = q.width at hlen
  obtain ⟨hrows, hpref⟩ := (holds_withPrefix_iff (acc := solveBits q) (by omega)).1 hh
  have ha_eq : a = solveBits q := List.ext_getElem (ha.trans hlen.symm) fun i hi₁ hi₂ => by
    simpa only [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] using hpref i hi₂
  exact ⟨hlen, ha_eq ▸ hrows⟩

/-! ### `1`-WL class isomorphism transport -/

section WL1Transport

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- A graph isomorphism preserves stable `1`-WL color equivalence. -/
theorem iso_stableColoring_eq_iff (e : G ≃g H) (u v : V) :
    H.stableColoring (fun _ => ()) (e u) = H.stableColoring (fun _ => ()) (e v) ↔
      G.stableColoring (fun _ => ()) u = G.stableColoring (fun _ => ()) v := by
  rw [stableColoring_eq, stableColoring_eq, Fintype.card_congr e.toEquiv.symm,
    e.refinementColoring_apply (fun _ => rfl) (Fintype.card V) u,
    e.refinementColoring_apply (fun _ => rfl) (Fintype.card V) v]

private theorem wl1Class_map_iso (e : G ≃g H) (u : V) :
    wl1Class H (e u) = (wl1Class G u).map e.toEquiv.toEmbedding := by
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  simp only [wl1Class, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
  erw [e.toEquiv.symm_apply_apply]
  exact iso_stableColoring_eq_iff e v u

/-- A graph isomorphism preserves `IsWL1Twin`. -/
theorem isWL1Twin_map_iff (e : G ≃g H) (u : V) :
    IsWL1Twin H (e u) ↔ IsWL1Twin G u := by
  simp only [IsWL1Twin, wl1Class_map_iso e u, Finset.card_map, Finset.mem_map,
    Equiv.toEmbedding_apply]
  refine and_congr_right fun _ =>
    ⟨fun ⟨_, ⟨v, hv, rfl⟩, hadj⟩ => ⟨v, hv, e.map_adj_iff.1 hadj⟩,
     fun ⟨v, hv, hadj⟩ => ⟨e v, ⟨v, hv, rfl⟩, e.map_adj_iff.2 hadj⟩⟩

/-- A graph isomorphism preserves `IsWL1Gadget`. -/
theorem isWL1Gadget_map_iff (e : G ≃g H) (u : V) :
    IsWL1Gadget H (e u) ↔ IsWL1Gadget G u := by
  simp only [IsWL1Gadget, wl1Class_map_iso e u, Finset.card_map, isWL1Twin_map_iff e u]

/-- A graph isomorphism preserves the intersection of a `1`-WL class with a neighborhood. -/
theorem wl1Class_inter_neighborFinset_map_iso [DecidableEq V] [DecidableEq W]
    (e : G ≃g H) (t u : V) :
    wl1Class H (e t) ∩ H.neighborFinset (e u) =
      (wl1Class G t ∩ G.neighborFinset u).map e.toEquiv.toEmbedding := by
  rw [wl1Class_map_iso e t, e.neighborFinset_apply u, Finset.map_inter]

end WL1Transport

/-! ### List, Boolean, and `Graph.adjIndex` helpers -/

/-- The default head of a nonempty `List ℕ` belongs to the list. -/
theorem headD_mem_of_ne_nil {l : List ℕ} (h : l ≠ []) : l.headD 0 ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => exact List.mem_cons_self ..

/-- Two members of a length-`1` list are equal. -/
theorem list_eq_of_mem_length_one {l : List ℕ} (h1 : l.length = 1) {a b : ℕ}
    (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 h1
  exact (List.mem_singleton.1 ha).trans (List.mem_singleton.1 hb).symm

/-- Two Booleans whose `toNat` sum is `1` are negations of each other. -/
theorem bool_eq_not_of_toNat_add_eq_one {a b : Bool} (h : a.toNat + b.toNat = 1) : a = !b := by
  revert h
  cases a <;> cases b <;> decide

/-- Two Booleans whose `toNat` sum equals `b.toNat + b.toNat` both equal `b`. -/
theorem bool_eq_of_toNat_add_eq {x y b : Bool} (h : x.toNat + y.toNat = b.toNat + b.toNat) :
    x = b ∧ y = b := by
  revert h
  cases x <;> cases y <;> cases b <;> decide

/-- Boolean inequality is equivalent to `toNat` sum equal to `1`. -/
theorem bne_eq_true_iff_toNat_add_eq_one {a b : Bool} :
    (a != b) = true ↔ a.toNat + b.toNat = 1 := by
  cases a <;> cases b <;> decide

/-- Symmetry of `Graph.adjIndex`. -/
theorem adjIndex_comm (K : Graph) (a b : ℕ) : K.adjIndex a b = K.adjIndex b a := by
  rw [Bool.eq_iff_iff, Graph.adjIndex, Graph.adjIndex, Graph.adjBool_eq_true_iff,
    Graph.adjBool_eq_true_iff]
  exact K.toSimpleGraph.adj_comm _ _

/-- Irreflexivity of `Graph.adjIndex`. -/
theorem adjIndex_self (K : Graph) (a : ℕ) : K.adjIndex a a = false := by
  rw [Graph.adjIndex, Graph.adjBool_eq_false_iff]
  exact K.toSimpleGraph.loopless.irrefl _

/-- Non-adjacency in `K.induced` yields `K.adjIndex = false`. -/
theorem adjIndex_eq_false_of_not_adj (K : Graph) {a b : Fin K.distinctVertices.length}
    (h : ¬ K.induced.Adj (K.vertexEquiv a) (K.vertexEquiv b)) :
    K.adjIndex a.val b.val = false :=
  Bool.eq_false_iff.2 fun hadj => h ((Graph.induced_adj_vertexEquiv K a b).2 hadj)

/-- Distinct members of an adjacent pair `[a, b]` are adjacent in `K.adjIndex`. -/
theorem adjIndex_eq_true_of_pair_mem (K : Graph) {a b x y : ℕ}
    (hadj : K.adjIndex a b = true) (hx : x ∈ [a, b]) (hy : y ∈ [a, b]) (hne : x ≠ y) :
    K.adjIndex x y = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · exact hadj
  · rwa [adjIndex_comm]
  · exact absurd rfl hne

private theorem card_pair_inter_neighborFinset (K : Graph)
    {a b v : Fin K.distinctVertices.length} (hab : a ≠ b) :
    ({K.vertexEquiv a, K.vertexEquiv b} ∩
      K.induced.neighborFinset (K.vertexEquiv v)).card =
      (K.adjIndex v.val a.val).toNat + (K.adjIndex v.val b.val).toNat := by
  have hne : K.vertexEquiv a ≠ K.vertexEquiv b := fun h => hab (K.vertexEquiv.injective h)
  have hfilt : ({K.vertexEquiv a, K.vertexEquiv b} ∩ K.induced.neighborFinset (K.vertexEquiv v)) =
      ({K.vertexEquiv a, K.vertexEquiv b} : Finset _).filter
        (· ∈ K.induced.neighborFinset (K.vertexEquiv v)) := by
    ext z
    simp
  rw [Finset.card_eq_sum_ones, hfilt, Finset.sum_filter, Finset.sum_pair hne]
  simp only [mem_neighborFinset, Graph.induced_adj_vertexEquiv]
  cases K.adjIndex v.val a.val <;> cases K.adjIndex v.val b.val <;> decide

private theorem listDot_append_left : ∀ {c₁ c₂ a : List Bool},
    Cslib.BitString.listDot (c₁ ++ c₂) a =
      (Cslib.BitString.listDot c₁ a ^^ Cslib.BitString.listDot c₂ (a.drop c₁.length))
  | [], _, _ => by simp
  | _ :: _, _, [] => by simp
  | _ :: _, _, _ :: _ => by
    simp only [List.cons_append, List.length_cons, List.drop_succ_cons,
      Cslib.BitString.listDot_cons, listDot_append_left, ← Bool.add_eq_xor]
    exact (add_assoc _ _ _).symm

/-- Membership in `classVerts n c k`. -/
theorem mem_classVerts_iff {n : ℕ} {c : List ℕ} {k u : ℕ} :
    u ∈ classVerts n c k ↔ u < n ∧ c.getD u 0 = k := by
  simp [classVerts]

private theorem classVerts_any_eq_decide {n : ℕ} {c : List ℕ} {k j : ℕ} (hj : j < n) :
    (classVerts n c k).any (fun w => decide (j = w)) = decide (c.getD j 0 = k) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨w, hw, hjw⟩ => (of_decide_eq_true hjw) ▸ (mem_classVerts_iff.1 hw).2,
    fun hc => ⟨j, mem_classVerts_iff.2 ⟨hj, hc⟩, decide_eq_true rfl⟩⟩

/-! ### Joint `1`-WL refinement ↔ `SimpleGraph.stableColoring` bridge -/

private theorem wl1Sig_mem_palette (x : GraphIsomorphismInstance) (st : WL1PairState)
    (i : Fin x.first.distinctVertices.length) :
    let nG := x.first.distinctVertices.length
    let nH := x.second.distinctVertices.length
    wl1Sig x.first nG (nG + nH) st.colorsG i.val ∈
      (List.range nG).map (wl1Sig x.first nG (nG + nH) st.colorsG) ++
        (List.range nH).map (wl1Sig x.second nH (nG + nH) st.colorsH) :=
  List.mem_append_left _ (List.mem_map.2 ⟨i.val, List.mem_range.2 i.isLt, rfl⟩)

/-- Every color ID produced by `jointWL1Step` iteration is strictly less than `nG + nH`. -/
theorem jointWL1_colorsG_lt (x : GraphIsomorphismInstance) :
    ∀ (r : ℕ) (i : Fin x.first.distinctVertices.length),
      ((jointWL1Step x)^[r] (jointWL1Init x)).colorsG.getD i.val 0 <
        x.first.distinctVertices.length + x.second.distinctVertices.length
  | 0, i => by
    dsimp only [Function.iterate_zero_apply, jointWL1Init]
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_replicate]
    have := i.isLt
    omega
  | r + 1, i => by
    rw [Function.iterate_succ_apply']
    dsimp only [jointWL1Step]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_range]
    simpa using List.idxOf_lt_length_of_mem (wl1Sig_mem_palette x _ i)

private theorem jointWL1_equivariant {x : GraphIsomorphismInstance}
    (hnH : x.second.distinctVertices.length = x.first.distinctVertices.length)
    (σ : Equiv.Perm (Fin x.first.distinctVertices.length))
    (hσ : ∀ i j : Fin x.first.distinctVertices.length,
      x.second.adjIndex (σ i).val (σ j).val = x.first.adjIndex i.val j.val) :
    ∀ (r : ℕ) (i : Fin x.first.distinctVertices.length),
      ((jointWL1Step x)^[r] (jointWL1Init x)).colorsH.getD (σ i).val 0 =
        ((jointWL1Step x)^[r] (jointWL1Init x)).colorsG.getD i.val 0
  | 0, i => by
    dsimp only [Function.iterate_zero_apply, jointWL1Init]
    rw [List.getD_eq_getElem _ _ (by simp [hnH]), List.getD_eq_getElem _ _ (by simp)]
    simp
  | r + 1, i => by
    rw [Function.iterate_succ_apply']
    let st := (jointWL1Step x)^[r] (jointWL1Init x)
    let nG := x.first.distinctVertices.length
    let nH := x.second.distinctVertices.length
    have ih := jointWL1_equivariant hnH σ hσ r
    have hsig_eq : wl1Sig x.second nH (nG + nH) st.colorsH (σ i).val =
        wl1Sig x.first nG (nG + nH) st.colorsG i.val := by
      unfold wl1Sig
      rw [ih i]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      rw [show nH = nG from hnH, List.countP_range_eq_card_filter,
        List.countP_range_eq_card_filter]
      refine Finset.card_bij (fun (j : Fin nG) _ => σ.symm j)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have h1 := hσ i (σ.symm j)
          have h2 := ih (σ.symm j)
          rw [σ.apply_symm_apply] at h1 h2
          rwa [← h1, ← h2])
        (fun _ _ _ _ h => σ.symm.injective h)
        (fun j hj => ⟨σ j, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rwa [hσ i j, ih j], σ.symm_apply_apply j⟩)
    dsimp only [jointWL1Step]
    rw [List.getD_eq_getElem _ _ (by simp [hnH]), List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_range]
    exact congrArg (fun s => List.idxOf s _) hsig_eq

/-- Final joint `1`-WL color arrays on equal-order pairs satisfy `colorsH[σ i] = colorsG[i]`. -/
theorem jointWL1Final_equivariant {x : GraphIsomorphismInstance}
    (hnH : x.second.distinctVertices.length = x.first.distinctVertices.length)
    (σ : Equiv.Perm (Fin x.first.distinctVertices.length))
    (hσ : ∀ i j : Fin x.first.distinctVertices.length,
      x.second.adjIndex (σ i).val (σ j).val = x.first.adjIndex i.val j.val)
    (i : Fin x.first.distinctVertices.length) :
    (jointWL1Final x).colorsH.getD (σ i).val 0 = (jointWL1Final x).colorsG.getD i.val 0 :=
  jointWL1_equivariant hnH σ hσ _ i

private theorem countP_wl1_eq_count_neighbor_map (x : GraphIsomorphismInstance) (r : ℕ)
    (ih : ∀ i₁ i₂ : Fin x.first.distinctVertices.length,
      ((jointWL1Step x)^[r] (jointWL1Init x)).colorsG.getD i₁.val 0 =
        ((jointWL1Step x)^[r] (jointWL1Init x)).colorsG.getD i₂.val 0 ↔
      x.first.induced.refinementColoring (fun _ => ()) r (x.first.vertexEquiv i₁) =
        x.first.induced.refinementColoring (fun _ => ()) r (x.first.vertexEquiv i₂))
    (i j₀ : Fin x.first.distinctVertices.length) :
    let G := x.first
    let n := G.distinctVertices.length
    let st := (jointWL1Step x)^[r] (jointWL1Init x)
    let χ := G.induced.refinementColoring (fun _ => ()) r
    ((List.range n).countP fun v =>
        G.adjIndex i.val v && decide (st.colorsG.getD v 0 = st.colorsG.getD j₀.val 0)) =
      Multiset.count (χ (G.vertexEquiv j₀))
        ((G.induced.neighborFinset (G.vertexEquiv i)).val.map χ) := by
  dsimp only
  let G := x.first
  let n := G.distinctVertices.length
  let st := (jointWL1Step x)^[r] (jointWL1Init x)
  let χ := G.induced.refinementColoring (fun _ => ()) r
  rw [List.countP_range_eq_card_filter, Multiset.count_map, Finset.card_def, Finset.filter_val]
  change (Finset.univ.filter fun j : Fin n =>
      (G.adjIndex i.val j.val &&
        decide (st.colorsG.getD j.val 0 = st.colorsG.getD j₀.val 0)) = true).card =
    ((G.induced.neighborFinset (G.vertexEquiv i)).filter
      (fun w => χ (G.vertexEquiv j₀) = χ w)).card
  refine Finset.card_bij (fun (j : Fin n) _ => G.vertexEquiv j)
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hj
      simp only [Finset.mem_filter, mem_neighborFinset, Graph.induced_adj_vertexEquiv]
      exact ⟨hj.1, (ih j₀ j).1 hj.2.symm⟩)
    (fun _ _ _ _ h => G.vertexEquiv.injective h)
    (fun w hw => by
      obtain ⟨j, rfl⟩ := G.vertexEquiv.surjective w
      simp only [Finset.mem_filter, mem_neighborFinset, Graph.induced_adj_vertexEquiv] at hw
      refine ⟨j, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨hw.1, (ih j j₀).2 hw.2.symm⟩)

private theorem jointWL1_colorsG_eq_iff (x : GraphIsomorphismInstance) :
    ∀ (r : ℕ) (i₁ i₂ : Fin x.first.distinctVertices.length),
      ((jointWL1Step x)^[r] (jointWL1Init x)).colorsG.getD i₁.val 0 =
        ((jointWL1Step x)^[r] (jointWL1Init x)).colorsG.getD i₂.val 0 ↔
      x.first.induced.refinementColoring (fun _ => ()) r (x.first.vertexEquiv i₁) =
        x.first.induced.refinementColoring (fun _ => ()) r (x.first.vertexEquiv i₂)
  | 0, i₁, i₂ => by
    dsimp only [Function.iterate_zero_apply, jointWL1Init]
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
      refinementColoring_zero]
    simp only [List.getElem_replicate, true_iff]
    rfl
  | r + 1, i₁, i₂ => by
    rw [Function.iterate_succ_apply', refinementColoring_succ]
    change (jointWL1Step x ((jointWL1Step x)^[r] (jointWL1Init x))).colorsG.getD i₁.val 0 =
        (jointWL1Step x ((jointWL1Step x)^[r] (jointWL1Init x))).colorsG.getD i₂.val 0 ↔
      @Eq (RefinementColor Unit r × Multiset (RefinementColor Unit r))
        (x.first.induced.refineColoring (x.first.induced.refinementColoring (fun _ => ()) r)
          (x.first.vertexEquiv i₁))
        (x.first.induced.refineColoring (x.first.induced.refinementColoring (fun _ => ()) r)
          (x.first.vertexEquiv i₂))
    rw [refineColoring_eq_refineColoring_iff]
    let st := (jointWL1Step x)^[r] (jointWL1Init x)
    let G := x.first
    let n := G.distinctVertices.length
    let χ := G.induced.refinementColoring (fun _ => ()) r
    have ih := jointWL1_colorsG_eq_iff x r
    dsimp only [jointWL1Step]
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_range]
    rw [List.idxOf_inj (wl1Sig_mem_palette x st i₁)]
    unfold wl1Sig
    rw [List.cons.injEq, ih i₁ i₂]
    refine and_congr_right fun _ => ?_
    have hcnt_eq := countP_wl1_eq_count_neighbor_map x r ih
    constructor
    · intro hmap
      rw [Multiset.ext]
      intro col
      by_cases hex : ∃ j₀ : Fin n, χ (G.vertexEquiv j₀) = col
      · obtain ⟨j₀, rfl⟩ := hex
        have hget := congrArg (fun l => l.getD (st.colorsG.getD j₀.val 0) 0) hmap
        have hlen_m (f : ℕ → ℕ) :
            st.colorsG.getD j₀.val 0 <
              ((List.range (n + x.second.distinctVertices.length)).map f).length := by
          simpa only [List.length_map, List.length_range] using jointWL1_colorsG_lt x r j₀
        rw [List.getD_eq_getElem _ _ (hlen_m _), List.getD_eq_getElem _ _ (hlen_m _),
          List.getElem_map, List.getElem_map, List.getElem_range] at hget
        rw [← hcnt_eq i₁ j₀, ← hcnt_eq i₂ j₀]
        exact hget
      · push Not at hex
        have hz (i : Fin n) : Multiset.count col
            ((G.induced.neighborFinset (G.vertexEquiv i)).val.map χ) = 0 := by
          rw [Multiset.count_eq_zero, Multiset.mem_map]
          rintro ⟨w, _, hw⟩
          obtain ⟨j, rfl⟩ := G.vertexEquiv.surjective w
          exact hex j hw
        rw [hz i₁, hz i₂]
    · intro hmset
      refine List.map_congr_left fun k _ => ?_
      by_cases hex : ∃ j₀ : Fin n, st.colorsG.getD j₀.val 0 = k
      · obtain ⟨j₀, rfl⟩ := hex
        change ((List.range n).countP fun v =>
            G.adjIndex i₁.val v && decide (st.colorsG.getD v 0 = st.colorsG.getD j₀.val 0)) = _
        rw [hcnt_eq i₁ j₀, hcnt_eq i₂ j₀]
        exact congrArg (Multiset.count (χ (G.vertexEquiv j₀))) hmset
      · push Not at hex
        have hz (i : Fin n) : ((List.range n).countP fun v =>
            G.adjIndex i.val v && decide (st.colorsG.getD v 0 = k)) = 0 := by
          rw [List.countP_range_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          exact fun _ hjk => hex j hjk
        exact (hz i₁).trans (hz i₂).symm

/-- `jointWL1Final`'s `colorsG` partition coincides with `x.first.induced.stableColoring`. -/
theorem jointWL1Final_colorsG_eq_iff (x : GraphIsomorphismInstance)
    (i₁ i₂ : Fin x.first.distinctVertices.length) :
    (jointWL1Final x).colorsG.getD i₁.val 0 = (jointWL1Final x).colorsG.getD i₂.val 0 ↔
      x.first.induced.stableColoring (fun _ => ()) (x.first.vertexEquiv i₁) =
        x.first.induced.stableColoring (fun _ => ()) (x.first.vertexEquiv i₂) := by
  unfold jointWL1Final
  rw [jointWL1_colorsG_eq_iff]
  have hcard : Fintype.card {v // v ∈ x.first.vertices} ≤
      x.first.distinctVertices.length + x.second.distinctVertices.length := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
    omega
  exact Setoid.ext_iff.1 (x.first.induced.ker_stableColoring (χ₀ := fun _ => ()) hcard)
    (x.first.vertexEquiv i₁) (x.first.vertexEquiv i₂)

/-- Explicit Boolean-sum characterization of holding one `twinAffineEqRow` equation. -/
theorem twinAffineEqRow_holds_iff (G H : Graph) {n : ℕ} (cG cH : List ℕ) (gk tk : ℕ)
    {u₀ u₁ w₀ w₁ : ℕ} (hu₀ : u₀ < n)
    (hTG : classVerts n cG tk = [u₀, u₁]) (hTH : classVerts n cH tk = [w₀, w₁]) (a : List Bool) :
    Cslib.BitString.listDot (twinAffineEqRow G H n cG cH gk tk).coeffs a =
      (twinAffineEqRow G H n cG cH gk tk).rhs ↔
    a.getD u₀ false +
      ∑ v ∈ Finset.univ.filter
          (fun v : Fin n => cG.getD v.val 0 = gk ∧ a.getD (n + v.val) false = true),
        (G.adjIndex v.val u₁ + G.adjIndex ((classVerts n cG gk).headD 0) u₁) =
      (G.adjIndex ((classVerts n cG gk).headD 0) u₁ !=
        H.adjIndex ((classVerts n cH gk).headD 0) w₁) := by
  dsimp only [twinAffineEqRow]
  rw [hTG, hTH]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [listDot_append_left, List.length_map, List.length_range, ← Bool.add_eq_xor]
  have h1 : Cslib.BitString.listDot ((List.range n).map fun i => decide (i = u₀)) a =
      a.getD u₀ false := dot_prefixUnitRow hu₀ a
  have h2 : Cslib.BitString.listDot ((List.range n).map fun v =>
        (classVerts n cG gk).any (fun w => decide (v = w)) &&
          (G.adjIndex v u₁ != G.adjIndex ((classVerts n cG gk).headD 0) u₁)) (a.drop n) =
      ∑ v ∈ Finset.univ.filter
          (fun v : Fin n => cG.getD v.val 0 = gk ∧ a.getD (n + v.val) false = true),
        (G.adjIndex v.val u₁ + G.adjIndex ((classVerts n cG gk).headD 0) u₁) := by
    rw [Cslib.BitString.listDot_eq_sum_getD, Finset.sum_filter]
    refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
    have hi : i.val < n := by simpa using i.isLt
    have hdrop : (a.drop n).getD i.val false = a.getD (n + i.val) false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range,
      classVerts_any_eq_decide hi, hdrop, Bool.mul_eq_and]
    simp only [finCongr_apply, Fin.val_cast]
    by_cases h1 : cG.getD i.val 0 = gk
    · rw [decide_eq_true h1, Bool.true_and]
      cases a.getD (n + i.val) false
      · simp only [h1, Bool.false_eq_true, and_false, ↓reduceIte, Bool.and_false,
          Bool.zero_eq_false]
      · simp only [h1, and_self, ↓reduceIte, Bool.and_true]
        rfl
    · simp only [h1, false_and, ↓reduceIte, decide_false, Bool.false_and, Bool.zero_eq_false]
  rw [h1, h2]

/-- `classVerts` for `jointWL1Final` bijects onto `wl1Class x.first.induced`. -/
theorem classVerts_bij_wl1Class {x : GraphIsomorphismInstance}
    (i : Fin x.first.distinctVertices.length) :
    let G := x.first
    let n := G.distinctVertices.length
    let cG := (jointWL1Final x).colorsG
    let CG := classVerts n cG (cG.getD i.val 0)
    CG.Nodup ∧
      (∀ u, u ∈ CG ↔ ∃ j : Fin n, j.val = u ∧
        G.vertexEquiv j ∈ wl1Class G.induced (G.vertexEquiv i)) ∧
      CG.length = (wl1Class G.induced (G.vertexEquiv i)).card := by
  dsimp only
  let G := x.first
  let n := G.distinctVertices.length
  let cG := (jointWL1Final x).colorsG
  let CG := classVerts n cG (cG.getD i.val 0)
  have hnd : CG.Nodup := List.nodup_range.filter _
  have hmem (u : ℕ) : u ∈ CG ↔ ∃ j : Fin n, j.val = u ∧
      G.vertexEquiv j ∈ wl1Class G.induced (G.vertexEquiv i) := by
    simp only [CG, mem_classVerts_iff, wl1Class, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hu, heq⟩ => ⟨⟨u, hu⟩, rfl, (jointWL1Final_colorsG_eq_iff x ⟨u, hu⟩ i).1 heq⟩,
      fun ⟨j, hj, hcol⟩ => ⟨hj ▸ j.isLt, hj ▸ (jointWL1Final_colorsG_eq_iff x j i).2 hcol⟩⟩
  refine ⟨hnd, hmem, ?_⟩
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun u hu => G.vertexEquiv ⟨u, (mem_classVerts_iff.1
      (List.mem_toFinset.1 hu)).1⟩)
    (fun u hu => by
      obtain ⟨j, hj_eq, hj_mem⟩ := (hmem u).1 (List.mem_toFinset.1 hu)
      rwa [show (⟨u, (mem_classVerts_iff.1 (List.mem_toFinset.1 hu)).1⟩ : Fin n) = j from
        Fin.ext hj_eq.symm])
    (fun _ _ _ _ h => congrArg Fin.val (G.vertexEquiv.injective h))
    (fun w hw => by
      obtain ⟨j, rfl⟩ := G.vertexEquiv.surjective w
      exact ⟨j.val, List.mem_toFinset.2 ((hmem j.val).2 ⟨j, rfl, hw⟩), rfl⟩)

/-- Vertices of the same stable `1`-WL color have equally many neighbors in every `wl1Class`. -/
theorem card_wl1Class_inter_neighborFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₁ v₂ u : V}
    (hcol : G.stableColoring (fun _ => ()) v₁ = G.stableColoring (fun _ => ()) v₂) :
    (wl1Class G u ∩ G.neighborFinset v₁).card = (wl1Class G u ∩ G.neighborFinset v₂).card := by
  have hint (v : V) : (G.neighborFinset v).filter
      (fun y => G.stableColoring (fun _ => ()) y = G.stableColoring (fun _ => ()) u) =
      wl1Class G u ∩ G.neighborFinset v := by
    ext y
    simp [wl1Class, and_comm]
  rw [← hint v₁, ← hint v₂]
  exact isEquitable_iff_card_filter.1
    (G.isEquitable_stableColoring (χ₀ := fun _ => ())) hcol (G.stableColoring (fun _ => ()) u)

/-- Adjacency to a singleton `1`-WL class depends only on the neighbor's stable `1`-WL color. -/
theorem adj_iff_of_stableColoring_eq_of_card_wl1Class_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s u₁ u₂ : V}
    (hs : (wl1Class G s).card = 1)
    (hu : G.stableColoring (fun _ => ()) u₁ = G.stableColoring (fun _ => ()) u₂) :
    G.Adj s u₁ ↔ G.Adj s u₂ := by
  classical
  have hcls : wl1Class G s = {s} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hs
    have hsw : s = w := Finset.mem_singleton.1 (hw ▸ by simp [wl1Class])
    rwa [← hsw] at hw
  have hpos (u : V) : G.Adj s u ↔ 0 < ({s} ∩ G.neighborFinset u).card := by
    simp [Finset.card_pos, Finset.Nonempty, mem_neighborFinset, G.adj_comm]
  rw [hpos u₁, hpos u₂, ← hcls, card_wl1Class_inter_neighborFinset_eq (u := s) hu]

/-- Equal `jointWL1Final` colors on `x.first` give equal `wl1Class` sets in `x.first.induced`. -/
theorem wl1Class_eq_of_colorsG_eq {x : GraphIsomorphismInstance}
    {i j : Fin x.first.distinctVertices.length}
    (h : (jointWL1Final x).colorsG.getD i.val 0 = (jointWL1Final x).colorsG.getD j.val 0) :
    wl1Class x.first.induced (x.first.vertexEquiv i) =
      wl1Class x.first.induced (x.first.vertexEquiv j) := by
  ext y
  simp only [wl1Class, Finset.mem_filter, Finset.mem_univ, true_and,
    (jointWL1Final_colorsG_eq_iff x i j).1 h]

/-- Iterated `𝔽₂`-affine closure inside a gadget class of an `IsTwinAffineResolved` graph. -/
theorem exists_gadget_xor_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsTwinAffineResolved G) {v₀ : V} (hv₀ : IsWL1Gadget G v₀)
    (S : Finset V) (hS : ∀ v ∈ S, G.stableColoring (fun _ => ()) v =
      G.stableColoring (fun _ => ()) v₀) :
    ∃ u : V, G.stableColoring (fun _ => ()) u = G.stableColoring (fun _ => ()) v₀ ∧
      ∀ t, IsWL1Twin G t → (wl1Class G t ∩ G.neighborFinset v₀).card = 1 →
        decide (G.Adj u t) =
          decide (G.Adj v₀ t) + ∑ v ∈ S, (decide (G.Adj v t) + decide (G.Adj v₀ t)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨v₀, rfl, fun _ _ _ => by simp⟩
  | @insert v S hvS ih =>
    obtain ⟨uPrev, hPrev_col, hPrev_adj⟩ := ih fun y hy => hS y (Finset.mem_insert_of_mem hy)
    obtain ⟨u₄, hu₄_col, hu₄_xor⟩ :=
      hG.gadget_affine_closed v₀ v uPrev hv₀ (hS v (Finset.mem_insert_self v S)) hPrev_col
    refine ⟨u₄, hu₄_col, fun t ht hcard => ?_⟩
    rw [hu₄_xor t ht hcard, hPrev_adj t ht hcard, Finset.sum_insert hvS,
      ← Bool.add_eq_xor, ← Bool.add_eq_xor]
    abel

/-- Equitability of a 2-vertex color class `[a, b]` with respect to `adjIndex` counts. -/
theorem twinPair_equitable (K : Graph) {c : List ℕ}
    (hc : ∀ i₁ i₂ : Fin K.distinctVertices.length, c.getD i₁.val 0 = c.getD i₂.val 0 ↔
      K.induced.stableColoring (fun _ => ()) (K.vertexEquiv i₁) =
        K.induced.stableColoring (fun _ => ()) (K.vertexEquiv i₂))
    {k : ℕ} {a b : Fin K.distinctVertices.length} (hab : a ≠ b)
    (hcls : classVerts K.distinctVertices.length c k = [a.val, b.val])
    {v₁ v₂ : Fin K.distinctVertices.length} (hv : c.getD v₁.val 0 = c.getD v₂.val 0) :
    ((K.adjIndex v₁.val a.val).toNat + (K.adjIndex v₁.val b.val).toNat =
      (K.adjIndex v₂.val a.val).toNat + (K.adjIndex v₂.val b.val).toNat) ∧
    (wl1Class K.induced (K.vertexEquiv a) ∩
      K.induced.neighborFinset (K.vertexEquiv v₁)).card =
      (K.adjIndex v₁.val a.val).toNat + (K.adjIndex v₁.val b.val).toNat := by
  have hka : c.getD a.val 0 = k :=
    (mem_classVerts_iff.1 (hcls.symm ▸ List.mem_cons_self ..)).2
  have hpair : wl1Class K.induced (K.vertexEquiv a) = {K.vertexEquiv a, K.vertexEquiv b} := by
    ext z
    obtain ⟨j, rfl⟩ := K.vertexEquiv.surjective z
    have hj_mem : c.getD j.val 0 = k ↔ j.val ∈ [a.val, b.val] := by
      rw [← hcls, mem_classVerts_iff]
      exact ⟨fun h => ⟨j.isLt, h⟩, fun h => h.2⟩
    simp only [wl1Class, Finset.mem_filter, Finset.mem_univ, true_and, ← hc j a, hka, hj_mem,
      List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton,
      K.vertexEquiv.injective.eq_iff, Fin.ext_iff]
  have hcard (v : Fin K.distinctVertices.length) :
      (wl1Class K.induced (K.vertexEquiv a) ∩ K.induced.neighborFinset (K.vertexEquiv v)).card =
      (K.adjIndex v.val a.val).toNat + (K.adjIndex v.val b.val).toNat :=
    hpair.symm ▸ card_pair_inter_neighborFinset K hab
  have heq := card_wl1Class_inter_neighborFinset_eq (u := K.vertexEquiv a) ((hc v₁ v₂).1 hv)
  rw [hcard v₁, hcard v₂] at heq
  exact ⟨heq, hcard v₁⟩

/-- `isTwinColor` on `jointWL1Final` agrees with `IsWL1Twin` on `x.first.induced`. -/
theorem isTwinColor_iff (x : GraphIsomorphismInstance)
    (i : Fin x.first.distinctVertices.length) :
    isTwinColor x.first x.first.distinctVertices.length
      (jointWL1Final x).colorsG ((jointWL1Final x).colorsG.getD i.val 0) = true ↔
      IsWL1Twin x.first.induced (x.first.vertexEquiv i) := by
  obtain ⟨_, hmem, hlen_eq⟩ := classVerts_bij_wl1Class i
  unfold isTwinColor IsWL1Twin
  simp only [Bool.and_eq_true, decide_eq_true_eq, hlen_eq]
  refine and_congr_right fun hcard2 => ?_
  rw [← hlen_eq] at hcard2
  obtain ⟨u₀, u₁, hCG⟩ := List.length_eq_two.1 hcard2
  rw [hCG] at hmem ⊢
  obtain ⟨j₀, rfl, hj0⟩ := (hmem u₀).1 (by simp)
  obtain ⟨j₁, rfl, hj1⟩ := (hmem u₁).1 (by simp)
  have hi_mem : i.val ∈ [j₀.val, j₁.val] := (hmem i.val).2 ⟨i, rfl, by simp [wl1Class]⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, ← Graph.induced_adj_vertexEquiv]
  refine ⟨fun hadj01 => ?_, fun ⟨w, hw, hadj⟩ => ?_⟩
  · rcases List.mem_cons.1 hi_mem with hi0 | hi1
    · exact ⟨x.first.vertexEquiv j₁, hj1, (Fin.ext hi0).symm ▸ hadj01⟩
    · exact ⟨x.first.vertexEquiv j₀, hj0, (Fin.ext (List.mem_singleton.1 hi1)).symm ▸ hadj01.symm⟩
  · obtain ⟨jw, rfl⟩ := x.first.vertexEquiv.surjective w
    have hjw_mem : jw.val ∈ [j₀.val, j₁.val] := (hmem jw.val).2 ⟨jw, rfl, hw⟩
    have hne := x.first.induced.ne_of_adj hadj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_mem hjw_mem
    rcases hi_mem with hi | hi <;> rcases hjw_mem with hjw | hjw
    · exact absurd (congrArg x.first.vertexEquiv (Fin.ext (hi.trans hjw.symm))) hne
    · exact (Fin.ext hi).symm ▸ (Fin.ext hjw).symm ▸ hadj
    · exact (Fin.ext hi).symm ▸ (Fin.ext hjw).symm ▸ hadj.symm
    · exact absurd (congrArg x.first.vertexEquiv (Fin.ext (hi.trans hjw.symm))) hne

/-- `isGadgetColor` on `jointWL1Final` agrees with `IsWL1Gadget` on `x.first.induced`. -/
theorem isGadgetColor_iff (x : GraphIsomorphismInstance)
    (i : Fin x.first.distinctVertices.length) :
    isGadgetColor x.first x.first.distinctVertices.length
      (jointWL1Final x).colorsG ((jointWL1Final x).colorsG.getD i.val 0) = true ↔
      IsWL1Gadget x.first.induced (x.first.vertexEquiv i) := by
  obtain ⟨_, _, hlen_eq⟩ := classVerts_bij_wl1Class i
  unfold isGadgetColor IsWL1Gadget
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, isTwinColor_iff, hlen_eq]

/-- Any non-singleton, non-twin color class containing `i < n` is a gadget color. -/
theorem isGadgetColor_of_len_ne_one_of_not_twin (G : Graph) {n : ℕ}
    {c : List ℕ} {i : ℕ} (hi : i < n)
    (h1 : (classVerts n c (c.getD i 0)).length ≠ 1)
    (ht : isTwinColor G n c (c.getD i 0) ≠ true) :
    isGadgetColor G n c (c.getD i 0) = true := by
  have hpos : 1 ≤ (classVerts n c (c.getD i 0)).length :=
    List.length_pos_of_mem (mem_classVerts_iff.2 ⟨hi, rfl⟩)
  simp only [isGadgetColor, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  exact ⟨by omega, Bool.eq_false_of_not_eq_true ht⟩

end Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset.Internal
