/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.BentleyDominance.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native `MultiTapeTM` Complexity of the Bentley Dominance Engine

Proves encoding bit-length bounds (`length_encDomPoint_le`, `length_encDomPassParams_le`) and
native `Turing.MultiTapeTM.ComputableInOWithOutput` time and space bounds for one complete
`bentleyPass` (`computableInO_bentleyPass`) and for the final leaf tally
(`computableInO_countLeafSorted`).

## Main definitions

* `Cslib.Algorithms.BentleyDominance.passScale`: combined per-pass encoding scale parameter.

## Main results

* `Cslib.Algorithms.BentleyDominance.length_encDomPoint_le`,
  `Cslib.Algorithms.BentleyDominance.length_encDomPassParams_le`: encoded bit-length bounds for
  `DomPoint` and `DomPassParams`.
* `Cslib.Algorithms.BentleyDominance.computableInO_bentleyPass`,
  `Cslib.Algorithms.BentleyDominance.computableInO_countLeafSorted`: native `MultiTapeTM`
  `ComputableInOWithOutput` bounds for one dominance pass and the leaf tally.

## References

* [ImpagliazzoPaturiSchneider2013]: Russell Impagliazzo, Ramamohan Paturi, and Stefan Schneider,
  *A Satisfiability Algorithm for Sparse Depth Two Threshold Circuits*, FOCS 2013, pp. 479–488.
-/

public section

namespace Cslib.Algorithms.BentleyDominance

open Cslib.BitString Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Internal

/-! ### Encoding Size Bounds & Pass Scale -/

/-- Encoded bit-length bound for `DomPoint`. -/
lemma length_encDomPoint_le (p : DomPoint) {Bsub Bcoord Bacc D : ℕ}
    (hsub : p.subId.size ≤ Bsub) (hlen : p.coords.length ≤ D)
    (hc : ∀ c ∈ p.coords, c.natAbs.size ≤ Bcoord) (hacc : p.acc.natAbs.size ≤ Bacc) :
    (encDomPoint p).length ≤ 10 * Bsub + 10 * D * (2 * Bcoord + 3) + 10 * Bacc + 30 := by
  have hcs : (encList encIntBin p.coords).length ≤ D * (2 * Bcoord + 3) :=
    (length_encList_le encIntBin p.coords (b := Bcoord + 1) fun c hcm => by
      rw [length_encIntBin]
      have := hc c hcm
      omega).trans (Nat.mul_le_mul hlen (by omega))
  have hcs' : 2 * (encList encIntBin p.coords).length ≤ 10 * D * (2 * Bcoord + 3) := by nlinarith
  have hbool := encBool_length_le_two p.isRed
  enc_len [encDomPoint_apply, encDomPointFields, length_encNat_eq_size, length_encIntBin]

/-- Encoded bit-length bound for `DomPassParams`. -/
lemma length_encDomPassParams_le (par : DomPassParams) :
    (encDomPassParams par).length ≤
      2 * (encList encIntBin par.topWeights).length + 2 * par.bSub + 2 * par.bCoord +
        par.coordShift.natAbs.size + 10 := by
  enc_len [encDomPassParams_apply, encDomPassParamsFields, length_encIntBin]

/-- Combined scale parameter bounding parameter, element, and log-list-length sizes in one pass. -/
@[expose] def passScale (par : DomPassParams) (pts : List DomPoint) : ℕ :=
  (encDomPassParams par).length + listMax (fun p => (encDomPoint p).length) pts +
    Nat.size (pts.length + 1) + 1

/-! ### Private State Encodings, Scale Helpers, & Step Certificates -/

private enc_structure encRunLenState : RunLenState where
  hasCur : encBool, curId : encNat, curCnt : encNat

private enc_structure encSplitState : SplitState where
  curLen : encNat, pos : encNat

private enc_structure encLeafTallyState : LeafTallyState where
  hasCur : encBool, curId : encNat, seenRed : encNat, total : encNat

private abbrev PassIn := DomPassParams × List DomPoint
private abbrev encPassIn := encProd encDomPassParams (encList encDomPoint)
private abbrev passBox (d : ℕ) (q : PassIn) : ℕ :=
  linearPolyBox (encPassIn q).length q.2.length (passScale q.1 q.2) d
private abbrev runLenStream :=
  streamRun (fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2)
    (fun r => runLenEmit r.1 r.2)
private abbrev splitStream (tw : List ℤ) :=
  streamRun (fun r : SplitState × Sum ℕ DomPoint => splitNext r.1 r.2)
    (fun r => splitEmit tw r.1 r.2)

private lemma subId_size_le_encDomPoint (p : DomPoint) :
    p.subId.size ≤ (encDomPoint p).length := by
  simpa only [length_encNat_eq_size] using encDomPoint_subId_length_le p

private lemma encDomPoint_le_passScale (par : DomPassParams) {pts : List DomPoint} {p : DomPoint}
    (hp : p ∈ pts) : (encDomPoint p).length ≤ passScale par pts := by
  grind [passScale, le_listMax]

private lemma encDomPassParams_le_passScale (par : DomPassParams) (pts : List DomPoint) :
    (encDomPassParams par).length ≤ passScale par pts := by
  grind [passScale]

private lemma size_length_le_passScale (par : DomPassParams) (pts : List DomPoint) :
    Nat.size (pts.length + 1) ≤ passScale par pts := by
  grind [passScale]

private lemma bSub_le_passScale (par : DomPassParams) (pts : List DomPoint) :
    par.bSub ≤ passScale par pts := by
  have := encDomPassParams_bSub_length_le par
  grind [passScale, encUnary_apply, List.length_replicate]

private lemma bCoord_le_passScale (par : DomPassParams) (pts : List DomPoint) :
    par.bCoord ≤ passScale par pts := by
  have := encDomPassParams_bCoord_length_le par
  grind [passScale, encUnary_apply, List.length_replicate]

private lemma bentleySorted_perm (par : DomPassParams) (pts : List DomPoint) :
    (bentleySorted par pts).Perm pts := by
  simpa only [bentleySorted, List.map_map, Function.comp_def, List.map_id'] using
    (perm_radixSortLSB (1 + par.bCoord + par.bSub)
      (pts.map fun p => (domSortKey par p, p))).map Prod.snd

private lemma sorted_mem_le_passScale (par : DomPassParams) (pts : List DomPoint)
    {p : DomPoint} (hp : p ∈ bentleySorted par pts) :
    (encDomPoint p).length ≤ passScale par pts :=
  encDomPoint_le_passScale par ((bentleySorted_perm par pts).subset hp)

private theorem computableInPolyTime_splitEmitPair :
    ComputableInPolyTime
      (fun q : (List ℤ × SplitState) × Sum ℕ DomPoint => splitEmit q.1.1 q.1.2 q.2)
      (encProd (encProd (encList encIntBin) encSplitState) (encSum encNat encDomPoint))
      (encList encDomPoint) := by
  let encR := encProd
    (encProd (encProd (encList encIntBin) encSplitState) (encSum encNat encDomPoint)) encDomPoint
  have hwj : ComputableInPolyTime
      (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint =>
        r.1.1.1.getD r.2.coords.tail.length 0) encR encIntBin :=
    (listGetD (encA := encIntBin) (encL := encList encIntBin) (0 : ℤ)).comp
      (by polytime : ComputableInPolyTime
        (fun r : ((List ℤ × SplitState) × Sum ℕ DomPoint) × DomPoint =>
          (r.1.1.1, r.2.coords.tail.length)) encR (encProd (encList encIntBin) encUnary))
  let gR (q : (List ℤ × SplitState) × Sum ℕ DomPoint) (p : DomPoint) : List DomPoint :=
    if p.coords.isEmpty then [⟨4 * p.subId, p.isRed, [], p.acc⟩]
    else if decide (q.1.2.curLen ≤ 1) then []
    else if decide (q.1.2.pos < q.1.2.curLen >>> 1) then
      if p.isRed then
        [⟨4 * p.subId, true, p.coords, p.acc⟩, ⟨4 * p.subId + 3, true, p.coords.tail, p.acc⟩]
      else
        [⟨4 * p.subId, false, p.coords, p.acc⟩, ⟨4 * p.subId + 2, false, p.coords.tail, p.acc⟩]
    else if p.isRed then
      [⟨4 * p.subId + 1, true, p.coords, p.acc⟩,
       ⟨4 * p.subId + 2, true, p.coords.tail, p.acc + q.1.1.getD p.coords.tail.length 0⟩]
    else
      [⟨4 * p.subId + 1, false, p.coords, p.acc⟩, ⟨4 * p.subId + 3, false, p.coords.tail, p.acc⟩]
  have hisRed : ComputableInPolyTime (fun r : _ × DomPoint => r.2.isRed) encR encBool := by
    polytime
  have hright : ComputableInPolyTime (fun r => gR r.1 r.2) encR (encList encDomPoint) :=
    ((listIsEmpty' encIntBin).comp (by polytime)).ite' (by polytime)
      ((binary_le' (by polytime) (const 1)).ite' (by polytime)
        ((binary_lt' (by polytime) (binary_shiftRight' (by polytime) (const 1))).ite'
          (hisRed.ite' (by polytime) (by polytime))
          (hisRed.ite'
            ((by polytime : ComputableInPolyTime (fun r : _ × DomPoint =>
                (⟨4 * r.2.subId + 1, true, r.2.coords, r.2.acc⟩ : DomPoint)) encR encDomPoint).cons'
              ((encDomPoint_mk_polyTime (by polytime) (by polytime) (by polytime)
                (intBin_add' (by polytime) hwj)).cons' (const [])))
            (by polytime))))
  refine ((ComputableInPolyTime.snd (encProd (encList encIntBin) encSplitState)
      (encSum encNat encDomPoint)).sumElimWithInput (left := fun _ _ => []) (right := gR)
      (const []) hright).of_enc_eq fun ⟨⟨tw, st⟩, x⟩ => congrArg (encList encDomPoint) ?_
  cases x with
  | inl _ => rfl
  | inr p =>
    simp only [Sum.elim_inr, gR, splitEmit]
    cases p.coords with
    | nil => simp
    | cons _ _ =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        decide_eq_true_eq, Nat.shiftRight_one]

/-! ### Streaming Run-Length & Median-Split Complexity -/

private lemma computeRunLengths_go_bounds {M : ℕ} (xs : List (Option DomPoint)) (st : RunLenState)
    (hst : st.curId.size ≤ M) (hxs : ∀ p, some p ∈ xs → p.subId.size ≤ M) :
    (runLenStream st xs).length ≤ xs.length ∧
    (∀ q ∈ runLenStream st xs, q.1.size ≤ M ∧ q.2 ≤ st.curCnt + xs.length) ∧
    (xs.foldl runLenNext st).curId.size ≤ M ∧
    (xs.foldl runLenNext st).curCnt ≤ st.curCnt + xs.length := by
  induction xs generalizing st with
  | nil => simpa [runLenStream, streamRun] using hst
  | cons x xs ih =>
    have hstep : (runLenEmit st x).length ≤ 1 ∧ (∀ q ∈ runLenEmit st x, q = (st.curId, st.curCnt)) ∧
        (runLenNext st x).curId.size ≤ M ∧ (runLenNext st x).curCnt ≤ st.curCnt + 1 := by
      cases x with
      | none =>
        simp only [runLenEmit, runLenNext, Option.elim_none]
        split_ifs <;> simp
      | some p =>
        have := hxs p (List.mem_cons_self ..)
        simp only [runLenEmit, runLenNext, Option.elim_some]
        split_ifs <;> grind
    obtain ⟨hgLen, hgMem, hfId, hfCnt⟩ := ih (runLenNext st x) hstep.2.2.1
      fun p hp => hxs p (List.mem_cons_of_mem _ hp)
    refine ⟨?_, fun q hq => ?_, hfId, ?_⟩
    · simp only [runLenStream, streamRun, List.length_append, List.length_cons] at hgLen ⊢
      omega
    · rw [runLenStream, streamRun, List.mem_append] at hq
      rcases hq with h1 | h2
      · rw [hstep.2.1 q h1]
        exact ⟨hst, by simp⟩
      · obtain ⟨hq1, hq2⟩ := hgMem q h2
        refine ⟨hq1, ?_⟩
        simp only [List.length_cons]
        omega
    · simp only [List.foldl_cons, List.length_cons] at hfCnt ⊢
      omega

private lemma sorted_runLen_bounds (par : DomPassParams) (pts : List DomPoint) :
    (computeRunLengths (bentleySorted par pts)).length ≤ pts.length + 1 ∧
    (∀ q ∈ computeRunLengths (bentleySorted par pts),
      q.1.size ≤ passScale par pts ∧ q.2.size ≤ passScale par pts) ∧
    (∀ j,
      let s := streamState (⟨false, 0, 0⟩ : RunLenState)
        (fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2)
        ((bentleySorted par pts).map some ++ [none]) j
      s.curId.size ≤ passScale par pts ∧ s.curCnt.size ≤ passScale par pts) := by
  have hlen_s := (bentleySorted_perm par pts).length_eq
  have hmem : ∀ p, some p ∈ (bentleySorted par pts).map some ++ [none] →
      p.subId.size ≤ passScale par pts := fun p hp => by
    have : p ∈ bentleySorted par pts := by grind
    exact (subId_size_le_encDomPoint p).trans (sorted_mem_le_passScale par pts this)
  obtain ⟨hlen, hout, _, _⟩ := computeRunLengths_go_bounds
    ((bentleySorted par pts).map some ++ [none]) ⟨false, 0, 0⟩ (Nat.zero_le _) hmem
  refine ⟨by simpa [computeRunLengths, hlen_s] using hlen,
    fun q hq => ⟨(hout q hq).1, (Nat.size_le_size (by simpa [hlen_s] using (hout q hq).2)).trans
      (size_length_le_passScale par pts)⟩, fun j => ?_⟩
  obtain ⟨_, _, hfId, hfCnt⟩ := computeRunLengths_go_bounds
    (((bentleySorted par pts).map some ++ [none]).take j) ⟨false, 0, 0⟩ (Nat.zero_le _)
    fun p hp => hmem p (List.mem_of_mem_take hp)
  have htk : (((bentleySorted par pts).map some ++ [none]).take j).length ≤ pts.length + 1 :=
    (List.length_take .. ▸ Nat.min_le_right _ _).trans (by simp [hlen_s])
  exact ⟨hfId, (Nat.size_le_size (hfCnt.trans (by simpa only [zero_add] using htk))).trans
    (size_length_le_passScale par pts)⟩

private theorem computableInO_computeRunLengths_sorted {dP : ℕ}
    (hpts : ComputableInOWithOutput (fun q : PassIn => bentleySorted q.1 q.2) encPassIn
      (encList encDomPoint) (passBox dP) (passBox dP)) :
    ∃ d, ComputableInOWithOutput (fun q : PassIn => computeRunLengths (bentleySorted q.1 q.2))
      encPassIn (encList (encProd encNat encNat)) (passBox d) (passBox d) := by
  obtain ⟨_, hmap⟩ := computableInO_streamMap_box hpts (optionSome encDomPoint)
    (BigOLe.of_le fun q => (bentleySorted_perm q.1 q.2).length_eq.le)
    ⟨1, fun q p hp => (sorted_mem_le_passScale q.1 q.2 hp).trans (by omega)⟩
  refine computableInO_streamFold_emit_box
    (computableInO_const_box (encIn := encPassIn) (encA := encRunLenState) 0 ⟨false, 0, 0⟩)
    (computableInO_append_box hmap
      (computableInO_const_box (encIn := encPassIn) (encA := encList (encOption encDomPoint))
        0 [none]))
    (next := fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2)
    (emit := fun r : RunLenState × Option DomPoint => runLenEmit r.1 r.2)
    (by polytime [runLenNext]) (by polytime [runLenEmit])
    (fun _ => streamRun_streamEmit (encProd encNat encNat)
      (fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2)
      (fun r => runLenEmit r.1 r.2) ⟨false, 0, 0⟩ _)
    ⟨1, fun q => by simp [(bentleySorted_perm q.1 q.2).length_eq]⟩
    ⟨10, fun q j _ => ?_⟩ ⟨3, fun q o ho => ?_⟩
    ⟨1, fun q => by simpa only [one_mul] using (sorted_runLen_bounds q.1 q.2).1⟩
    ⟨4, fun q r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := (sorted_runLen_bounds q.1 q.2).2.2 j
    have hb := encBool_length_le_two
      (streamState (⟨false, 0, 0⟩ : RunLenState)
        (fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2)
        ((bentleySorted q.1 q.2).map some ++ [none]) j).hasCur
    enc_len [encRunLenState_apply, encRunLenStateFields, length_encNat_eq_size]
  · rcases List.mem_append.mp ho with h1 | h1
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
      have := sorted_mem_le_passScale q.1 q.2 hp
      grind [encOption_some]
    · grind [encOption_none]
  · obtain ⟨h1, h2⟩ := (sorted_runLen_bounds q.1 q.2).2.1 r hr
    enc_len [length_encNat_eq_size]

private lemma splitEmit_item_bound (tw : List ℤ) (st : SplitState) (x : Sum ℕ DomPoint) :
    (splitEmit tw st x).length ≤ 2 ∧
    ∀ p ∈ splitEmit tw st x, (encDomPoint p).length ≤
      2 * (encList encIntBin tw).length + 6 * (encSum encNat encDomPoint x).length + 30 := by
  cases x with
  | inl _ => simp [splitEmit]
  | inr pt =>
    have hlen : (splitEmit tw st (.inr pt)).length ≤ 2 := by
      dsimp only [splitEmit]
      cases pt.coords <;> simp
      split_ifs <;> simp
    refine ⟨hlen, fun p hp => ?_⟩
    obtain ⟨hlo, hhi, hcase⟩ := mem_splitEmit hp
    have hpt_enc : (encDomPoint pt).length ≤ (encSum encNat encDomPoint (.inr pt)).length := by
      enc_len
    have hsub_pt := subId_size_le_encDomPoint pt
    have hacc_pt : pt.acc.natAbs.size + 1 ≤ (encDomPoint pt).length := by
      simpa only [length_encIntBin] using encDomPoint_acc_length_le pt
    have hcs_pt := encDomPoint_coords_length_le pt
    have hs' : p.subId.size ≤ pt.subId.size + 4 := by
      have := (Nat.size_le_size (by omega : p.subId ≤ 4 * pt.subId + 3)).trans
        (Nat.size_add_le_max (4 * pt.subId) 3)
      have := Nat.size_mul_le 4 pt.subId
      have : (4 : ℕ).size = 3 := rfl
      have : (3 : ℕ).size = 2 := rfl
      omega
    have hcs' : (encList encIntBin p.coords).length ≤ (encDomPoint pt).length := by
      rcases hcase with ⟨hcs, _⟩ | ⟨hcs, _, _⟩
      · exact hcs ▸ hcs_pt
      · rw [hcs]
        cases hc : pt.coords with
        | nil => simp
        | cons _ _ =>
          have := hc ▸ hcs_pt
          grind [encList_cons]
    have hw : (tw.getD (pt.coords.length - 1) 0).natAbs.size ≤ (encList encIntBin tw).length := by
      rw [List.getD_eq_getElem?_getD]
      cases h : tw[pt.coords.length - 1]? with
      | none => simp
      | some w =>
        have hwm := length_le_encList_of_mem encIntBin (List.mem_of_getElem? h)
        grind [length_encIntBin]
    have ha' : p.acc.natAbs.size + 1 ≤
        (encList encIntBin tw).length + (encDomPoint pt).length + 2 := by
      have := Int.size_natAbs_add_le pt.acc (tw.getD (pt.coords.length - 1) 0)
      rcases hcase with ⟨_, hacc⟩ | ⟨_, _, hacc | hacc⟩ <;> rw [hacc] <;> omega
    have hb := encBool_length_le_two p.isRed
    have hp_len : (encDomPoint p).length ≤
        2 * p.subId.size + 2 * (encList encIntBin p.coords).length +
          (p.acc.natAbs.size + 1) + 7 := by
      enc_len [encDomPoint_apply, encDomPointFields, length_encNat_eq_size, length_encIntBin]
    omega

private lemma foldl_splitNext_bounds {M : ℕ} (xs : List (Sum ℕ DomPoint)) (tw : List ℤ)
    (st : SplitState) (hst : st.curLen.size ≤ M)
    (hxs : ∀ x ∈ xs, (encSum encNat encDomPoint x).length ≤ M) :
    let f := xs.foldl (fun p x => (p.1, splitNext p.2 x)) (tw, st)
    f.1 = tw ∧ f.2.curLen.size ≤ M ∧ f.2.pos ≤ st.pos + xs.length := by
  induction xs generalizing st with
  | nil => exact ⟨rfl, hst, Nat.le_add_right _ _⟩
  | cons x xs ih =>
    rw [List.foldl_cons, List.length_cons]
    have hx := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ y ∈ xs, (encSum encNat encDomPoint y).length ≤ M := fun y hy =>
      hxs y (List.mem_cons_of_mem _ hy)
    cases x with
    | inl len =>
      have hlen_sz : len.size ≤ M :=
        (by enc_len [length_encNat_eq_size] :
          len.size ≤ (encSum encNat encDomPoint (.inl len)).length).trans hx
      obtain ⟨h1a, h1b, h1c⟩ := ih ⟨len, 0⟩ hlen_sz hxs'
      simp only [splitNext, Sum.elim_inl] at h1c ⊢
      exact ⟨h1a, h1b, by omega⟩
    | inr _ =>
      obtain ⟨h1a, h1b, h1c⟩ := ih ⟨st.curLen, st.pos + 1⟩ hst hxs'
      simp only [splitNext, Sum.elim_inr] at h1c ⊢
      exact ⟨h1a, h1b, by omega⟩

private lemma runSplitStream_bounds {M : ℕ} (tw : List ℤ) (xs : List (Sum ℕ DomPoint))
    (st : SplitState) (hxs : ∀ x ∈ xs, (encSum encNat encDomPoint x).length ≤ M) :
    (splitStream tw st xs).length ≤ 2 * xs.length ∧
    ∀ p ∈ splitStream tw st xs,
      (encDomPoint p).length ≤ 2 * (encList encIntBin tw).length + 6 * M + 30 := by
  induction xs generalizing st with
  | nil => simp [splitStream, streamRun]
  | cons x xs ih =>
    obtain ⟨h1a, h1b⟩ := splitEmit_item_bound tw st x
    have hx := hxs x (List.mem_cons_self ..)
    obtain ⟨h2a, h2b⟩ := ih (splitNext st x) fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [splitStream, streamRun, List.length_append, List.length_cons] at h2a ⊢
      omega
    · rw [splitStream, streamRun, List.mem_append] at hp
      rcases hp with hp1 | hp2
      · have := h1b p hp1
        omega
      · exact h2b p hp2

private lemma encList_runSplitStream_eq_streamEmit (tw : List ℤ) (st : SplitState)
    (xs : List (Sum ℕ DomPoint)) :
    encList encDomPoint (splitStream tw st xs) =
      streamEmit (fun r : (List ℤ × SplitState) × Sum ℕ DomPoint => (r.1.1, splitNext r.1.2 r.2))
        (fun r => encList encDomPoint (splitEmit r.1.1 r.1.2 r.2)) (tw, st) xs := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => simp only [splitStream, streamRun, encList_append, streamEmit, ih]

/-! ### Complete Pass & Leaf-Tally Complexity Theorems -/

private theorem weaken_passScaleBox {β : Type} {encOut : β ↪ List Bool}
    {f : PassIn → β} {d : ℕ}
    (hf : ComputableInOWithOutput f encPassIn encOut (passBox d) (passBox d)) :
    ComputableInOWithOutput f encPassIn encOut
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ (max d 1))
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ (max d 1)) := by
  let D := max d 1
  have hbound : passBox d ≼ fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ D := by
    refine ⟨2 ^ D + 6, fun q => ?_⟩
    set M := passScale q.1 q.2
    have hM1 : 1 ≤ M := by grind [passScale]
    have hlen : (encPassIn q).length ≤ 6 * ((q.2.length + 1) * M) := by
      have hl := length_encList_le encDomPoint q.2 fun p hp =>
        le_listMax (f := fun r => (encDomPoint r).length) hp
      rw [length_encProd]
      dsimp only [M, passScale]
      nlinarith
    have hM_D : M ≤ M ^ D := Nat.le_self_pow (by grind) M
    have hpow : (M + 1) ^ d ≤ 2 ^ D * M ^ D :=
      pow_scale_le_of_pos (by decide) hM1 (le_max_left d 1) (by omega)
    have h1 := hlen.trans (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ hM_D))
    have h2 : (q.2.length + 1) * (M + 1) ^ d ≤ 2 ^ D * ((q.2.length + 1) * M ^ D) :=
      (Nat.mul_le_mul_left _ hpow).trans_eq (by ring)
    have h12 := Nat.add_le_add h1 h2
    rw [← Nat.add_mul, Nat.add_comm 6] at h12
    exact h12.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact hf.weaken hbound hbound

private theorem computableInO_passParams_box :
    ComputableInOWithOutput (fun q : PassIn => q.1) encPassIn encDomPassParams
      (passBox 0) (passBox 0) :=
  (ComputableInOWithOutput.fst encDomPassParams (encList encDomPoint)).weaken
    BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

private theorem computableInO_passField_box {β : Type} {encB : β ↪ List Bool}
    {f : DomPassParams → β}
    (hf : ComputableInOWithOutput f encDomPassParams encB (fun p => (encDomPassParams p).length)
      (fun p => (encDomPassParams p).length)) :
    ComputableInOWithOutput (fun q : PassIn => f q.1) encPassIn encB (passBox 0) (passBox 0) :=
  have hw : (fun q : PassIn => (encPassIn q).length + (encDomPassParams q.1).length) ≼ passBox 0 :=
    ⟨2, fun _ => by enc_len [passBox, linearPolyBox]⟩
  (hf.comp (ComputableInOWithOutput.fst encDomPassParams (encList encDomPoint))).weaken hw hw

private theorem computableInO_passNatPoly_box {f : DomPassParams → ℕ}
    (hf : ComputableInPolyTime f encDomPassParams encNat) :
    ∃ d, ComputableInOWithOutput (fun q : PassIn => f q.1) encPassIn encNat
      (passBox d) (passBox d) :=
  have ⟨d, _, hd⟩ := hf.exists_degree
  ⟨max (max 0 d) 1, computableInO_comp_polyBox computableInO_passParams_box hd.inO
    ⟨1, fun q => by grind [encDomPassParams_le_passScale]⟩⟩

private theorem computableInO_bentleySorted_box :
    ∃ d, ComputableInOWithOutput (fun q : PassIn => bentleySorted q.1 q.2) encPassIn
      (encList encDomPoint) (passBox d) (passBox d) := by
  have hpts_box : ComputableInOWithOutput (fun q : PassIn => q.2) encPassIn (encList encDomPoint)
      (passBox 0) (passBox 0) :=
    (ComputableInOWithOutput.snd encDomPassParams (encList encDomPoint)).weaken
      BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  obtain ⟨_, hkeyed⟩ := computableInO_streamMapWith_box computableInO_passParams_box hpts_box
    (by polytime [domSortKey] : ComputableInPolyTime
      (fun q : DomPassParams × DomPoint => (domSortKey q.1 q.2, q.2))
      (encProd encDomPassParams encDomPoint) (encProd encBits encDomPoint))
    ⟨1, fun q => by grind [encDomPassParams_le_passScale]⟩ (BigOLe.refl _)
    ⟨1, fun q p hp => (encDomPoint_le_passScale q.1 hp).trans (by omega)⟩
  obtain ⟨_, hb1_box⟩ := computableInO_passNatPoly_box
    (by polytime : ComputableInPolyTime
      (fun par : DomPassParams => 1 + par.bCoord + par.bSub) encDomPassParams encNat)
  have hkey_mem (q : PassIn) (r : List Bool × DomPoint)
      (hr : r ∈ q.2.map fun p => (domSortKey q.1 p, p)) :
      (encProd encBits encDomPoint r).length ≤ 8 * (passScale q.1 q.2 + 1) := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    have hp_le := encDomPoint_le_passScale q.1 hp
    have h1 := bSub_le_passScale q.1 q.2
    have h2 := bCoord_le_passScale q.1 q.2
    enc_len [domSortKey, length_lowBits]
  obtain ⟨_, _, hrad⟩ := computableInO_radixSortLSB_box hb1_box hkeyed (BigOLe.refl _)
    ⟨3, fun q => by grind [bSub_le_passScale, bCoord_le_passScale]⟩
    (BigOLe.of_le fun q => by simp) ⟨8, hkey_mem⟩
  obtain ⟨ds, hsnd⟩ := computableInO_streamMap_box hrad
    (ComputableInPolyTime.snd encBits encDomPoint)
    (BigOLe.of_le fun q => by rw [(perm_radixSortLSB _ _).length_eq, List.length_map])
    ⟨8, fun q r hr => hkey_mem q r ((perm_radixSortLSB _ _).subset hr)⟩
  exact ⟨ds, hsnd.of_enc_eq fun _ => rfl⟩

/-- Combined `(key, item)` stream fed into the header-merge `radixSortLSB` in `bentleyPass`. -/
private def bentleyMergeItems (par : DomPassParams) (pts : List DomPoint) :
    List (List Bool × Sum ℕ DomPoint) :=
  ((computeRunLengths (bentleySorted par pts)).map fun r =>
      (false :: BitString.lowBits par.bSub r.1, Sum.inl r.2)) ++
    ((bentleySorted par pts).map fun p =>
      (true :: BitString.lowBits par.bSub p.subId, Sum.inr p))

private lemma bentleyMergeItems_bounds (par : DomPassParams) (pts : List DomPoint) :
    (bentleyMergeItems par pts).length ≤ 2 * (pts.length + 1) ∧
    ∀ x ∈ bentleyMergeItems par pts,
      (encProd encBits (encSum encNat encDomPoint) x).length ≤ 10 * (passScale par pts + 1) := by
  have hperm := bentleySorted_perm par pts
  have hrls := sorted_runLen_bounds par pts
  have hb := bSub_le_passScale par pts
  refine ⟨?_, fun x hx => ?_⟩
  · have h1 := hrls.1
    simp only [bentleyMergeItems, List.length_append, List.length_map, hperm.length_eq]
    omega
  · rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
      have hr2 := (hrls.2.1 r hr).2
      enc_len [length_lowBits, length_encNat_eq_size]
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
      have hp_le := sorted_mem_le_passScale par pts hp
      enc_len [length_lowBits]

private theorem computableInO_bentleyMerged_box :
    ∃ d, ComputableInOWithOutput
      (fun q : PassIn => (radixSortLSB (1 + q.1.bSub) (bentleyMergeItems q.1 q.2)).map Prod.snd)
      encPassIn (encList (encSum encNat encDomPoint)) (passBox d) (passBox d) := by
  have hbSub_box := computableInO_passField_box encDomPassParams_bSub_inO
  obtain ⟨_, hsorted_box⟩ := computableInO_bentleySorted_box
  obtain ⟨_, hrls_box⟩ := computableInO_computeRunLengths_sorted hsorted_box
  have hbSub_W : (fun q : PassIn => (encUnary q.1.bSub).length) ≼ fun q => passScale q.1 q.2 :=
    BigOLe.of_le fun q => (encDomPassParams_bSub_length_le q.1).trans
      (encDomPassParams_le_passScale q.1 q.2)
  obtain ⟨_, hhdr_box⟩ := computableInO_streamMapWith_box hbSub_box hrls_box
    (by polytime : ComputableInPolyTime (fun r : ℕ × (ℕ × ℕ) =>
      (false :: BitString.lowBits r.1 r.2.1, (Sum.inl r.2.2 : Sum ℕ DomPoint)))
      (encProd encUnary (encProd encNat encNat)) (encProd encBits (encSum encNat encDomPoint)))
    hbSub_W ⟨1, fun q => by simpa only [one_mul] using (sorted_runLen_bounds q.1 q.2).1⟩
    ⟨4, fun q r hr => by
      obtain ⟨h1, h2⟩ := (sorted_runLen_bounds q.1 q.2).2.1 r hr
      enc_len [length_encNat_eq_size]⟩
  obtain ⟨_, hpt_box⟩ := computableInO_streamMapWith_box hbSub_box hsorted_box
    (by polytime : ComputableInPolyTime (fun r : ℕ × DomPoint =>
      (true :: BitString.lowBits r.1 r.2.subId, (Sum.inr r.2 : Sum ℕ DomPoint)))
      (encProd encUnary encDomPoint) (encProd encBits (encSum encNat encDomPoint)))
    hbSub_W (BigOLe.of_le fun q => (bentleySorted_perm q.1 q.2).length_eq.le)
    ⟨1, fun q p hp => (sorted_mem_le_passScale q.1 q.2 hp).trans (by omega)⟩
  obtain ⟨_, hb2_box⟩ := computableInO_passNatPoly_box
    (by polytime : ComputableInPolyTime (fun par : DomPassParams => 1 + par.bSub)
      encDomPassParams encNat)
  obtain ⟨_, _, hrad2_box⟩ := computableInO_radixSortLSB_box hb2_box
    (computableInO_append_box hhdr_box hpt_box) (BigOLe.refl _)
    ⟨2, fun q => by grind [bSub_le_passScale]⟩
    ⟨2, fun q => (bentleyMergeItems_bounds q.1 q.2).1⟩
    ⟨10, fun q x hx => (bentleyMergeItems_bounds q.1 q.2).2 x hx⟩
  exact computableInO_streamMap_box hrad2_box
    (ComputableInPolyTime.snd encBits (encSum encNat encDomPoint))
    (BigOLe.of_le (fun q => (perm_radixSortLSB _ _).length_eq.le) |>.trans
      ⟨2, fun q => (bentleyMergeItems_bounds q.1 q.2).1⟩)
    ⟨10, fun q x hx =>
      (bentleyMergeItems_bounds q.1 q.2).2 x ((perm_radixSortLSB _ _).subset hx)⟩

private lemma splitState_len_le {q : PassIn} {xs : List (Sum ℕ DomPoint)}
    (hlen : xs.length ≤ 2 * (q.2.length + 1))
    (hmem : ∀ x ∈ xs, (encSum encNat encDomPoint x).length ≤ 10 * (passScale q.1 q.2 + 1))
    (j : ℕ) :
    (encProd (encList encIntBin) encSplitState
      (streamState (q.1.topWeights, (⟨0, 0⟩ : SplitState))
        (fun r : (List ℤ × SplitState) × Sum ℕ DomPoint => (r.1.1, splitNext r.1.2 r.2))
        xs j)).length ≤ 30 * (passScale q.1 q.2 + 1) := by
  obtain ⟨h1a, h1b, h1c⟩ := foldl_splitNext_bounds (xs.take j) q.1.topWeights ⟨0, 0⟩
    (Nat.zero_le _) fun y hy => hmem y (List.mem_of_mem_take hy)
  set s := (xs.take j).foldl (fun p y => (p.1, splitNext p.2 y)) (q.1.topWeights, ⟨0, 0⟩)
  have htk_len : (xs.take j).length ≤ 4 * (q.2.length + 1) :=
    (List.length_take .. ▸ Nat.min_le_right _ _).trans (by omega)
  have hpos : s.2.pos.size ≤ 3 * (passScale q.1 q.2 + 1) := by
    have h1 := (Nat.size_le_size (h1c.trans (by simpa only [zero_add] using htk_len))).trans
      (Nat.size_mul_le 4 (q.2.length + 1))
    have h4 : (4 : ℕ).size = 3 := rfl
    have hsz := size_length_le_passScale q.1 q.2
    omega
  have ht := (encDomPassParams_topWeights_length_le q.1).trans
    (encDomPassParams_le_passScale q.1 q.2)
  change (encProd (encList encIntBin) encSplitState s).length ≤ _
  enc_len [encSplitState_apply, encSplitStateFields, length_encNat_eq_size, h1a]

/-- Native `MultiTapeTM` complexity of one complete `bentleyPass`. -/
theorem computableInO_bentleyPass :
    ∃ d, ComputableInOWithOutput (fun q : DomPassParams × List DomPoint => bentleyPass q.1 q.2)
      (encProd encDomPassParams (encList encDomPoint)) (encList encDomPoint)
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ d)
      (fun q => (q.2.length + 1) * (passScale q.1 q.2) ^ d) := by
  have htw_box := computableInO_passField_box encDomPassParams_topWeights_inO
  obtain ⟨_, hmerged_box⟩ := computableInO_bentleyMerged_box
  let mFn (q : PassIn) := (radixSortLSB (1 + q.1.bSub) (bentleyMergeItems q.1 q.2)).map Prod.snd
  have hmlen (q : PassIn) : (mFn q).length ≤ 2 * (q.2.length + 1) := by
    simpa only [mFn, List.length_map, (perm_radixSortLSB _ _).length_eq] using
      (bentleyMergeItems_bounds q.1 q.2).1
  have hmmem (q : PassIn) (x : Sum ℕ DomPoint) (hx : x ∈ mFn q) :
      (encSum encNat encDomPoint x).length ≤ 10 * (passScale q.1 q.2 + 1) := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have h1 := (bentleyMergeItems_bounds q.1 q.2).2 y ((perm_radixSortLSB _ _).subset hy)
    have h2 := length_encProd encBits (encSum encNat encDomPoint) y
    omega
  obtain ⟨dfin, hfinal_box⟩ := computableInO_streamFold_emit_box
    (computableInO_prod_box htw_box
      (computableInO_const_box (encIn := encPassIn) (encA := encSplitState) 0 ⟨0, 0⟩))
    hmerged_box (by polytime [splitNext]) computableInPolyTime_splitEmitPair
    (fun q => encList_runSplitStream_eq_streamEmit q.1.topWeights ⟨0, 0⟩ (mFn q))
    ⟨2, hmlen⟩ ⟨30, fun q j _ => splitState_len_le (hmlen q) (hmmem q) j⟩ ⟨10, hmmem⟩
    ⟨4, fun q => by
      have h1 := (runSplitStream_bounds q.1.topWeights (mFn q) ⟨0, 0⟩ (hmmem q)).1
      have h2 := hmlen q
      dsimp only
      omega⟩
    ⟨100, fun q p hp => by
      have h1 := (runSplitStream_bounds q.1.topWeights (mFn q) ⟨0, 0⟩ (hmmem q)).2 p hp
      have ht := (encDomPassParams_topWeights_length_le q.1).trans
        (encDomPassParams_le_passScale q.1 q.2)
      omega⟩
  exact ⟨max dfin 1, weaken_passScaleBox (hfinal_box.of_enc_eq fun _ => rfl)⟩

private lemma foldl_leafTallyStep_bounds {M : ℕ} (xs : List DomPoint) (st : LeafTallyState)
    (hst : st.curId.size ≤ M) (hxs : ∀ p ∈ xs, (encDomPoint p).length ≤ M) :
    let f := xs.foldl leafTallyStep st
    f.curId.size ≤ M ∧ f.seenRed ≤ st.seenRed + xs.length ∧
    f.total ≤ st.total + xs.length * (st.seenRed + xs.length) := by
  induction xs generalizing st with
  | nil => simp [hst]
  | cons p xs ih =>
    rw [List.foldl_cons, List.length_cons]
    have hp_sz : p.subId.size ≤ M :=
      (subId_size_le_encDomPoint p).trans (hxs p (List.mem_cons_self ..))
    have hstep : (leafTallyStep st p).curId = p.subId ∧
        (leafTallyStep st p).seenRed ≤ st.seenRed + 1 ∧
        (leafTallyStep st p).total + xs.length * ((leafTallyStep st p).seenRed + xs.length) ≤
          st.total + (xs.length + 1) * (st.seenRed + (xs.length + 1)) := by
      dsimp only [leafTallyStep]
      cases p.isRed <;> split_ifs <;>
      · dsimp only
        exact ⟨rfl, by omega, by nlinarith⟩
    obtain ⟨h1, h2, h3⟩ := ih (leafTallyStep st p) (hstep.1 ▸ hp_sz)
      fun q hq => hxs q (List.mem_cons_of_mem _ hq)
    exact ⟨h1, by omega, by omega⟩

private lemma leafTally_state_len_le (q : LeafTallyState × List DomPoint) (j : ℕ)
    (_ : j ≤ q.2.length) :
    (encLeafTallyState (streamState q.1 (fun r => leafTallyStep r.1 r.2) q.2 j)).length ≤
      14 * ((encLeafTallyState q.1).length + listMax (fun p => (encDomPoint p).length) q.2 +
        Nat.size (q.2.length + 1) + 1) := by
  have hst_id : q.1.curId.size ≤ (encLeafTallyState q.1).length := by
    simpa only [length_encNat_eq_size] using encLeafTallyState_curId_length_le q.1
  have hst_sr : q.1.seenRed.size ≤ (encLeafTallyState q.1).length := by
    simpa only [length_encNat_eq_size] using encLeafTallyState_seenRed_length_le q.1
  have hst_tot : q.1.total.size ≤ (encLeafTallyState q.1).length := by
    simpa only [length_encNat_eq_size] using encLeafTallyState_total_length_le q.1
  obtain ⟨h1a, h1b, h1c⟩ := foldl_leafTallyStep_bounds
    (M := (encLeafTallyState q.1).length + listMax (fun p => (encDomPoint p).length) q.2)
    (q.2.take j) q.1 (by omega)
    fun p hp => (le_listMax (f := fun r => (encDomPoint r).length)
      (List.mem_of_mem_take hp)).trans (by omega)
  set s := (q.2.take j).foldl leafTallyStep q.1
  have htk_len : (q.2.take j).length ≤ q.2.length := List.length_take .. ▸ Nat.min_le_right _ _
  have hq2_sz := Nat.size_le_size (by omega : q.2.length ≤ q.2.length + 1)
  have hsr_sz : s.seenRed.size ≤ (encLeafTallyState q.1).length + Nat.size (q.2.length + 1) + 1 :=
    ((Nat.size_le_size (h1b.trans (by omega))).trans
      (Nat.size_add_le_max q.1.seenRed q.2.length)).trans (by omega)
  have htot_sz :
      s.total.size ≤ 2 * (encLeafTallyState q.1).length + 3 * Nat.size (q.2.length + 1) + 4 := by
    have hv : s.total ≤ q.1.total + q.2.length * (q.1.seenRed + q.2.length) :=
      h1c.trans (Nat.add_le_add_left (Nat.mul_le_mul htk_len (by omega)) _)
    have := (Nat.size_le_size hv).trans (Nat.size_add_le_max _ _)
    have := Nat.size_mul_le q.2.length (q.1.seenRed + q.2.length)
    have := Nat.size_add_le_max q.1.seenRed q.2.length
    omega
  have hb := encBool_length_le_two s.hasCur
  change (encLeafTallyState s).length ≤ _
  have hs_len : (encLeafTallyState s).length ≤
      2 * s.curId.size + 2 * s.seenRed.size + s.total.size + 7 := by
    enc_len [encLeafTallyState_apply, encLeafTallyStateFields, length_encNat_eq_size]
  omega

/-- Native `MultiTapeTM` complexity of `countLeafSorted` via
`ComputableInOWithOutput.streamFold_pair_final`. -/
theorem computableInO_countLeafSorted :
    ∃ d, ComputableInOWithOutput countLeafSorted (encList encDomPoint) encNat
      (fun pts => (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) ^ d)
      (fun pts => (pts.length + 1) *
        (listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1) + 1) ^ d) := by
  let lMaxL (q : LeafTallyState × List DomPoint) : ℕ :=
    14 * ((encLeafTallyState q.1).length + listMax (fun p => (encDomPoint p).length) q.2 +
      Nat.size (q.2.length + 1) + 1)
  obtain ⟨D, hsf⟩ :=
    ComputableInOWithOutput.streamFold_pair_final
      (by polytime [leafTallyStep] : ComputableInPolyTime
        (fun q : LeafTallyState × DomPoint => leafTallyStep q.1 q.2)
        (encProd encLeafTallyState encDomPoint) encLeafTallyState)
      (by polytime : ComputableInPolyTime LeafTallyState.total encLeafTallyState encNat)
      (lMax := lMaxL) leafTally_state_len_le fun q j hj => by
        grind [le_listMax, List.getElem_mem]
  let s₀ : LeafTallyState := ⟨false, 0, 0, 0⟩
  let W (pts : List DomPoint) :=
    listMax (fun p => (encDomPoint p).length) pts + Nat.size (pts.length + 1)
  have hcomp := (hsf.comp (computableInO_pair_const_id (encS := encLeafTallyState) s₀)).of_enc_eq
    (f := countLeafSorted) fun _ => rfl
  have hlen : (fun pts : List DomPoint => (encList encDomPoint pts).length) ≼
      fun pts => linearPolyBox 0 pts.length (W pts) (max D 1) :=
    BigOLe.encList_linearPolyBox encDomPoint (BigOLe.refl _)
      ⟨1, fun _ _ hp => by grind [le_listMax]⟩ (le_max_right D 1)
  have hlmax : (fun pts => lMaxL (s₀, pts) + 1) ≼ W :=
    ⟨200, fun pts => by
      have hst0 : (encLeafTallyState s₀).length ≤ 12 := by decide
      grind⟩
  exact ⟨max D 1, hcomp.weaken
    (by simpa only [linearPolyBox, zero_add] using
      hlen.add (BigOLe.mul_pow_linearPolyBox ⟨1, fun _ => by omega⟩ hlmax (le_max_left D 1)))
    (by simpa only [linearPolyBox, zero_add] using
      hlen.add (BigOLe.pow_linearPolyBox hlmax (le_max_left D 1)))⟩

end Cslib.Algorithms.BentleyDominance
