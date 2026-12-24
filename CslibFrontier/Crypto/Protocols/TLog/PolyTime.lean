/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TLog.PolyTime.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Primitives.MerkleSplit.PolyTime
import CslibFrontier.Crypto.Protocols.Transparency.Common
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-Time Certificates for Transparency-Log Collision Extractors

This module certifies uniform polynomial-time computability (`ComputableInPolyTime`) for the three
deterministic collision extractors of `CslibFrontier.Crypto.Protocols.TLog.MerkleLog` and
`CslibFrontier.Crypto.Protocols.TLog.MerkleLog.Tree`:

* `Cslib.Crypto.Protocols.TLog.computableInPolyTime_extractMthCollision`
* `Cslib.Crypto.Protocols.TLog.computableInPolyTime_extractInclusionCollision`
* `Cslib.Crypto.Protocols.TLog.computableInPolyTime_extractConsistencyCollision`

These certificates equip the probabilistic reductions in
`CslibFrontier.Crypto.Protocols.TLog.Security` with direct `IsPPTOn` efficiency witnesses whenever
`H` and `toBytes` are computable in polynomial time and `H`'s encoded digests are polynomially
bounded in the public parameter length.
-/

public section

namespace Cslib.Crypto.Protocols.TLog

open Cslib.Crypto Turing.MultiTapeTM
open Cslib.Crypto.Protocols.Transparency (stickySumStep stickySumStep_inr
  iterate_stickySumStep_inl computableInPolyTime_stickySumIterate)

/-! ### Shared list-sublist and node-branch helpers -/

private theorem length_encList_reverse_tail_reverse_le {α : Type} (enc : α ↪ List Bool)
    (l : List α) : (encList enc l.reverse.tail.reverse).length ≤ (encList enc l).length := by
  have hsub : List.Sublist l.reverse.tail.reverse l := by
    simpa [List.reverse_reverse] using (List.tail_sublist l.reverse).reverse
  exact length_encList_sublist enc hsub

private theorem nodeCollisionStep_iterate_eq {D S : Type} [DecidableEq D] {f : ℕ}
    (step : Option (List UInt8 × List UInt8) ⊕ S → Option (List UInt8 × List UInt8) ⊕ S)
    (hfix : ∀ opt, step^[f] (Sum.inl opt) = Sum.inl opt)
    (H : List UInt8 → D) (u v : List UInt8) (next : S)
    (recRes : Option (List UInt8 × List UInt8))
    (hrec : step^[f] (Sum.inr next) = Sum.inl recRes) :
    step^[f] (if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
      else Sum.inr next) =
      Sum.inl (if u ≠ v then if H u = H v then some (u, v) else none else recRes) := by
  by_cases huv : u ≠ v
  · rw [ite_eq_left huv, ite_eq_left huv]
    by_cases hHuv : H u = H v
    · rw [ite_eq_left hHuv, ite_eq_left hHuv, hfix]
    · rw [ite_eq_right hHuv, ite_eq_right hHuv, hfix]
  · rw [ite_eq_right huv, ite_eq_right huv, hrec]

private def proofNodeBranch {D S : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaves : List (List UInt8)) (proof : List D)
    (goLeft : Bool) (evalL evalR : Option D) (nextL nextR : S) :
    Option (List UInt8 × List UInt8) ⊕ S :=
  let k := largestPowerOfTwoLt leaves.length
  let rev := proof.reverse
  if rev.length = 0 then Sum.inl none
  else
    let sib := rev.headD (H [])
    let v := nodeHashInput toBytes (mth H toBytes (leaves.take k)) (mth H toBytes (leaves.drop k))
    if goLeft then
      evalL.elim (Sum.inl none) fun l' =>
        let u := nodeHashInput toBytes l' sib
        if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
        else Sum.inr nextL
    else
      evalR.elim (Sum.inl none) fun r' =>
        let u := nodeHashInput toBytes sib r'
        if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
        else Sum.inr nextR

private theorem proofNodeBranch_cons {D S : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaves : List (List UInt8)) (proof : List D)
    (goLeft : Bool) (evalL evalR : Option D) (nextL nextR : S)
    {sib : D} {revRest : List D} (hrev : proof.reverse = sib :: revRest) :
    proofNodeBranch H toBytes leaves proof goLeft evalL evalR nextL nextR =
      let k := largestPowerOfTwoLt leaves.length
      let v := nodeHashInput toBytes (mth H toBytes (leaves.take k))
        (mth H toBytes (leaves.drop k))
      if goLeft then
        match evalL with
        | none => Sum.inl none
        | some l' =>
          let u := nodeHashInput toBytes l' sib
          if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
          else Sum.inr nextL
      else
        match evalR with
        | none => Sum.inl none
        | some r' =>
          let u := nodeHashInput toBytes sib r'
          if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
          else Sum.inr nextR := by
  unfold proofNodeBranch
  rw [hrev, ite_eq_right (by simp : (sib :: revRest).length ≠ 0)]
  cases goLeft
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases evalR <;> rfl
  · simp only [↓reduceIte]
    cases evalL <;> rfl

private theorem proofNodeBranch_eq_inr {D S : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {leaves : List (List UInt8)} {proof : List D}
    {goLeft : Bool} {evalL evalR : Option D} {nextL nextR s' : S}
    (h : proofNodeBranch H toBytes leaves proof goLeft evalL evalR nextL nextR = Sum.inr s') :
    s' = nextL ∨ s' = nextR := by
  unfold proofNodeBranch at h
  by_cases hlen : proof.reverse.length = 0
  · rw [ite_eq_left hlen] at h; cases h
  · rw [ite_eq_right hlen] at h
    cases goLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases evalR with
      | none => cases h
      | some _ =>
        dsimp only [Option.elim_some] at h
        split_ifs at h
        cases h
        exact Or.inr rfl
    · simp only [↓reduceIte] at h
      cases evalL with
      | none => cases h
      | some _ =>
        dsimp only [Option.elim_some] at h
        split_ifs at h
        cases h
        exact Or.inl rfl

private theorem computableInPolyTime_proofNodeBranch {γ Param D S : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {encS : S ↪ List Bool} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {leaves : γ → List (List UInt8)} {proof : γ → List D}
    {goLeft : γ → Bool} {evalL evalR : γ → Option D} {nextL nextR : γ → S}
    (hd : ComputableInPolyTime d encIn encParam)
    (hleaves : ComputableInPolyTime leaves encIn (encList encUInt8List))
    (hproof : ComputableInPolyTime proof encIn (encList encD))
    (hgoLeft : ComputableInPolyTime goLeft encIn encBool)
    (hevalL : ComputableInPolyTime evalL encIn (encSilentOption encD))
    (hevalR : ComputableInPolyTime evalR encIn (encSilentOption encD))
    (hnextL : ComputableInPolyTime nextL encIn encS)
    (hnextR : ComputableInPolyTime nextR encIn encS) :
    ComputableInPolyTime
      (fun x => proofNodeBranch (byteHash H (d x)) toBytes (leaves x) (proof x)
        (goLeft x) (evalL x) (evalR x) (nextL x) (nextR x))
      encIn (encSum encByteCollisionOption encS) := by
  have hnil : ComputableInPolyTime (fun x => byteHash H (d x) []) encIn encD :=
    computableInPolyTime_byteHash hH hd (.const [])
  have hv : ComputableInPolyTime
      (fun x =>
        let k := largestPowerOfTwoLt (leaves x).length
        nodeHashInput toBytes
          (mth (byteHash H (d x)) toBytes ((leaves x).take k))
          (mth (byteHash H (d x)) toBytes ((leaves x).drop k)))
      encIn encUInt8List :=
    computableInPolyTime_nodeHashInput htoBytes
      (computableInPolyTime_mth hH hDlen htoBytes hd (by realize_ppt))
      (computableInPolyTime_mth hH hDlen htoBytes hd (by realize_ppt))
  have hnodeIn : ComputableInPolyTime
      (fun p : D × D => nodeHashInput toBytes p.1 p.2) (encProd encD encD) encUInt8List :=
    computableInPolyTime_nodeHashInput htoBytes (.fst _ _) (.snd _ _)
  have hbyteH : ComputableInPolyTime
      (fun p : Param × List UInt8 => byteHash H p.1 p.2) (encProd encParam encUInt8List) encD :=
    computableInPolyTime_byteHash hH (.fst _ _) (.snd _ _)
  realize_ppt [proofNodeBranch]

/-! ### Certificate for `extractMthCollision` -/

private structure MthExtPair where
  first : List (List UInt8)
  second : List (List UInt8)

private enc_structure encMthExtPair : MthExtPair where
  first : (encList encUInt8List), second : (encList encUInt8List)

private def mthExtBody {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (pair : MthExtPair) :
    Option (List UInt8 × List UInt8) ⊕ MthExtPair :=
  if mth H toBytes pair.first ≠ mth H toBytes pair.second then Sum.inl none
  else
    let u := mthInput H toBytes pair.first
    let v := mthInput H toBytes pair.second
    if u ≠ v then Sum.inl (some (u, v))
    else
      if 2 ≤ pair.first.length ∧ 2 ≤ pair.second.length then
        let k₁ := largestPowerOfTwoLt pair.first.length
        let k₂ := largestPowerOfTwoLt pair.second.length
        if pair.first.take k₁ ≠ pair.second.take k₂ then
          Sum.inr ⟨pair.first.take k₁, pair.second.take k₂⟩
        else Sum.inr ⟨pair.first.drop k₁, pair.second.drop k₂⟩
      else Sum.inl none

private theorem mthExtBody_iterate_eq {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ (fuel : ℕ) (pair : MthExtPair), pair.first.length + 1 ≤ fuel →
      (stickySumStep (mthExtBody H toBytes))^[fuel] (Sum.inr pair) =
        Sum.inl (extractMthCollision H toBytes pair.first pair.second) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pair h
    omega
  | succ f ih =>
    intro pair hf
    rcases pair with ⟨L₁, L₂⟩
    rw [Function.iterate_succ_apply, stickySumStep_inr, mthExtBody, extractMthCollision_eq]
    by_cases hne : mth H toBytes L₁ ≠ mth H toBytes L₂
    · rw [ite_eq_left hne, ite_eq_left hne, iterate_stickySumStep_inl]
    · rw [ite_eq_right hne, ite_eq_right hne]
      by_cases huv : mthInput H toBytes L₁ ≠ mthInput H toBytes L₂
      · rw [ite_eq_left huv, ite_eq_left huv, iterate_stickySumStep_inl]
      · rw [ite_eq_right huv, ite_eq_right huv]
        match L₁, L₂ with
        | x₁ :: y₁ :: rest₁, x₂ :: y₂ :: rest₂ =>
          have h2 : 2 ≤ (x₁ :: y₁ :: rest₁).length ∧ 2 ≤ (x₂ :: y₂ :: rest₂).length := by simp
          have hlt := largestPowerOfTwoLt_lt (by simp : 1 ≤ (x₁ :: y₁ :: rest₁).length)
          have hpos := largestPowerOfTwoLt_pos h2.1
          simp only [h2, and_self, ↓reduceIte]
          split_ifs
          · exact ih ⟨_, _⟩ (by
              rw [List.length_take]
              dsimp only at hf
              omega)
          · exact ih ⟨_, _⟩ (by
              rw [List.length_drop]
              dsimp only at hf
              omega)
        | [], _ | [_], _ | _ :: _ :: _, [] | _ :: _ :: _, [_] =>
          simp [iterate_stickySumStep_inl]

private theorem computableInPolyTime_mthInput {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun p : Param × List (List UInt8) => mthInput (byteHash H p.1) toBytes p.2)
      (encProd encParam (encList encUInt8List)) encUInt8List := by
  have hleafIn : ComputableInPolyTime leafHashInput encUInt8List encUInt8List :=
    computableInPolyTime_leafHashInput .id'
  have hnode : ComputableInPolyTime
      (fun p : Param × List (List UInt8) =>
        nodeHashInput toBytes
          (mth (byteHash H p.1) toBytes (p.2.take (largestPowerOfTwoLt p.2.length)))
          (mth (byteHash H p.1) toBytes (p.2.drop (largestPowerOfTwoLt p.2.length))))
      (encProd encParam (encList encUInt8List)) encUInt8List :=
    computableInPolyTime_nodeHashInput htoBytes
      (computableInPolyTime_mth hH hDlen htoBytes (.fst _ _) (by realize_ppt))
      (computableInPolyTime_mth hH hDlen htoBytes (.fst _ _) (by realize_ppt))
  have hcomp : ComputableInPolyTime
      (fun p : Param × List (List UInt8) =>
        if p.2.length = 0 then ([] : List UInt8)
        else if p.2.length = 1 then leafHashInput (p.2.headD [])
        else
          nodeHashInput toBytes
            (mth (byteHash H p.1) toBytes (p.2.take (largestPowerOfTwoLt p.2.length)))
            (mth (byteHash H p.1) toBytes (p.2.drop (largestPowerOfTwoLt p.2.length))))
      (encProd encParam (encList encUInt8List)) encUInt8List := by
    realize_ppt
  exact hcomp.of_enc_eq fun ⟨_, L⟩ => by
    rcases L with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> rfl

private theorem computableInPolyTime_mthExtBody {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun p : Param × MthExtPair => mthExtBody (byteHash H p.1) toBytes p.2)
      (encProd encParam encMthExtPair) (encSum encByteCollisionOption encMthExtPair) := by
  have _ : ComputableInPolyTime
      (fun q : Param × MthExtPair => mth (byteHash H q.1) toBytes q.2.first)
      (encProd encParam encMthExtPair) encD :=
    computableInPolyTime_mth hH hDlen htoBytes (.fst _ _) (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun q : Param × MthExtPair => mth (byteHash H q.1) toBytes q.2.second)
      (encProd encParam encMthExtPair) encD :=
    computableInPolyTime_mth hH hDlen htoBytes (.fst _ _) (by realize_ppt)
  have _ := computableInPolyTime_mthInput (encParam := encParam) (encD := encD)
    hH hDlen htoBytes
  realize_ppt [mthExtBody]

/-- `extractMthCollision` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`.
-/
@[program_certificate]
theorem computableInPolyTime_extractMthCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {L₁ L₂ : γ → List (List UInt8)}
    (hd : ComputableInPolyTime d encIn encParam)
    (hL₁ : ComputableInPolyTime L₁ encIn (encList encUInt8List))
    (hL₂ : ComputableInPolyTime L₂ encIn (encList encUInt8List)) :
    ComputableInPolyTime
      (fun x => extractMthCollision (byteHash H (d x)) toBytes (L₁ x) (L₂ x))
      encIn encByteCollisionOption :=
  computableInPolyTime_stickySumIterate
    (body := fun par => mthExtBody (byteHash H par) toBytes)
    hd (by realize_ppt : ComputableInPolyTime (fun x => (L₁ x).length + 1) encIn encUnary)
    (encMthExtPair_mk_polyTime hL₁ hL₂) (computableInPolyTime_mthExtBody hH hDlen htoBytes)
    (fun x p =>
      (encList encUInt8List p.first).length ≤ (encList encUInt8List (L₁ x)).length ∧
      (encList encUInt8List p.second).length ≤ (encList encUInt8List (L₂ x)).length)
    (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun _ p _ ⟨h1, h2⟩ hres => by
      unfold mthExtBody at hres
      dsimp only at hres
      split_ifs at hres <;> cases hres
      · exact ⟨(length_encList_sublist encUInt8List (List.take_sublist _ _)).trans h1,
          (length_encList_sublist encUInt8List (List.take_sublist _ _)).trans h2⟩
      · exact ⟨(length_encList_sublist encUInt8List (List.drop_sublist _ _)).trans h1,
          (length_encList_sublist encUInt8List (List.drop_sublist _ _)).trans h2⟩)
    (sizeS := fun x =>
      2 * (encList encUInt8List (L₁ x)).length + 1 + (encList encUInt8List (L₂ x)).length)
    (by growth_poly [hL₁.polyBounded_length, hL₂.polyBounded_length])
    (fun _ _ ⟨h1, h2⟩ => by simp only [encMthExtPair_apply]; enc_len)
    (fun x => mthExtBody_iterate_eq (byteHash H (d x)) toBytes ((L₁ x).length + 1)
      ⟨L₁ x, L₂ x⟩ le_rfl)

/-! ### Certificate for `extractInclusionCollision` -/

private structure IncExtState (D : Type) where
  leaves : List (List UInt8)
  index : ℕ
  proof : List D

private enc_structure encIncExtState (D : Type) (encD : D ↪ List Bool) :
    IncExtState D where
  leaves : (encList encUInt8List), index : encUnary, proof : (encList encD)

private def incExtBranch {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaf' : List UInt8) (st : IncExtState D) :
    Option (List UInt8 × List UInt8) ⊕ IncExtState D :=
  let k := largestPowerOfTwoLt st.leaves.length
  let ps := st.proof.reverse.tail.reverse
  proofNodeBranch H toBytes st.leaves st.proof (decide (st.index < k))
    (foldInclusion H toBytes st.index (k - 1) (leafHash H leaf') ps)
    (foldInclusion H toBytes (st.index - k) (st.leaves.length - k - 1) (leafHash H leaf') ps)
    ⟨st.leaves.take k, st.index, ps⟩
    ⟨st.leaves.drop k, st.index - k, ps⟩

private def incExtBody {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaf' : List UInt8) (st : IncExtState D) :
    Option (List UInt8 × List UInt8) ⊕ IncExtState D :=
  if st.leaves.length ≤ st.index then Sum.inl none
  else if st.leaves.length = 0 then Sum.inl none
  else if st.leaves.length = 1 then
    let x := st.leaves.headD []
    if leaf' ≠ x ∧ leafHash H leaf' = leafHash H x then
      Sum.inl (some (leafHashInput leaf', leafHashInput x))
    else Sum.inl none
  else incExtBranch H toBytes leaf' st

private theorem incExtBody_iterate_eq {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaf' : List UInt8) :
    ∀ (fuel : ℕ) (st : IncExtState D), st.leaves.length + 1 ≤ fuel →
      (stickySumStep (incExtBody H toBytes leaf'))^[fuel] (Sum.inr st) =
        Sum.inl (extractInclusionCollision H toBytes st.leaves st.index leaf' st.proof) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st h
    omega
  | succ f ih =>
    intro st hf
    rw [Function.iterate_succ_apply, stickySumStep_inr, incExtBody, extractInclusionCollision_eq]
    have hfix : ∀ opt : Option (List UInt8 × List UInt8),
        (stickySumStep (incExtBody H toBytes leaf'))^[f] (Sum.inl opt) = Sum.inl opt :=
      iterate_stickySumStep_inl _ f
    by_cases hle : st.leaves.length ≤ st.index
    · rw [ite_eq_left hle, ite_eq_left hle, hfix]
    · rw [ite_eq_right hle, ite_eq_right hle]
      rcases st with ⟨leaves, index, proof⟩
      match leaves with
      | [] => simp [hfix]
      | [x] =>
        dsimp only
        change (stickySumStep (incExtBody H toBytes leaf'))^[f]
            (if leaf' ≠ x ∧ leafHash H leaf' = leafHash H x then
              Sum.inl (some (leafHashInput leaf', leafHashInput x))
            else Sum.inl none) = _
        by_cases hc : leaf' ≠ x ∧ leafHash H leaf' = leafHash H x
        · rw [ite_eq_left hc, ite_eq_left hc, hfix]
        · rw [ite_eq_right hc, ite_eq_right hc, hfix]
      | x :: y :: rest =>
        have hlen0 : (x :: y :: rest).length ≠ 0 := by simp
        have hlen1 : (x :: y :: rest).length ≠ 1 := by simp
        rw [ite_eq_right hlen0, ite_eq_right hlen1]
        have hlt := largestPowerOfTwoLt_lt (by simp : 1 ≤ (x :: y :: rest).length)
        have hpos := largestPowerOfTwoLt_pos (by simp : 2 ≤ (x :: y :: rest).length)
        cases hrev : proof.reverse with
        | nil => simp [incExtBranch, proofNodeBranch, hrev, hfix]
        | cons sib revRest =>
          rw [incExtBranch, proofNodeBranch_cons (hrev := hrev)]
          simp only [hrev, List.tail_cons, decide_eq_true_eq]
          set v := nodeHashInput toBytes
            (mth H toBytes ((x :: y :: rest).take (largestPowerOfTwoLt (x :: y :: rest).length)))
            (mth H toBytes ((x :: y :: rest).drop (largestPowerOfTwoLt (x :: y :: rest).length)))
          by_cases hik : index < largestPowerOfTwoLt (x :: y :: rest).length
          · rw [ite_eq_left hik, ite_eq_left hik]
            cases foldInclusion H toBytes index _ _ _ with
            | none => exact hfix none
            | some l' =>
              exact nodeCollisionStep_iterate_eq _ hfix H _ v _ _
                (ih ⟨(x :: y :: rest).take _, index, revRest.reverse⟩ (by
                  rw [List.length_take]
                  simp only [List.length_cons] at hlt hf ⊢
                  omega))
          · rw [ite_eq_right hik, ite_eq_right hik]
            cases foldInclusion H toBytes _ _ _ _ with
            | none => exact hfix none
            | some r' =>
              exact nodeCollisionStep_iterate_eq _ hfix H _ v _ _
                (ih ⟨(x :: y :: rest).drop _, index - _, revRest.reverse⟩ (by
                  rw [List.length_drop]
                  simp only [List.length_cons] at hpos hf ⊢
                  omega))

private theorem computableInPolyTime_incExtBody {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : (Param × List UInt8) × IncExtState D =>
        incExtBody (byteHash H q.1.1) toBytes q.1.2 q.2)
      (encProd (encProd encParam encUInt8List) (encIncExtState D encD))
      (encSum encByteCollisionOption (encIncExtState D encD)) := by
  have _ : ComputableInPolyTime leafHashInput encUInt8List encUInt8List :=
    computableInPolyTime_leafHashInput .id'
  have _ : ComputableInPolyTime
      (fun p : Param × List UInt8 => leafHash (byteHash H p.1) p.2)
      (encProd encParam encUInt8List) encD :=
    computableInPolyTime_byteHash hH (.fst _ _) (computableInPolyTime_leafHashInput (.snd _ _))
  have hleafQ : ComputableInPolyTime
      (fun q : (Param × List UInt8) × IncExtState D => leafHash (byteHash H q.1.1) q.1.2)
      (encProd (encProd encParam encUInt8List) (encIncExtState D encD)) encD :=
    computableInPolyTime_byteHash hH (by realize_ppt)
      (computableInPolyTime_leafHashInput (by realize_ppt))
  have _ : ComputableInPolyTime
      (fun q : (Param × List UInt8) × IncExtState D =>
        incExtBranch (byteHash H q.1.1) toBytes q.1.2 q.2)
      (encProd (encProd encParam encUInt8List) (encIncExtState D encD))
      (encSum encByteCollisionOption (encIncExtState D encD)) :=
    computableInPolyTime_proofNodeBranch hH hDlen htoBytes
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (computableInPolyTime_foldInclusion hH hDlen htoBytes (by realize_ppt) (by realize_ppt)
        (by realize_ppt) hleafQ (by realize_ppt))
      (computableInPolyTime_foldInclusion hH hDlen htoBytes (by realize_ppt) (by realize_ppt)
        (by realize_ppt) hleafQ (by realize_ppt))
      (by realize_ppt) (by realize_ppt)
  realize_ppt [incExtBody]

/-- `extractInclusionCollision` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`.
-/
@[program_certificate]
theorem computableInPolyTime_extractInclusionCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {leaves : γ → List (List UInt8)} {index : γ → ℕ}
    {forgedLeaf : γ → List UInt8} {proof : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hleaves : ComputableInPolyTime leaves encIn (encList encUInt8List))
    (hindex : ComputableInPolyTime index encIn encUnary)
    (hforged : ComputableInPolyTime forgedLeaf encIn encUInt8List)
    (hproof : ComputableInPolyTime proof encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => extractInclusionCollision (byteHash H (d x)) toBytes
        (leaves x) (index x) (forgedLeaf x) (proof x))
      encIn encByteCollisionOption :=
  computableInPolyTime_stickySumIterate
    (body := fun par => incExtBody (byteHash H par.1) toBytes par.2)
    (hd.prod hforged)
    (by realize_ppt : ComputableInPolyTime (fun x => (leaves x).length + 1) encIn encUnary)
    (encIncExtState_mk_polyTime D encD hleaves hindex hproof)
    (computableInPolyTime_incExtBody hH hDlen htoBytes)
    (fun x s =>
      (encList encUInt8List s.leaves).length ≤ (encList encUInt8List (leaves x)).length ∧
      s.index ≤ index x ∧ (encList encD s.proof).length ≤ (encList encD (proof x)).length)
    (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (fun _ s _ ⟨hl, hi, hp⟩ hres => by
      unfold incExtBody at hres
      by_cases h1 : s.leaves.length ≤ s.index
      · rw [ite_eq_left h1] at hres
        cases hres
      · rw [ite_eq_right h1] at hres
        by_cases h0 : s.leaves.length = 0
        · rw [ite_eq_left h0] at hres
          cases hres
        · rw [ite_eq_right h0] at hres
          by_cases h1' : s.leaves.length = 1
          · rw [ite_eq_left h1'] at hres
            dsimp only at hres
            split_ifs at hres
          · rw [ite_eq_right h1'] at hres
            unfold incExtBranch at hres
            rcases proofNodeBranch_eq_inr hres with rfl | rfl
            · exact ⟨(length_encList_sublist encUInt8List (List.take_sublist _ _)).trans hl, hi,
                (length_encList_reverse_tail_reverse_le encD _).trans hp⟩
            · exact ⟨(length_encList_sublist encUInt8List (List.drop_sublist _ _)).trans hl,
                (Nat.sub_le _ _).trans hi,
                (length_encList_reverse_tail_reverse_le encD _).trans hp⟩)
    (sizeS := fun x =>
      2 * (encList encUInt8List (leaves x)).length + 2 * index x + (encList encD (proof x)).length +
        4)
    (by growth_poly [hleaves.polyBounded_length, hindex.polyBounded_length,
      hproof.polyBounded_length])
    (fun _ _ ⟨hl, hi, hp⟩ => by simp only [encIncExtState_apply]; enc_len)
    (fun x => incExtBody_iterate_eq (byteHash H (d x)) toBytes (forgedLeaf x)
      ((leaves x).length + 1) ⟨leaves x, index x, proof x⟩ le_rfl)

/-! ### Certificate for `extractConsistencyCollision` -/

private structure ConsExtState (D : Type) where
  first : ℕ
  leaves : List (List UInt8)
  complete : Bool
  proof : List D

private enc_structure encConsExtState (D : Type) (encD : D ↪ List Bool) :
    ConsExtState D where
  first : encUnary, leaves : (encList encUInt8List), complete : encBool, proof : (encList encD)

private def consExtBranch {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (firstRoot : D) (st : ConsExtState D) :
    Option (List UInt8 × List UInt8) ⊕ ConsExtState D :=
  let k := largestPowerOfTwoLt st.leaves.length
  let ps := st.proof.reverse.tail.reverse
  proofNodeBranch H toBytes st.leaves st.proof (decide (st.first ≤ k))
    ((evalConsistency H toBytes st.first k st.complete firstRoot ps).elim none fun p => some p.2)
    ((evalConsistency H toBytes (st.first - k) (st.leaves.length - k) false firstRoot ps).elim
      none fun p => some p.2)
    ⟨st.first, st.leaves.take k, st.complete, ps⟩
    ⟨st.first - k, st.leaves.drop k, false, ps⟩

private def consExtBody {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (firstRoot : D) (st : ConsExtState D) :
    Option (List UInt8 × List UInt8) ⊕ ConsExtState D :=
  if st.first = 0 ∨ st.leaves.length ≤ st.first then Sum.inl none
  else consExtBranch H toBytes firstRoot st

private theorem consExtBody_iterate_eq {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (firstRoot : D) :
    ∀ (fuel : ℕ) (st : ConsExtState D), st.leaves.length + 1 ≤ fuel →
      (stickySumStep (consExtBody H toBytes firstRoot))^[fuel] (Sum.inr st) =
        Sum.inl (extractConsistencySubproofCollision H toBytes st.first st.leaves st.complete
          firstRoot st.proof) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st h
    omega
  | succ f ih =>
    intro st hf
    rw [Function.iterate_succ_apply, stickySumStep_inr, consExtBody,
      extractConsistencySubproofCollision_eq]
    have hfix : ∀ opt : Option (List UInt8 × List UInt8),
        (stickySumStep (consExtBody H toBytes firstRoot))^[f] (Sum.inl opt) = Sum.inl opt :=
      iterate_stickySumStep_inl _ f
    by_cases hbad : st.first = 0 ∨ st.leaves.length ≤ st.first
    · rw [ite_eq_left hbad, ite_eq_left hbad, hfix]
    · rw [ite_eq_right hbad, ite_eq_right hbad]
      have hlen : 2 ≤ st.leaves.length := by omega
      have hlt := largestPowerOfTwoLt_lt (by omega : 1 ≤ st.leaves.length)
      have hpos := largestPowerOfTwoLt_pos hlen
      cases hrev : st.proof.reverse with
      | nil => simp [consExtBranch, proofNodeBranch, hrev, hfix]
      | cons sib revRest =>
        rw [consExtBranch, proofNodeBranch_cons (hrev := hrev)]
        simp only [hrev, List.tail_cons, decide_eq_true_eq]
        set v := nodeHashInput toBytes
          (mth H toBytes (st.leaves.take (largestPowerOfTwoLt st.leaves.length)))
          (mth H toBytes (st.leaves.drop (largestPowerOfTwoLt st.leaves.length)))
        by_cases hmk : st.first ≤ largestPowerOfTwoLt st.leaves.length
        · rw [ite_eq_left hmk, ite_eq_left hmk]
          cases evalConsistency H toBytes st.first _ st.complete firstRoot revRest.reverse with
          | none => exact hfix none
          | some p =>
            exact nodeCollisionStep_iterate_eq _ hfix H _ v _ _
              (ih ⟨st.first, st.leaves.take _, st.complete, revRest.reverse⟩ (by
                rw [List.length_take]
                omega))
        · rw [ite_eq_right hmk, ite_eq_right hmk]
          cases evalConsistency H toBytes (st.first - _) _ false firstRoot revRest.reverse with
          | none => exact hfix none
          | some p =>
            exact nodeCollisionStep_iterate_eq _ hfix H _ v _ _
              (ih ⟨st.first - _, st.leaves.drop _, false, revRest.reverse⟩ (by
                rw [List.length_drop]
                omega))

private theorem computableInPolyTime_consExtBody {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : (Param × D) × ConsExtState D =>
        consExtBody (byteHash H q.1.1) toBytes q.1.2 q.2)
      (encProd (encProd encParam encD) (encConsExtState D encD))
      (encSum encByteCollisionOption (encConsExtState D encD)) := by
  have hSnd : ComputableInPolyTime (fun p : Option (D × D) => p.elim none fun q => some q.2)
      (encSilentOption (encProd encD encD)) (encSilentOption encD) := by realize_ppt
  have _ : ComputableInPolyTime
      (fun q : (Param × D) × ConsExtState D => consExtBranch (byteHash H q.1.1) toBytes q.1.2 q.2)
      (encProd (encProd encParam encD) (encConsExtState D encD))
      (encSum encByteCollisionOption (encConsExtState D encD)) :=
    computableInPolyTime_proofNodeBranch hH hDlen htoBytes
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (hSnd.comp (computableInPolyTime_evalConsistency hH hDlen htoBytes (by realize_ppt)
        (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)))
      (hSnd.comp (computableInPolyTime_evalConsistency hH hDlen htoBytes (by realize_ppt)
        (by realize_ppt) (by realize_ppt) (.const false) (by realize_ppt) (by realize_ppt)))
      (by realize_ppt) (by realize_ppt)
  realize_ppt [consExtBody]

private theorem computableInPolyTime_extractConsistencyRootCollision
    {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {secondLeaves : γ → List (List UInt8)} {first : γ → ℕ}
    {firstRoot : γ → D} {proof : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hsecond : ComputableInPolyTime secondLeaves encIn (encList encUInt8List))
    (hfirst : ComputableInPolyTime first encIn encUnary)
    (hfirstRoot : ComputableInPolyTime firstRoot encIn encD)
    (hproof : ComputableInPolyTime proof encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => extractConsistencyRootCollision (byteHash H (d x)) toBytes
        (secondLeaves x) (first x) (firstRoot x) (proof x))
      encIn encByteCollisionOption :=
  computableInPolyTime_stickySumIterate
    (body := fun par : Param × D => consExtBody (byteHash H par.1) toBytes par.2)
    (hd.prod hfirstRoot)
    (by realize_ppt : ComputableInPolyTime (fun x => (secondLeaves x).length + 1) encIn encUnary)
    (encConsExtState_mk_polyTime D encD hfirst hsecond (.const true) hproof)
    (computableInPolyTime_consExtBody hH hDlen htoBytes)
    (fun x s =>
      s.first ≤ first x ∧
      (encList encUInt8List s.leaves).length ≤ (encList encUInt8List (secondLeaves x)).length ∧
      (encList encD s.proof).length ≤ (encList encD (proof x)).length)
    (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (fun _ s _ ⟨hf, hl, hp⟩ hres => by
      unfold consExtBody at hres
      by_cases hbad : s.first = 0 ∨ s.leaves.length ≤ s.first
      · rw [ite_eq_left hbad] at hres
        cases hres
      · rw [ite_eq_right hbad] at hres
        unfold consExtBranch at hres
        rcases proofNodeBranch_eq_inr hres with rfl | rfl
        · exact ⟨hf, (length_encList_sublist encUInt8List (List.take_sublist _ _)).trans hl,
            (length_encList_reverse_tail_reverse_le encD _).trans hp⟩
        · exact ⟨(Nat.sub_le _ _).trans hf,
            (length_encList_sublist encUInt8List (List.drop_sublist _ _)).trans hl,
            (length_encList_reverse_tail_reverse_le encD _).trans hp⟩)
    (sizeS := fun x =>
      2 * first x + 2 * (encList encUInt8List (secondLeaves x)).length +
        (encList encD (proof x)).length + 8)
    (by growth_poly [hfirst.polyBounded_length, hsecond.polyBounded_length,
      hproof.polyBounded_length])
    (fun _ s ⟨hf, hl, hp⟩ => by
      have hbl : (encBool s.complete).length ≤ 1 := by
        cases s.complete <;> simp [encBool_apply]
      simp only [encConsExtState_apply, length_encProd, encUnary_apply, List.length_replicate]
      omega)
    (fun x => by
      rw [extractConsistencyRootCollision_eq]
      exact consExtBody_iterate_eq (byteHash H (d x)) toBytes (firstRoot x)
        ((secondLeaves x).length + 1) ⟨first x, secondLeaves x, true, proof x⟩ le_rfl)

/-- `extractConsistencyCollision` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`.
-/
@[program_certificate]
theorem computableInPolyTime_extractConsistencyCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {L₁ L₂ : γ → List (List UInt8)} {proof : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hL₁ : ComputableInPolyTime L₁ encIn (encList encUInt8List))
    (hL₂ : ComputableInPolyTime L₂ encIn (encList encUInt8List))
    (hproof : ComputableInPolyTime proof encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => extractConsistencyCollision (byteHash H (d x)) toBytes (L₁ x) (L₂ x) (proof x))
      encIn encByteCollisionOption := by
  have hprefix : ComputableInPolyTime (fun x => (L₂ x).take (L₁ x).length)
      encIn (encList encUInt8List) := by realize_ppt
  have hmth₁ := computableInPolyTime_mth hH hDlen htoBytes hd hL₁
  have hmth₂ := computableInPolyTime_mth hH hDlen htoBytes hd hprefix
  have hcond : ComputableInPolyTime
      (fun x => decide (mth (byteHash H (d x)) toBytes (L₁ x) =
        mth (byteHash H (d x)) toBytes ((L₂ x).take (L₁ x).length)))
      encIn encBool := by realize_ppt
  have hmthExt := computableInPolyTime_extractMthCollision hH hDlen htoBytes hd hL₁ hprefix
  have hlen₁ : ComputableInPolyTime (fun x => (L₁ x).length) encIn encUnary := by realize_ppt
  have hrootExt := computableInPolyTime_extractConsistencyRootCollision hH hDlen htoBytes
    hd hL₂ hlen₁ hmth₁ hproof
  exact (hcond.ite hmthExt hrootExt).of_enc_eq fun x => by
    simp only [extractConsistencyCollision_eq, decide_eq_true_eq]

end Cslib.Crypto.Protocols.TLog
