/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TLog.PolyTime.Core
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Primitives.MerkleSplit.PolyTime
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

/-! ### Shared length, digest-origin, and node-branch helpers -/

private theorem length_encList_reverse_tail_reverse_le {α : Type} (enc : α ↪ List Bool)
    (l : List α) : (encList enc l.reverse.tail.reverse).length ≤ (encList enc l).length := by
  have hsub : List.Sublist l.reverse.tail.reverse l := by
    simpa [List.reverse_reverse] using (List.tail_sublist l.reverse).reverse
  exact length_encList_sublist enc hsub

private theorem mth_toBytes_length_le {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly q : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hq : ∀ y : D, (encUInt8List (toBytes y)).length ≤ q.eval (encD y).length)
    (d : Param) (L : List (List UInt8)) :
    (encUInt8List (toBytes (mth (byteHash H d) toBytes L))).length ≤
      q.eval (poly.eval (encParam d).length) := by
  rw [← hash_mthInput (byteHash H d) toBytes L]
  exact (hq _).trans (Polynomial.eval_mono q (hpoly d _))

private theorem leafHashInput_length_le (x : List UInt8) :
    (encUInt8List (leafHashInput x)).length = (encUInt8List x).length + 8 := by
  simp only [leafHashInput, encUInt8List_cons, List.length_append, length_encUInt8]
  omega

private theorem nodeHashInput_length_le {D : Type} {toBytes : D → List UInt8}
    {l r : D} {B : ℕ}
    (hl : (encUInt8List (toBytes l)).length ≤ B) (hr : (encUInt8List (toBytes r)).length ≤ B) :
    (encUInt8List (nodeHashInput toBytes l r)).length ≤ 2 * B + 8 := by
  simp only [nodeHashInput, encUInt8List_cons, encUInt8List_append, List.length_append,
    length_encUInt8]
  omega

private def sumInv {S : Type} (U₁ U₂ : ℕ) (P : S → Prop) :
    Option (List UInt8 × List UInt8) ⊕ S → Prop
  | Sum.inl none => True
  | Sum.inl (some (u, v)) => (encUInt8List u).length ≤ U₁ ∧ (encUInt8List v).length ≤ U₂
  | Sum.inr s => P s

private theorem polyBounded_eval {α : Type*} (enc : α ↪ List Bool) {f : α → ℕ} (p : Polynomial ℕ)
    (hf : PolyBounded (fun x => (enc x).length) f) :
    PolyBounded (fun x => (enc x).length) (fun x => p.eval (f x)) :=
  PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval p) hf

private theorem length_encSum_opt_le {S : Type} (encS : S ↪ List Bool) {P : S → Prop}
    {opt : Option (List UInt8 × List UInt8)} {U₁ U₂ : ℕ}
    (h : sumInv U₁ U₂ P (Sum.inl opt)) :
    (encSum encByteCollisionOption encS (Sum.inl opt)).length ≤ 2 * U₁ + U₂ + 4 := by
  cases opt with
  | none => simp [encSum_inl, encSilentOption_none]
  | some uv =>
    dsimp only [sumInv] at h
    enc_len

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

private theorem nodeCollisionBranch_inv {D S : Type} [DecidableEq D]
    (H : List UInt8 → D) (u v : List UInt8) (next : S)
    (P : S → Prop) (U : ℕ)
    (hu : (encUInt8List u).length ≤ U) (hv : (encUInt8List v).length ≤ U) (hnext : P next) :
    sumInv U U P (if u ≠ v then if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
      else Sum.inr next) := by
  by_cases huv : u ≠ v
  · rw [ite_eq_left huv]
    by_cases hHuv : H u = H v
    · rw [ite_eq_left hHuv]
      exact ⟨hu, hv⟩
    · rw [ite_eq_right hHuv]
      trivial
  · rw [ite_eq_right huv]
    exact hnext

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

private theorem proofNodeBranch_inv {Param D S : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly q : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hq : ∀ y : D, (encUInt8List (toBytes y)).length ≤ q.eval (encD y).length)
    {d : Param} {leaves : List (List UInt8)} {proof : List D}
    {goLeft : Bool} {evalL evalR : Option D} {nextL nextR : S}
    {P : S → Prop} {M U : ℕ}
    (hMp : poly.eval (encParam d).length ≤ M)
    (hMpr : (encList encD proof).length ≤ M)
    (hU : 2 * q.eval M + 8 ≤ U)
    (hevalL : ∀ l', evalL = some l' → (encUInt8List (toBytes l')).length ≤ q.eval M)
    (hevalR : ∀ r', evalR = some r' → (encUInt8List (toBytes r')).length ≤ q.eval M)
    (hnextL : P nextL) (hnextR : P nextR) :
    sumInv U U P (proofNodeBranch (byteHash H d) toBytes leaves proof goLeft
      evalL evalR nextL nextR) := by
  cases hrev : proof.reverse with
  | nil => simp [proofNodeBranch, hrev, sumInv]
  | cons sib revRest =>
    rw [proofNodeBranch_cons (byteHash H d) toBytes leaves proof goLeft
      evalL evalR nextL nextR hrev]
    dsimp only
    have hsib_mem : sib ∈ proof := List.mem_reverse.mp (hrev ▸ List.mem_cons_self ..)
    have hsib_b : (encUInt8List (toBytes sib)).length ≤ q.eval M :=
      (hq sib).trans (Polynomial.eval_mono q
        ((SizedListEncoding.length_elem_le (encA := encD) (encL := encList encD)
          proof sib hsib_mem).trans hMpr))
    have hmth_b : ∀ l : List (List UInt8),
        (encUInt8List (toBytes (mth (byteHash H d) toBytes l))).length ≤ q.eval M := fun l =>
      (mth_toBytes_length_le hpoly hq d l).trans (Polynomial.eval_mono q hMp)
    have hv_le : (encUInt8List (nodeHashInput toBytes
        (mth (byteHash H d) toBytes (leaves.take (largestPowerOfTwoLt leaves.length)))
        (mth (byteHash H d) toBytes (leaves.drop (largestPowerOfTwoLt leaves.length))))).length ≤
        U :=
      (nodeHashInput_length_le (hmth_b _) (hmth_b _)).trans hU
    cases goLeft
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hR : evalR with
      | none => trivial
      | some r' =>
        exact nodeCollisionBranch_inv (byteHash H d) _ _ nextR P U
          ((nodeHashInput_length_le hsib_b (hevalR r' hR)).trans hU) hv_le hnextR
    · simp only [↓reduceIte]
      cases hL : evalL with
      | none => trivial
      | some l' =>
        exact nodeCollisionBranch_inv (byteHash H d) _ _ nextL P U
          ((nodeHashInput_length_le (hevalL l' hL) hsib_b).trans hU) hv_le hnextL

private theorem mthInput_length_le {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly q : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hq : ∀ y : D, (encUInt8List (toBytes y)).length ≤ q.eval (encD y).length)
    (d : Param) (L : List (List UInt8)) :
    (encUInt8List (mthInput (byteHash H d) toBytes L)).length ≤
      (encList encUInt8List L).length + 2 * q.eval (poly.eval (encParam d).length) + 8 := by
  match L with
  | [] => simp [mthInput]
  | [x] =>
    have hx := SizedListEncoding.length_elem_le (encA := encUInt8List)
      (encL := encList encUInt8List)
      [x] x (List.mem_cons_self ..)
    rw [mthInput, leafHashInput_length_le]
    omega
  | x :: y :: rest =>
    have h1 := mth_toBytes_length_le hpoly hq d
      ((x :: y :: rest).take (largestPowerOfTwoLt (x :: y :: rest).length))
    have h2 := mth_toBytes_length_le hpoly hq d
      ((x :: y :: rest).drop (largestPowerOfTwoLt (x :: y :: rest).length))
    exact (nodeHashInput_length_le h1 h2).trans (by omega)

/-! ### Certificate for `extractMthCollision` -/

private structure MthExtIn (Param : Type) where
  param : Param
  firstLeaves : List (List UInt8)
  secondLeaves : List (List UInt8)

private enc_structure encMthExtIn (Param : Type) (encParam : Param ↪ List Bool) :
    MthExtIn Param where
  param : encParam, firstLeaves : (encList encUInt8List), secondLeaves : (encList encUInt8List)

private structure MthExtPair where
  first : List (List UInt8)
  second : List (List UInt8)

private enc_structure encMthExtPair : MthExtPair where
  first : (encList encUInt8List), second : (encList encUInt8List)

private def mthExtStep {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    Option (List UInt8 × List UInt8) ⊕ MthExtPair →
      Option (List UInt8 × List UInt8) ⊕ MthExtPair
  | Sum.inl opt => Sum.inl opt
  | Sum.inr pair =>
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

private theorem mthExtStep_iterate_eq {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ (fuel : ℕ) (pair : MthExtPair), pair.first.length + 1 ≤ fuel →
      (mthExtStep H toBytes)^[fuel] (Sum.inr pair) =
        Sum.inl (extractMthCollision H toBytes pair.first pair.second) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pair h
    omega
  | succ f ih =>
    intro pair hf
    rcases pair with ⟨L₁, L₂⟩
    rw [Function.iterate_succ_apply, mthExtStep, extractMthCollision_eq]
    have hfix : ∀ opt : Option (List UInt8 × List UInt8),
        (mthExtStep H toBytes)^[f] (Sum.inl opt) = Sum.inl opt :=
      fun opt => Function.iterate_fixed rfl f
    by_cases hne : mth H toBytes L₁ ≠ mth H toBytes L₂
    · rw [ite_eq_left hne, ite_eq_left hne, hfix]
    · rw [ite_eq_right hne, ite_eq_right hne]
      by_cases huv : mthInput H toBytes L₁ ≠ mthInput H toBytes L₂
      · rw [ite_eq_left huv, ite_eq_left huv, hfix]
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
          simp [hfix]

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

private theorem computableInPolyTime_mthExtStep {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun p : Param × (Option (List UInt8 × List UInt8) ⊕ MthExtPair) =>
        mthExtStep (byteHash H p.1) toBytes p.2)
      (encProd encParam (encSum encByteCollisionOption encMthExtPair))
      (encSum encByteCollisionOption encMthExtPair) := by
  have hmth1 : ComputableInPolyTime
      (fun q : Param × MthExtPair => mth (byteHash H q.1) toBytes q.2.first)
      (encProd encParam encMthExtPair) encD :=
    computableInPolyTime_mth hH hDlen htoBytes (.fst _ _) (by realize_ppt)
  have hmth2 : ComputableInPolyTime
      (fun q : Param × MthExtPair => mth (byteHash H q.1) toBytes q.2.second)
      (encProd encParam encMthExtPair) encD :=
    computableInPolyTime_mth hH hDlen htoBytes (.fst _ _) (by realize_ppt)
  have hmthIn := computableInPolyTime_mthInput (encParam := encParam) (encD := encD)
    hH hDlen htoBytes
  have hsum : ComputableInPolyTime
      (fun p : Param × (Option (List UInt8 × List UInt8) ⊕ MthExtPair) =>
        p.2.elim Sum.inl fun pair =>
          if mth (byteHash H p.1) toBytes pair.first ≠ mth (byteHash H p.1) toBytes pair.second then
            Sum.inl none
          else
            let u := mthInput (byteHash H p.1) toBytes pair.first
            let v := mthInput (byteHash H p.1) toBytes pair.second
            if u ≠ v then Sum.inl (some (u, v))
            else if 2 ≤ pair.first.length ∧ 2 ≤ pair.second.length then
              let k₁ := largestPowerOfTwoLt pair.first.length
              let k₂ := largestPowerOfTwoLt pair.second.length
              if pair.first.take k₁ ≠ pair.second.take k₂ then
                Sum.inr ⟨pair.first.take k₁, pair.second.take k₂⟩
              else Sum.inr ⟨pair.first.drop k₁, pair.second.drop k₂⟩
            else Sum.inl none)
      (encProd encParam (encSum encByteCollisionOption encMthExtPair))
      (encSum encByteCollisionOption encMthExtPair) := by
    realize_ppt
  exact hsum.of_enc_eq fun ⟨_, st⟩ => by cases st <;> rfl

private theorem computableInPolyTime_extractMthCollision_struct {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : MthExtIn Param =>
        extractMthCollision (byteHash H x.param) toBytes x.firstLeaves x.secondLeaves)
      (encMthExtIn Param encParam) encByteCollisionOption := by
  obtain ⟨poly, hpoly⟩ := hDlen
  obtain ⟨q, hq⟩ := htoBytes.exists_polynomial_eval_length_le Polynomial.X
  simp only [Polynomial.eval_X] at hq
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encMthExtIn Param encParam) (encPar := encParam)
    (encState := encSum encByteCollisionOption encMthExtPair)
    (par := fun x => x.param) (count := fun x => x.firstLeaves.length + 1)
    (init := fun x => Sum.inr ⟨x.firstLeaves, x.secondLeaves⟩)
    (step := fun d => mthExtStep (byteHash H d) toBytes)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_mthExtStep hH ⟨poly, hpoly⟩ htoBytes)
    (fun x _ st => sumInv
      ((encList encUInt8List x.firstLeaves).length +
        2 * q.eval (poly.eval (encParam x.param).length) + 8)
      ((encList encUInt8List x.secondLeaves).length +
        2 * q.eval (poly.eval (encParam x.param).length) + 8)
      (fun p =>
        (encList encUInt8List p.first).length ≤ (encList encUInt8List x.firstLeaves).length ∧
        (encList encUInt8List p.second).length ≤ (encList encUInt8List x.secondLeaves).length) st)
    (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun x _ st _ hinv => by
      cases st with
      | inl _ => exact hinv
      | inr p =>
        dsimp only [sumInv] at hinv
        simp only [mthExtStep]
        split_ifs
        · trivial
        · exact ⟨(mthInput_length_le hpoly hq x.param p.first).trans (by omega),
            (mthInput_length_le hpoly hq x.param p.second).trans (by omega)⟩
        · exact ⟨(length_encList_sublist encUInt8List (List.take_sublist _ _)).trans hinv.1,
            (length_encList_sublist encUInt8List (List.take_sublist _ _)).trans hinv.2⟩
        · exact ⟨(length_encList_sublist encUInt8List (List.drop_sublist _ _)).trans hinv.1,
            (length_encList_sublist encUInt8List (List.drop_sublist _ _)).trans hinv.2⟩
        · trivial)
    (size := fun x => 3 * ((encList encUInt8List x.firstLeaves).length +
      (encList encUInt8List x.secondLeaves).length +
      2 * q.eval (poly.eval (encParam x.param).length) + 8) + 4)
    (by
      growth_poly [polyBounded_eval (encMthExtIn Param encParam) q
        (polyBounded_eval (encMthExtIn Param encParam) poly
          (f := fun x => (encParam x.param).length) (by growth_poly))])
    (fun x _ st _ hinv => by
      cases st with
      | inl opt => exact (length_encSum_opt_le encMthExtPair hinv).trans (by omega)
      | inr p =>
        dsimp only [sumInv] at hinv
        simp only [encSum_inr, List.length_cons, encMthExtPair_apply, length_encProd]
        omega)).1
  have hout : ComputableInPolyTime
      (fun x : MthExtIn Param =>
        ((mthExtStep (byteHash H x.param) toBytes)^[x.firstLeaves.length + 1]
          (Sum.inr ⟨x.firstLeaves, x.secondLeaves⟩)).elim id (fun _ => none))
      (encMthExtIn Param encParam) encByteCollisionOption := by
    have := hiter
    realize_ppt
  exact hout.of_enc_eq fun x => by
    rw [mthExtStep_iterate_eq (byteHash H x.param) toBytes (x.firstLeaves.length + 1)
      ⟨x.firstLeaves, x.secondLeaves⟩ le_rfl]
    rfl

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
  (computableInPolyTime_extractMthCollision_struct hH hDlen htoBytes).comp
    (encMthExtIn_mk_polyTime Param encParam hd hL₁ hL₂)

/-! ### Certificate for `extractInclusionCollision` -/

private structure IncExtParam (Param : Type) where
  param : Param
  leaf' : List UInt8

private enc_structure encIncExtParam (Param : Type) (encParam : Param ↪ List Bool) :
    IncExtParam Param where
  param : encParam, leaf' : encUInt8List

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

private def incExtStep {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaf' : List UInt8) :
    Option (List UInt8 × List UInt8) ⊕ IncExtState D →
      Option (List UInt8 × List UInt8) ⊕ IncExtState D
  | Sum.inl opt => Sum.inl opt
  | Sum.inr st =>
    if st.leaves.length ≤ st.index then Sum.inl none
    else if st.leaves.length = 0 then Sum.inl none
    else if st.leaves.length = 1 then
      let x := st.leaves.headD []
      if leaf' ≠ x ∧ leafHash H leaf' = leafHash H x then
        Sum.inl (some (leafHashInput leaf', leafHashInput x))
      else Sum.inl none
    else incExtBranch H toBytes leaf' st

private theorem incExtStep_iterate_eq {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaf' : List UInt8) :
    ∀ (fuel : ℕ) (st : IncExtState D), st.leaves.length + 1 ≤ fuel →
      (incExtStep H toBytes leaf')^[fuel] (Sum.inr st) =
        Sum.inl (extractInclusionCollision H toBytes st.leaves st.index leaf' st.proof) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st h
    omega
  | succ f ih =>
    intro st hf
    rw [Function.iterate_succ_apply, incExtStep, extractInclusionCollision_eq]
    have hfix : ∀ opt : Option (List UInt8 × List UInt8),
        (incExtStep H toBytes leaf')^[f] (Sum.inl opt) = Sum.inl opt :=
      fun opt => Function.iterate_fixed rfl f
    by_cases hle : st.leaves.length ≤ st.index
    · rw [ite_eq_left hle, ite_eq_left hle, hfix]
    · rw [ite_eq_right hle, ite_eq_right hle]
      rcases st with ⟨leaves, index, proof⟩
      match leaves with
      | [] => simp [hfix]
      | [x] =>
        dsimp only
        change (incExtStep H toBytes leaf')^[f]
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
              exact nodeCollisionStep_iterate_eq (incExtStep H toBytes leaf') hfix H _ v _ _
                (ih ⟨(x :: y :: rest).take _, index, revRest.reverse⟩ (by
                  rw [List.length_take]
                  simp only [List.length_cons] at hlt hf ⊢
                  omega))
          · rw [ite_eq_right hik, ite_eq_right hik]
            cases foldInclusion H toBytes _ _ _ _ with
            | none => exact hfix none
            | some r' =>
              exact nodeCollisionStep_iterate_eq (incExtStep H toBytes leaf') hfix H _ v _ _
                (ih ⟨(x :: y :: rest).drop _, index - _, revRest.reverse⟩ (by
                  rw [List.length_drop]
                  simp only [List.length_cons] at hpos hf ⊢
                  omega))

private theorem computableInPolyTime_incExtStep {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun p : IncExtParam Param × (Option (List UInt8 × List UInt8) ⊕ IncExtState D) =>
        incExtStep (byteHash H p.1.param) toBytes p.1.leaf' p.2)
      (encProd (encIncExtParam Param encParam)
        (encSum encByteCollisionOption (encIncExtState D encD)))
      (encSum encByteCollisionOption (encIncExtState D encD)) := by
  have hleafIn : ComputableInPolyTime leafHashInput encUInt8List encUInt8List :=
    computableInPolyTime_leafHashInput .id'
  have hleafH : ComputableInPolyTime
      (fun p : Param × List UInt8 => leafHash (byteHash H p.1) p.2)
      (encProd encParam encUInt8List) encD :=
    computableInPolyTime_byteHash hH (.fst _ _) (computableInPolyTime_leafHashInput (.snd _ _))
  have hleafQ : ComputableInPolyTime
      (fun q : IncExtParam Param × IncExtState D => leafHash (byteHash H q.1.param) q.1.leaf')
      (encProd (encIncExtParam Param encParam) (encIncExtState D encD)) encD :=
    computableInPolyTime_byteHash hH (by realize_ppt)
      (computableInPolyTime_leafHashInput (by realize_ppt))
  have hbranch : ComputableInPolyTime
      (fun q : IncExtParam Param × IncExtState D =>
        incExtBranch (byteHash H q.1.param) toBytes q.1.leaf' q.2)
      (encProd (encIncExtParam Param encParam) (encIncExtState D encD))
      (encSum encByteCollisionOption (encIncExtState D encD)) :=
    computableInPolyTime_proofNodeBranch hH hDlen htoBytes
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (computableInPolyTime_foldInclusion hH hDlen htoBytes (by realize_ppt) (by realize_ppt)
        (by realize_ppt) hleafQ (by realize_ppt))
      (computableInPolyTime_foldInclusion hH hDlen htoBytes (by realize_ppt) (by realize_ppt)
        (by realize_ppt) hleafQ (by realize_ppt))
      (by realize_ppt) (by realize_ppt)
  have hsum : ComputableInPolyTime
      (fun p : IncExtParam Param × (Option (List UInt8 × List UInt8) ⊕ IncExtState D) =>
        p.2.elim Sum.inl fun st =>
          if st.leaves.length ≤ st.index then Sum.inl none
          else if st.leaves.length = 0 then Sum.inl none
          else if st.leaves.length = 1 then
            let x := st.leaves.headD []
            if p.1.leaf' ≠ x ∧ leafHash (byteHash H p.1.param) p.1.leaf' =
                leafHash (byteHash H p.1.param) x then
              Sum.inl (some (leafHashInput p.1.leaf', leafHashInput x))
            else Sum.inl none
          else incExtBranch (byteHash H p.1.param) toBytes p.1.leaf' st)
      (encProd (encIncExtParam Param encParam)
        (encSum encByteCollisionOption (encIncExtState D encD)))
      (encSum encByteCollisionOption (encIncExtState D encD)) := by
    realize_ppt
  exact hsum.of_enc_eq fun ⟨_, st⟩ => by cases st <;> rfl

private structure IncExtIn (Param D : Type) where
  param : Param
  leaves : List (List UInt8)
  index : ℕ
  forgedLeaf : List UInt8
  proof : List D

private enc_structure encIncExtIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : IncExtIn Param D where
  param : encParam, leaves : (encList encUInt8List), index : encUnary,
  forgedLeaf : encUInt8List, proof : (encList encD)

private theorem incExtStep_inv {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly q : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hq : ∀ y : D, (encUInt8List (toBytes y)).length ≤ q.eval (encD y).length)
    (x : IncExtIn Param D) (st : Option (List UInt8 × List UInt8) ⊕ IncExtState D) :
    let M := poly.eval (encParam x.param).length + (encList encD x.proof).length
    let U := (encUInt8List x.forgedLeaf).length + (encList encUInt8List x.leaves).length +
      2 * q.eval M + 8
    let P := fun s : IncExtState D =>
      (encList encUInt8List s.leaves).length ≤ (encList encUInt8List x.leaves).length ∧
        s.index ≤ x.index ∧ (encList encD s.proof).length ≤ (encList encD x.proof).length
    sumInv U U P st →
      sumInv U U P (incExtStep (byteHash H x.param) toBytes x.forgedLeaf st) := by
  intro M U P hinv
  cases st with
  | inl _ => exact hinv
  | inr s =>
    dsimp only [sumInv, P] at hinv
    simp only [incExtStep]
    by_cases h1 : s.leaves.length ≤ s.index
    · rw [ite_eq_left h1]
      trivial
    · rw [ite_eq_right h1]
      by_cases h0 : s.leaves.length = 0
      · rw [ite_eq_left h0]
        trivial
      · rw [ite_eq_right h0]
        by_cases hlen1 : s.leaves.length = 1
        · rw [ite_eq_left hlen1]
          split_ifs
          · have hxmem : s.leaves.headD [] ∈ s.leaves := by
              cases hl : s.leaves with
              | nil => simp [hl] at hlen1
              | cons _ _ => exact List.mem_cons_self ..
            have hxle := (SizedListEncoding.length_elem_le (encA := encUInt8List)
              (encL := encList encUInt8List) s.leaves _ hxmem).trans hinv.1
            simp only [sumInv, U, leafHashInput_length_le]
            omega
          · trivial
        · rw [ite_eq_right hlen1]
          have hfold_b : ∀ {fn sn : ℕ} {res : D},
              foldInclusion (byteHash H x.param) toBytes fn sn
                (leafHash (byteHash H x.param) x.forgedLeaf) s.proof.reverse.tail.reverse =
                some res → (encUInt8List (toBytes res)).length ≤ q.eval M := by
            intro fn sn res hfl
            rw [foldInclusion_eq_map_snd_foldConsistency
              (fr := leafHash (byteHash H x.param) x.forgedLeaf), Option.map_eq_some_iff] at hfl
            obtain ⟨⟨_, _⟩, hfc, rfl⟩ := hfl
            rcases foldConsistency_snd_mem_or_hash (byteHash H x.param) toBytes _ _ _ _ _ hfc
                with rfl | ⟨_, rfl⟩ <;>
              exact (hq _).trans
                (Polynomial.eval_mono q ((hpoly x.param _).trans (Nat.le_add_right _ _)))
          exact proofNodeBranch_inv hpoly hq (Nat.le_add_right _ _)
            (hinv.2.2.trans (Nat.le_add_left _ _)) (by dsimp only [U, M]; omega)
            (fun _ h => hfold_b h) (fun _ h => hfold_b h)
            ⟨(length_encList_sublist encUInt8List (List.take_sublist _ _)).trans hinv.1, hinv.2.1,
              (length_encList_reverse_tail_reverse_le encD _).trans hinv.2.2⟩
            ⟨(length_encList_sublist encUInt8List (List.drop_sublist _ _)).trans hinv.1,
              (Nat.sub_le _ _).trans hinv.2.1,
              (length_encList_reverse_tail_reverse_le encD _).trans hinv.2.2⟩

private theorem computableInPolyTime_extractInclusionCollision_struct
    {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : IncExtIn Param D =>
        extractInclusionCollision (byteHash H x.param) toBytes
          x.leaves x.index x.forgedLeaf x.proof)
      (encIncExtIn Param encParam D encD) encByteCollisionOption := by
  obtain ⟨poly, hpoly⟩ := hDlen
  obtain ⟨q, hq⟩ := htoBytes.exists_polynomial_eval_length_le Polynomial.X
  simp only [Polynomial.eval_X] at hq
  let M := fun x : IncExtIn Param D =>
    poly.eval (encParam x.param).length + (encList encD x.proof).length
  let U := fun x : IncExtIn Param D =>
    (encUInt8List x.forgedLeaf).length + (encList encUInt8List x.leaves).length +
      2 * q.eval (M x) + 8
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encIncExtIn Param encParam D encD) (encPar := encIncExtParam Param encParam)
    (encState := encSum encByteCollisionOption (encIncExtState D encD))
    (par := fun x => ⟨x.param, x.forgedLeaf⟩) (count := fun x => x.leaves.length + 1)
    (init := fun x => Sum.inr ⟨x.leaves, x.index, x.proof⟩)
    (step := fun par => incExtStep (byteHash H par.param) toBytes par.leaf')
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_incExtStep hH ⟨poly, hpoly⟩ htoBytes)
    (fun x _ st => sumInv (U x) (U x)
      (fun s => (encList encUInt8List s.leaves).length ≤ (encList encUInt8List x.leaves).length ∧
        s.index ≤ x.index ∧ (encList encD s.proof).length ≤ (encList encD x.proof).length) st)
    (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (fun x _ st _ hinv => incExtStep_inv hpoly hq x st hinv)
    (size := fun x => 3 * U x + 2 * (encList encUInt8List x.leaves).length + 2 * x.index +
      (encList encD x.proof).length + 6)
    (by
      dsimp only [U]
      growth_poly [polyBounded_eval (encIncExtIn Param encParam D encD) q (f := M) (by
        dsimp only [M]
        growth_poly [polyBounded_eval (encIncExtIn Param encParam D encD) poly
          (f := fun x => (encParam x.param).length) (by growth_poly)])])
    (fun x _ st _ hinv => by
      cases st with
      | inl opt =>
        exact (length_encSum_opt_le (encIncExtState D encD) hinv).trans (by
          dsimp only [U, M]
          omega)
      | inr s =>
        dsimp only [sumInv] at hinv
        simp only [encSum_inr, List.length_cons, encIncExtState_apply, length_encProd,
          encUnary_apply, List.length_replicate]
        omega)).1
  have hout : ComputableInPolyTime
      (fun x : IncExtIn Param D =>
        ((incExtStep (byteHash H x.param) toBytes x.forgedLeaf)^[x.leaves.length + 1]
          (Sum.inr ⟨x.leaves, x.index, x.proof⟩)).elim id (fun _ => none))
      (encIncExtIn Param encParam D encD) encByteCollisionOption := by
    have := hiter
    realize_ppt
  exact hout.of_enc_eq fun x => by
    rw [incExtStep_iterate_eq (byteHash H x.param) toBytes x.forgedLeaf (x.leaves.length + 1)
      ⟨x.leaves, x.index, x.proof⟩ le_rfl]
    rfl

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
  (computableInPolyTime_extractInclusionCollision_struct hH hDlen htoBytes).comp
    (encIncExtIn_mk_polyTime Param encParam D encD hd hleaves hindex hforged hproof)

/-! ### Certificate for `extractConsistencyCollision` -/

private structure ConsExtParam (Param D : Type) where
  param : Param
  firstRoot : D

private enc_structure encConsExtParam (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : ConsExtParam Param D where
  param : encParam, firstRoot : encD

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

private def consExtStep {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (firstRoot : D) :
    Option (List UInt8 × List UInt8) ⊕ ConsExtState D →
      Option (List UInt8 × List UInt8) ⊕ ConsExtState D
  | Sum.inl opt => Sum.inl opt
  | Sum.inr st =>
    if st.first = 0 ∨ st.leaves.length ≤ st.first then Sum.inl none
    else consExtBranch H toBytes firstRoot st

private theorem consExtStep_iterate_eq {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (firstRoot : D) :
    ∀ (fuel : ℕ) (st : ConsExtState D), st.leaves.length + 1 ≤ fuel →
      (consExtStep H toBytes firstRoot)^[fuel] (Sum.inr st) =
        Sum.inl (extractConsistencySubproofCollision H toBytes st.first st.leaves st.complete
          firstRoot st.proof) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st h
    omega
  | succ f ih =>
    intro st hf
    rw [Function.iterate_succ_apply, consExtStep, extractConsistencySubproofCollision_eq]
    have hfix : ∀ opt : Option (List UInt8 × List UInt8),
        (consExtStep H toBytes firstRoot)^[f] (Sum.inl opt) = Sum.inl opt :=
      fun opt => Function.iterate_fixed rfl f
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
            exact nodeCollisionStep_iterate_eq (consExtStep H toBytes firstRoot) hfix H _ v _ _
              (ih ⟨st.first, st.leaves.take _, st.complete, revRest.reverse⟩ (by
                rw [List.length_take]
                omega))
        · rw [ite_eq_right hmk, ite_eq_right hmk]
          cases evalConsistency H toBytes (st.first - _) _ false firstRoot revRest.reverse with
          | none => exact hfix none
          | some p =>
            exact nodeCollisionStep_iterate_eq (consExtStep H toBytes firstRoot) hfix H _ v _ _
              (ih ⟨st.first - _, st.leaves.drop _, false, revRest.reverse⟩ (by
                rw [List.length_drop]
                omega))

private theorem evalConsistency_snd_mem_or_hash {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (first second : ℕ) (complete : Bool) (firstRoot : D)
    (proof : List D) {a b : D}
    (h : evalConsistency H toBytes first second complete firstRoot proof = some (a, b)) :
    b = firstRoot ∨ b ∈ proof ∨ ∃ w, b = H w := by
  unfold evalConsistency at h
  by_cases h1 : first = 0 ∨ second < first
  · simp [h1] at h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : first = second
    · simp only [h2, ↓reduceIte] at h
      cases complete <;> rcases proof with _ | ⟨c, _ | ⟨_, _⟩⟩ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
          reduceCtorEq] at h
      · exact Or.inr (Or.inl (h.2 ▸ List.mem_cons_self ..))
      · exact Or.inl h.2.symm
    · simp only [h2, ↓reduceIte] at h
      cases hpf : (if (complete && isPowerOfTwo first) = true then firstRoot :: proof
        else proof) with
      | nil =>
        rw [hpf] at h
        cases h
      | cons c rest =>
        rw [hpf] at h
        rcases foldConsistency_snd_mem_or_hash H toBytes rest _ _ c c h with rfl | hw
        · by_cases hcb : (complete && isPowerOfTwo first) = true
          · rw [ite_eq_left hcb] at hpf
            cases hpf
            exact Or.inl rfl
          · rw [ite_eq_right hcb] at hpf
            exact Or.inr (Or.inl (hpf ▸ List.mem_cons_self ..))
        · exact Or.inr (Or.inr hw)

private theorem computableInPolyTime_consExtStep {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun p : ConsExtParam Param D × (Option (List UInt8 × List UInt8) ⊕ ConsExtState D) =>
        consExtStep (byteHash H p.1.param) toBytes p.1.firstRoot p.2)
      (encProd (encConsExtParam Param encParam D encD)
        (encSum encByteCollisionOption (encConsExtState D encD)))
      (encSum encByteCollisionOption (encConsExtState D encD)) := by
  have hbranch : ComputableInPolyTime
      (fun q : ConsExtParam Param D × ConsExtState D =>
        consExtBranch (byteHash H q.1.param) toBytes q.1.firstRoot q.2)
      (encProd (encConsExtParam Param encParam D encD) (encConsExtState D encD))
      (encSum encByteCollisionOption (encConsExtState D encD)) :=
    computableInPolyTime_proofNodeBranch hH hDlen htoBytes
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hsum : ComputableInPolyTime
      (fun p : ConsExtParam Param D × (Option (List UInt8 × List UInt8) ⊕ ConsExtState D) =>
        p.2.elim Sum.inl fun st =>
          if st.first = 0 ∨ st.leaves.length ≤ st.first then Sum.inl none
          else consExtBranch (byteHash H p.1.param) toBytes p.1.firstRoot st)
      (encProd (encConsExtParam Param encParam D encD)
        (encSum encByteCollisionOption (encConsExtState D encD)))
      (encSum encByteCollisionOption (encConsExtState D encD)) := by
    realize_ppt
  exact hsum.of_enc_eq fun ⟨_, st⟩ => by cases st <;> rfl

private structure ConsRootExtIn (Param D : Type) where
  param : Param
  secondLeaves : List (List UInt8)
  first : ℕ
  firstRoot : D
  proof : List D

private enc_structure encConsRootExtIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : ConsRootExtIn Param D where
  param : encParam, secondLeaves : (encList encUInt8List), first : encUnary,
  firstRoot : encD, proof : (encList encD)

private theorem consExtStep_inv {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly q : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hq : ∀ a : D, (encUInt8List (toBytes a)).length ≤ q.eval (encD a).length)
    (x : ConsRootExtIn Param D)
    (st : Option (List UInt8 × List UInt8) ⊕ ConsExtState D)
    (hinv : sumInv
      (2 * q.eval (poly.eval (encParam x.param).length + (encD x.firstRoot).length +
        (encList encD x.proof).length) + 8)
      (2 * q.eval (poly.eval (encParam x.param).length + (encD x.firstRoot).length +
        (encList encD x.proof).length) + 8)
      (fun s : ConsExtState D => s.first ≤ x.first ∧
        (encList encUInt8List s.leaves).length ≤ (encList encUInt8List x.secondLeaves).length ∧
        (encList encD s.proof).length ≤ (encList encD x.proof).length) st) :
    sumInv
      (2 * q.eval (poly.eval (encParam x.param).length + (encD x.firstRoot).length +
        (encList encD x.proof).length) + 8)
      (2 * q.eval (poly.eval (encParam x.param).length + (encD x.firstRoot).length +
        (encList encD x.proof).length) + 8)
      (fun s : ConsExtState D => s.first ≤ x.first ∧
        (encList encUInt8List s.leaves).length ≤ (encList encUInt8List x.secondLeaves).length ∧
        (encList encD s.proof).length ≤ (encList encD x.proof).length)
      (consExtStep (byteHash H x.param) toBytes x.firstRoot st) := by
  let M := poly.eval (encParam x.param).length + (encD x.firstRoot).length +
    (encList encD x.proof).length
  cases st with
  | inl _ => exact hinv
  | inr s =>
    dsimp only [sumInv] at hinv
    simp only [consExtStep]
    split_ifs
    · trivial
    · have hs'_b : ∀ {m n' : ℕ} {c : Bool} {b : D},
          ((evalConsistency (byteHash H x.param) toBytes m n' c x.firstRoot
            s.proof.reverse.tail.reverse).elim none fun p => some p.2) = some b →
          (encUInt8List (toBytes b)).length ≤ q.eval M := by
        intro m n' c b hev
        cases hraw : evalConsistency (byteHash H x.param) toBytes m n' c x.firstRoot
            s.proof.reverse.tail.reverse with
        | none => simp only [hraw, Option.elim_none, reduceCtorEq] at hev
        | some p =>
          simp only [hraw, Option.elim_some, Option.some.injEq] at hev
          subst hev
          rcases evalConsistency_snd_mem_or_hash (byteHash H x.param) toBytes
              _ _ _ _ _ hraw with h0 | hmem | ⟨_, hw⟩
          · rw [h0]
            exact (hq _).trans (Polynomial.eval_mono q (by omega))
          · have hb_le := (SizedListEncoding.length_elem_le (encA := encD)
              (encL := encList encD) _ _ hmem).trans
              ((length_encList_reverse_tail_reverse_le encD _).trans hinv.2.2)
            exact (hq _).trans (Polynomial.eval_mono q (by omega))
          · rw [hw]
            exact (hq _).trans (Polynomial.eval_mono q ((hpoly x.param _).trans (by omega)))
      exact proofNodeBranch_inv hpoly hq (by omega) (hinv.2.2.trans (by omega)) le_rfl
        (fun _ h => hs'_b h) (fun _ h => hs'_b h)
        ⟨hinv.1, (length_encList_sublist encUInt8List (List.take_sublist _ _)).trans hinv.2.1,
          (length_encList_reverse_tail_reverse_le encD _).trans hinv.2.2⟩
        ⟨(Nat.sub_le _ _).trans hinv.1,
          (length_encList_sublist encUInt8List (List.drop_sublist _ _)).trans hinv.2.1,
          (length_encList_reverse_tail_reverse_le encD _).trans hinv.2.2⟩

private theorem computableInPolyTime_extractConsistencyRootCollision_struct
    {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : ConsRootExtIn Param D =>
        extractConsistencyRootCollision (byteHash H x.param) toBytes
          x.secondLeaves x.first x.firstRoot x.proof)
      (encConsRootExtIn Param encParam D encD) encByteCollisionOption := by
  obtain ⟨poly, hpoly⟩ := hDlen
  obtain ⟨q, hq⟩ := htoBytes.exists_polynomial_eval_length_le Polynomial.X
  simp only [Polynomial.eval_X] at hq
  let M := fun x : ConsRootExtIn Param D =>
    poly.eval (encParam x.param).length + (encD x.firstRoot).length + (encList encD x.proof).length
  let U := fun x : ConsRootExtIn Param D => 2 * q.eval (M x) + 8
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encConsRootExtIn Param encParam D encD)
    (encPar := encConsExtParam Param encParam D encD)
    (encState := encSum encByteCollisionOption (encConsExtState D encD))
    (par := fun x => ⟨x.param, x.firstRoot⟩) (count := fun x => x.secondLeaves.length + 1)
    (init := fun x => Sum.inr ⟨x.first, x.secondLeaves, true, x.proof⟩)
    (step := fun par => consExtStep (byteHash H par.param) toBytes par.firstRoot)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_consExtStep hH ⟨poly, hpoly⟩ htoBytes)
    (fun x _ st => sumInv (U x) (U x)
      (fun s => s.first ≤ x.first ∧
        (encList encUInt8List s.leaves).length ≤ (encList encUInt8List x.secondLeaves).length ∧
        (encList encD s.proof).length ≤ (encList encD x.proof).length) st)
    (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (fun x _ st _ hinv => consExtStep_inv hpoly hq x st hinv)
    (size := fun x => 3 * U x + 2 * x.first + 2 * (encList encUInt8List x.secondLeaves).length +
      (encList encD x.proof).length + 10)
    (by
      dsimp only [U]
      growth_poly [polyBounded_eval (encConsRootExtIn Param encParam D encD) q (f := M) (by
        dsimp only [M]
        growth_poly [polyBounded_eval (encConsRootExtIn Param encParam D encD) poly
          (f := fun x => (encParam x.param).length) (by growth_poly)])])
    (fun x _ st _ hinv => by
      cases st with
      | inl opt =>
        exact (length_encSum_opt_le (encConsExtState D encD) hinv).trans (by
          dsimp only [U, M]
          omega)
      | inr s =>
        dsimp only [sumInv] at hinv
        have hbl : (encBool s.complete).length ≤ 1 := by
          cases s.complete <;> simp [encBool_apply]
        simp only [encSum_inr, List.length_cons, encConsExtState_apply, length_encProd,
          encUnary_apply, List.length_replicate]
        omega)).1
  have hout : ComputableInPolyTime
      (fun x : ConsRootExtIn Param D =>
        ((consExtStep (byteHash H x.param) toBytes x.firstRoot)^[x.secondLeaves.length + 1]
          (Sum.inr ⟨x.first, x.secondLeaves, true, x.proof⟩)).elim id (fun _ => none))
      (encConsRootExtIn Param encParam D encD) encByteCollisionOption := by
    have := hiter
    realize_ppt
  exact hout.of_enc_eq fun x => by
    rw [extractConsistencyRootCollision_eq,
      consExtStep_iterate_eq (byteHash H x.param) toBytes x.firstRoot (x.secondLeaves.length + 1)
        ⟨x.first, x.secondLeaves, true, x.proof⟩ le_rfl]
    rfl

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
  (computableInPolyTime_extractConsistencyRootCollision_struct hH hDlen htoBytes).comp
    (encConsRootExtIn_mk_polyTime Param encParam D encD hd hsecond hfirst hfirstRoot hproof)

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
