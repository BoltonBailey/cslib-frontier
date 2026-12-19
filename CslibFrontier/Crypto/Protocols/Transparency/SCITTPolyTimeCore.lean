/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.Transparency.SCITT
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Core Polynomial-Time Certificates for RFC 9942 SCITT MMR Operations

This module defines canonical encodings (`encMMRPeak`, `encMMRInclusionReceipt`, `encMMRPeakAscent`,
`encMMRConsistencyReceipt`, `encMMRLevelIn`) and certifies uniform polynomial-time computability
(`Turing.MultiTapeTM.ComputableInPolyTime`) for core SCITT MMR primitives and bottom-up evaluators:

* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_mmrPeaks`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRBagCollision`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_mmrPerfectRootFast`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_mmrSubtreePathFast`

Mountain sizes and offsets are evaluated via a capped doubling iterator (`cappedTwoPow`,
`cappedPeakOffset`) bounded by the leaf count, and perfect binary mountain roots and sibling paths
are computed bottom-up level by level (`mmrPerfectRootFast`, `mmrSubtreePathFast`), avoiding any
exponential unary blowup on untrusted heights.

## Main definitions

* `Cslib.Crypto.Protocols.Transparency.encMMRPeak`
* `Cslib.Crypto.Protocols.Transparency.encMMRInclusionReceipt`
* `Cslib.Crypto.Protocols.Transparency.encMMRPeakAscent`
* `Cslib.Crypto.Protocols.Transparency.encMMRConsistencyReceipt`
* `Cslib.Crypto.Protocols.Transparency.MMRLevelIn`
* `Cslib.Crypto.Protocols.Transparency.encMMRLevelIn`
* `Cslib.Crypto.Protocols.Transparency.cappedTwoPow`
* `Cslib.Crypto.Protocols.Transparency.cappedPeakOffset`
* `Cslib.Crypto.Protocols.Transparency.mmrPerfectRootFast`
* `Cslib.Crypto.Protocols.Transparency.mmrSubtreePathFast`

## Main results

* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_mmrPeaks`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRBagCollision`
* `Cslib.Crypto.Protocols.Transparency.mmrPerfectRootFast_eq`
* `Cslib.Crypto.Protocols.Transparency.mmrSubtreePathFast_eq`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_mmrPerfectRootFast`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_mmrSubtreePathFast`
-/

public section

namespace Cslib.Crypto.Protocols.Transparency

open Cslib.Crypto Cslib.Crypto.Protocols.TLog Turing.MultiTapeTM

/-! ### Canonical encodings for SCITT MMR structures -/

/-- Encoding of `MMRPeak D` (height in unary, digest via `encD`). -/
enc_structure encMMRPeak (D : Type) (encD : D ↪ List Bool) : MMRPeak D where
  height : encUnary, digest : encD

/-- Encoding of `MMRInclusionReceipt D`. -/
enc_structure encMMRInclusionReceipt (D : Type) (encD : D ↪ List Bool) :
    MMRInclusionReceipt D where
  peakIndex : encUnary, mountainPath : (encList encD), peaks : (encList (encMMRPeak D encD))

/-- Encoding of `MMRPeakAscent D`. -/
enc_structure encMMRPeakAscent (D : Type) (encD : D ↪ List Bool) : MMRPeakAscent D where
  targetPeakIndex : encUnary, path : (encList encD)

/-- Encoding of `MMRConsistencyReceipt D`. -/
enc_structure encMMRConsistencyReceipt (D : Type) (encD : D ↪ List Bool) :
    MMRConsistencyReceipt D where
  oldPeaks : (encList (encMMRPeak D encD)),
  newPeaks : (encList (encMMRPeak D encD)),
  ascentPaths : (encList (encMMRPeakAscent D encD))

/-! ### Core byte-length and hashing certificates -/

/-- Encoded bit-length bound for `encNatBytes n`. -/
theorem length_encUInt8List_encNatBytes_le (n : ℕ) :
    (encUInt8List (encNatBytes n)).length ≤ 8 * (n + 1) := by
  rw [length_encUInt8List]
  have := length_encNatBytes_le n
  omega

/-- `mmrNodeInput` is computable in polynomial time whenever `toBytes` is. -/
theorem computableInPolyTime_mmrNodeInput {γ D : Type} {encIn : γ ↪ List Bool}
    {encD : D ↪ List Bool} {toBytes : D → List UInt8}
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {h : γ → ℕ} {l r : γ → D}
    (hh : ComputableInPolyTime h encIn encUnary)
    (hl : ComputableInPolyTime l encIn encD)
    (hr : ComputableInPolyTime r encIn encD) :
    ComputableInPolyTime (fun x => mmrNodeInput toBytes (h x) (l x) (r x)) encIn encUInt8List := by
  have _ := computableInPolyTime_encNatBytes.comp hh
  have _ := htoBytes.comp hl
  have _ := htoBytes.comp hr
  realize_ppt [mmrNodeInput]

private theorem computableInPolyTime_mmrNodeHash {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {h : γ → ℕ} {l r : γ → D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hh : ComputableInPolyTime h encIn encUnary)
    (hl : ComputableInPolyTime l encIn encD)
    (hr : ComputableInPolyTime r encIn encD) :
    ComputableInPolyTime (fun x => mmrNodeHash (byteHash H (d x)) toBytes (h x) (l x) (r x))
      encIn encD :=
  computableInPolyTime_byteHash hH hd (computableInPolyTime_mmrNodeInput htoBytes hh hl hr)

private theorem computableInPolyTime_mmrBagNodeInput {γ D : Type} {encIn : γ ↪ List Bool}
    {encD : D ↪ List Bool} {toBytes : D → List UInt8}
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {h : γ → ℕ} {pk acc : γ → D}
    (hh : ComputableInPolyTime h encIn encUnary)
    (hpk : ComputableInPolyTime pk encIn encD)
    (hacc : ComputableInPolyTime acc encIn encD) :
    ComputableInPolyTime (fun x => mmrBagNodeInput toBytes (h x) (pk x) (acc x))
      encIn encUInt8List := by
  have _ := computableInPolyTime_encNatBytes.comp hh
  have _ := htoBytes.comp hpk
  have _ := htoBytes.comp hacc
  realize_ppt [mmrBagNodeInput]

private theorem computableInPolyTime_mmrBagTailInput {γ D : Type} {encIn : γ ↪ List Bool}
    {encD : D ↪ List Bool} {toBytes : D → List UInt8}
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {h : γ → ℕ} {pk : γ → D}
    (hh : ComputableInPolyTime h encIn encUnary)
    (hpk : ComputableInPolyTime pk encIn encD) :
    ComputableInPolyTime (fun x => mmrBagTailInput toBytes (h x) (pk x)) encIn encUInt8List := by
  have _ := computableInPolyTime_encNatBytes.comp hh
  have _ := htoBytes.comp hpk
  realize_ppt [mmrBagTailInput]

/-- Encoded bit-length bound for a `Sum.inl` optional byte collision under `encSum`. -/
theorem length_encSum_opt_le {S : Type} (encS : S ↪ List Bool)
    {opt : Option (List UInt8 × List UInt8)} {U : ℕ}
    (h : match opt with
      | none => True
      | some (u, v) => (encUInt8List u).length ≤ U ∧ (encUInt8List v).length ≤ U) :
    (encSum encByteCollisionOption encS (Sum.inl opt)).length ≤ 3 * U + 4 := by
  rw [encSum_inl, List.length_cons]
  have := length_encByteCollisionOption_le h
  omega

/-! ### Capped power-of-two helper and peak-offset certificate -/

private def cappedTwoPowStep (bound k : ℕ) : ℕ :=
  if 2 * k ≤ bound then 2 * k else bound

/-- Capped power-of-two helper computing `min (2 ^ h) bound` in `h` steps without exponential
unary blowup on untrusted heights. -/
def cappedTwoPow (h bound : ℕ) : ℕ :=
  (cappedTwoPowStep bound)^[h] (min 1 bound)

private theorem cappedTwoPow_le (h bound : ℕ) : cappedTwoPow h bound ≤ bound := by
  unfold cappedTwoPow
  induction h with
  | zero => exact Nat.min_le_right 1 bound
  | succ h ih =>
    rw [Function.iterate_succ_apply', cappedTwoPowStep]
    split_ifs <;> omega

/-- `cappedTwoPow h bound = 2 ^ h` whenever `2 ^ h ≤ bound`. -/
theorem cappedTwoPow_eq {h bound : ℕ} (hle : 2 ^ h ≤ bound) :
    cappedTwoPow h bound = 2 ^ h := by
  unfold cappedTwoPow
  induction h with
  | zero =>
    have h1 : 1 ≤ bound := by simpa using hle
    simp [Nat.min_eq_left h1]
  | succ h ih =>
    have hprev : 2 ^ h ≤ bound := le_trans (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ h)) hle
    rw [Function.iterate_succ_apply', ih hprev, cappedTwoPowStep, ← Nat.pow_succ', ite_eq_left hle]

/-- `cappedTwoPow` is computable in polynomial time on unary inputs. -/
theorem computableInPolyTime_cappedTwoPow :
    ComputableInPolyTime (fun p : ℕ × ℕ => cappedTwoPow p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  refine (ComputableInPolyTime.iterateWith_spec
    (encIn := encProd encUnary encUnary) (encPar := encUnary) (encState := encUnary)
    (par := fun p => p.2) (count := fun p => p.1) (init := fun p => min 1 p.2)
    (step := cappedTwoPowStep)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt [cappedTwoPowStep])
    (fun p _ k => k ≤ p.2) (fun p => Nat.min_le_right 1 p.2)
    (fun p _ k _ _ => by unfold cappedTwoPowStep; split_ifs <;> omega)
    (size := fun p => p.2) (by growth_poly)
    (fun _ _ _ _ hk => by enc_len)).1

/-- Capped leaf-offset sum for peak index `j` bounded per peak by `bound`. -/
def cappedPeakOffset {D : Type} (peaks : List (MMRPeak D)) (j bound : ℕ) : ℕ :=
  (peaks.take j).foldl (fun acc pk => acc + cappedTwoPow pk.height bound) 0

/-- `cappedPeakOffset` agrees with `mmrPeakOffset` when every peak fits within `bound`. -/
theorem cappedPeakOffset_eq_mmrPeakOffset {D : Type} {peaks : List (MMRPeak D)}
    {j bound : ℕ} (hbound : ∀ pk ∈ peaks, 2 ^ pk.height ≤ bound) :
    cappedPeakOffset peaks j bound = mmrPeakOffset peaks j := by
  have htake : ∀ pk ∈ peaks.take j, 2 ^ pk.height ≤ bound :=
    fun pk hpk => hbound pk (List.mem_of_mem_take hpk)
  unfold cappedPeakOffset mmrPeakOffset mmrPeakSize
  have hgen : ∀ (l : List (MMRPeak D)) (acc : ℕ),
      (∀ pk ∈ l, 2 ^ pk.height ≤ bound) →
      l.foldl (fun a pk => a + cappedTwoPow pk.height bound) acc =
        l.foldl (fun a pk => a + 2 ^ pk.height) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons p rest ih =>
      intro acc h
      simp only [List.foldl_cons, cappedTwoPow_eq (h p (by simp))]
      exact ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))
  exact hgen (peaks.take j) 0 htake

private def cappedSumStep (bound : ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  if st.2.isEmpty then st
  else (st.1 + cappedTwoPow (st.2.headD 0) bound, st.2.tail)

private theorem cappedSumStep_iter_eq (bound : ℕ) :
    ∀ (k : ℕ) (acc : ℕ) (hs : List ℕ), hs.length ≤ k →
      ((cappedSumStep bound)^[k] (acc, hs)).1 =
        hs.foldl (fun a h => a + cappedTwoPow h bound) acc
  | 0, acc, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | k + 1, acc, [], _ => by
    rw [Function.iterate_succ_apply, cappedSumStep]
    simpa using cappedSumStep_iter_eq bound k acc [] (Nat.zero_le k)
  | k + 1, acc, h :: rest, hlen => by
    rw [Function.iterate_succ_apply, cappedSumStep]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
      List.foldl_cons]
    exact cappedSumStep_iter_eq bound k (acc + cappedTwoPow h bound) rest (by simpa using hlen)

private theorem computableInPolyTime_cappedPeakOffset_pair {D : Type} {encD : D ↪ List Bool} :
    ComputableInPolyTime
      (fun p : (List (MMRPeak D) × ℕ) × ℕ => cappedPeakOffset p.1.1 p.1.2 p.2)
      (encProd (encProd (encList (encMMRPeak D encD)) encUnary) encUnary) encUnary := by
  let encI := encProd (encProd (encList (encMMRPeak D encD)) encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun q : ℕ × (ℕ × List ℕ) => cappedSumStep q.1 q.2)
      (encProd encUnary (encProd encUnary (encList encUnary)))
      (encProd encUnary (encList encUnary)) := by
    have _ := computableInPolyTime_cappedTwoPow.comp
      (encIn := encProd encUnary (encProd encUnary (encList encUnary)))
      (g := fun q : ℕ × (ℕ × List ℕ) => (q.2.2.headD 0, q.1)) (by realize_ppt)
    realize_ppt [cappedSumStep]
  have hhs : ComputableInPolyTime
      (fun p : (List (MMRPeak D) × ℕ) × ℕ => (p.1.1.take p.1.2).map MMRPeak.height)
      encI (encList encUnary) := by
    have _ : ComputableInPolyTime MMRPeak.height (encMMRPeak D encD) encUnary := by realize_ppt
    realize_ppt
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encI) (encPar := encUnary) (encState := encProd encUnary (encList encUnary))
    (par := fun p => p.2) (count := fun p => p.1.1.length)
    (init := fun p => (0, (p.1.1.take p.1.2).map MMRPeak.height)) (step := cappedSumStep)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hstep
    (fun p _ st =>
      st.1 + st.2.length * p.2 ≤ p.1.1.length * p.2 ∧
      (encList encUnary st.2).length ≤
        (encList encUnary ((p.1.1.take p.1.2).map MMRPeak.height)).length)
    (fun p => ⟨by simp only [Nat.zero_add, List.length_map, List.length_take]
                  exact Nat.mul_le_mul_right p.2 (Nat.min_le_right _ _), le_rfl⟩)
    (fun p _ st _ hinv => by
      unfold cappedSumStep
      split_ifs with hemp
      · exact hinv
      · cases h2 : st.2 with
        | nil => simp [h2] at hemp
        | cons h tl =>
          have hsub : List.Sublist tl st.2 := by rw [h2]; exact List.sublist_cons_self h tl
          have hcl := cappedTwoPow_le h p.2
          simp only [List.headD_cons, List.tail_cons]
          refine ⟨?_, (length_encList_sublist encUnary hsub).trans hinv.2⟩
          have hlen_st : st.2.length = tl.length + 1 := by simp [h2]
          rw [hlen_st, Nat.add_mul, Nat.one_mul] at hinv
          omega)
    (size := fun p => 2 * (p.1.1.length * p.2) + 1 +
      (encList encUnary ((p.1.1.take p.1.2).map MMRPeak.height)).length)
    (by growth_poly [hhs.polyBounded_length])
    (fun _ _ _ _ hinv => by enc_len)).1
  exact ((ComputableInPolyTime.fst encUnary (encList encUnary)).comp hiter).of_enc_eq fun p => by
    apply congrArg encUnary
    have hlen : ((p.1.1.take p.1.2).map MMRPeak.height).length ≤ p.1.1.length := by
      simp only [List.length_map, List.length_take]; exact Nat.min_le_right _ _
    dsimp only [Function.comp_apply]
    rw [cappedSumStep_iter_eq p.2 p.1.1.length 0 _ hlen]
    simp only [cappedPeakOffset, List.foldl_map]

/-- `cappedPeakOffset` is computable in polynomial time. -/
theorem computableInPolyTime_cappedPeakOffset {γ D : Type} {encIn : γ ↪ List Bool}
    {encD : D ↪ List Bool} {peaks : γ → List (MMRPeak D)} {j bound : γ → ℕ}
    (hpeaks : ComputableInPolyTime peaks encIn (encList (encMMRPeak D encD)))
    (hj : ComputableInPolyTime j encIn encUnary)
    (hbound : ComputableInPolyTime bound encIn encUnary) :
    ComputableInPolyTime (fun x => cappedPeakOffset (peaks x) (j x) (bound x)) encIn encUnary :=
  computableInPolyTime_cappedPeakOffset_pair.comp
    (g := fun x => ((peaks x, j x), bound x))
    (by
      have _ := hpeaks
      have _ := hj
      have _ := hbound
      realize_ppt)

/-! ### Polynomial-time certificate for `mmrPeaks` -/

private structure MMRMergeState (D : Type) where
  done : Bool
  cur : MMRPeak D
  stack : List (MMRPeak D)

private enc_structure encMMRMergeState (D : Type) (encD : D ↪ List Bool) :
    MMRMergeState D where
  done : encBool, cur : (encMMRPeak D encD), stack : (encList (encMMRPeak D encD))

private def mmrMergeStep {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (st : MMRMergeState D) : MMRMergeState D :=
  if st.done then st
  else if st.stack.isEmpty then ⟨true, st.cur, [st.cur]⟩
  else
    let top := st.stack.headD st.cur
    if top.height = st.cur.height then
      let merged : MMRPeak D :=
        ⟨st.cur.height + 1, mmrNodeHash H toBytes (st.cur.height + 1) top.digest st.cur.digest⟩
      ⟨false, merged, st.stack.tail⟩
    else ⟨true, st.cur, st.cur :: st.stack⟩

private theorem mmrMergeStep_iter_done {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (k : ℕ) (st : MMRMergeState D) (hd : st.done = true) :
    (mmrMergeStep H toBytes)^[k] st = st := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, mmrMergeStep, ite_eq_left hd]
    exact ih

private theorem mmrMergeStep_iter_eq {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ∀ (k : ℕ) (stack : List (MMRPeak D)) (p : MMRPeak D),
      stack.length + 1 ≤ k →
      ((mmrMergeStep H toBytes)^[k] ⟨false, p, stack⟩).stack = mmrMerge H toBytes stack p
  | 0, _, _, hk => by omega
  | k + 1, [], p, _ => by
    rw [Function.iterate_succ_apply, mmrMergeStep]
    simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
    rw [mmrMergeStep_iter_done H toBytes k _ rfl]
    rfl
  | k + 1, top :: rest, p, hk => by
    rw [Function.iterate_succ_apply, mmrMergeStep]
    simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.headD_cons, List.tail_cons]
    by_cases heq : top.height = p.height
    · simp only [heq, ↓reduceIte, mmrMerge]
      exact mmrMergeStep_iter_eq H toBytes k rest _ (by simpa using hk)
    · simp only [heq, ↓reduceIte, mmrMerge]
      rw [mmrMergeStep_iter_done H toBytes k _ rfl]

private theorem mmrPeakSize_mmrMerge {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ∀ (stack : List (MMRPeak D)) (p : MMRPeak D),
      mmrPeakSize (mmrMerge H toBytes stack p) = mmrPeakSize stack + 2 ^ p.height
  | [], p => by simp [mmrMerge]
  | top :: rest, p => by
    unfold mmrMerge
    by_cases heq : top.height = p.height
    · rw [ite_eq_left heq, mmrPeakSize_mmrMerge H toBytes rest, mmrPeakSize_cons, heq,
        Nat.pow_succ']
      omega
    · rw [ite_eq_right heq, mmrPeakSize_cons, mmrPeakSize_cons]
      omega

private theorem mem_mmrMerge_digest_bound {D : Type} {H : List UInt8 → D} {toBytes : D → List UInt8}
    {encD : D ↪ List Bool} {B : ℕ} (hB : ∀ w, (encD (H w)).length ≤ B) :
    ∀ (stack : List (MMRPeak D)) (p : MMRPeak D),
      (∀ q ∈ stack, (encD q.digest).length ≤ B) →
      (encD p.digest).length ≤ B →
      ∀ q ∈ mmrMerge H toBytes stack p, (encD q.digest).length ≤ B
  | [], p, _, hp, q, hq => by
    simp only [mmrMerge, List.mem_singleton] at hq
    exact hq ▸ hp
  | top :: rest, p, hst, hp, q, hq => by
    unfold mmrMerge at hq
    by_cases heq : top.height = p.height
    · rw [ite_eq_left heq] at hq
      exact mem_mmrMerge_digest_bound hB rest _ (fun r hr => hst r (List.mem_cons_of_mem _ hr))
        (hB _) q hq
    · rw [ite_eq_right heq] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hp
      · exact hst q hq'

private theorem length_le_mmrPeakSize {D : Type} (peaks : List (MMRPeak D)) :
    peaks.length ≤ mmrPeakSize peaks := by
  induction peaks with
  | nil => simp
  | cons p rest ih =>
    simp only [List.length_cons, mmrPeakSize_cons]
    have := Nat.two_pow_pos p.height
    omega

private theorem height_le_mmrPeakSize {D : Type} {peaks : List (MMRPeak D)} {p : MMRPeak D}
    (hp : p ∈ peaks) : p.height ≤ mmrPeakSize peaks := by
  induction peaks with
  | nil => simp at hp
  | cons a rest ih =>
    simp only [mmrPeakSize_cons]
    have ha := Nat.two_pow_pos a.height
    rcases List.mem_cons.mp hp with rfl | hp'
    · have := Nat.lt_two_pow_self (n := p.height)
      omega
    · have := ih hp'
      omega

private theorem computableInPolyTime_mmrMergeStep {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : Param × MMRMergeState D => mmrMergeStep (byteHash H q.1) toBytes q.2)
      (encProd encParam (encMMRMergeState D encD)) (encMMRMergeState D encD) := by
  have htop : ComputableInPolyTime
      (fun q : Param × MMRMergeState D => q.2.stack.headD q.2.cur)
      (encProd encParam (encMMRMergeState D encD)) (encMMRPeak D encD) :=
    ComputableInPolyTime.listHeadDWithInput (by realize_ppt) (by realize_ppt)
  have hnode := computableInPolyTime_mmrNodeHash hH htoBytes
    (encIn := encProd encParam (encMMRMergeState D encD))
    (d := fun q => q.1) (h := fun q => q.2.cur.height + 1)
    (l := fun q => (q.2.stack.headD q.2.cur).digest) (r := fun q => q.2.cur.digest)
    (by realize_ppt) (by realize_ppt)
    ((encMMRPeak_digest_polyTime D encD .id').comp htop) (by realize_ppt)
  have _ := htop; have _ := hnode
  realize_ppt [mmrMergeStep]

private theorem mmrMergeStep_inv {Param D : Type} {encParam : Param ↪ List Bool}
    {encD : D ↪ List Bool} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly : Polynomial ℕ} (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (p : Param × List (MMRPeak D) × MMRPeak D) (i : ℕ) (st : MMRMergeState D)
    (hi : i < p.2.1.length + 1)
    (hinv :
      let B := max (poly.eval (encParam p.1).length)
        ((encList (encMMRPeak D encD) p.2.1).length + (encMMRPeak D encD p.2.2).length)
      let Hmax := (encList (encMMRPeak D encD) p.2.1).length + p.2.2.height + p.2.1.length + 1
      st.stack.length ≤ p.2.1.length + 1 ∧
      (st.done = false → st.stack.length ≤ p.2.1.length) ∧
      st.cur.height ≤ p.2.2.height + i ∧
      (encD st.cur.digest).length ≤ B ∧
      (∀ q ∈ st.stack, q.height ≤ Hmax ∧ (encD q.digest).length ≤ B)) :
    let B := max (poly.eval (encParam p.1).length)
      ((encList (encMMRPeak D encD) p.2.1).length + (encMMRPeak D encD p.2.2).length)
    let Hmax := (encList (encMMRPeak D encD) p.2.1).length + p.2.2.height + p.2.1.length + 1
    let st' := mmrMergeStep (byteHash H p.1) toBytes st
    st'.stack.length ≤ p.2.1.length + 1 ∧
    (st'.done = false → st'.stack.length ≤ p.2.1.length) ∧
    st'.cur.height ≤ p.2.2.height + (i + 1) ∧
    (encD st'.cur.digest).length ≤ B ∧
    (∀ q ∈ st'.stack, q.height ≤ Hmax ∧ (encD q.digest).length ≤ B) := by
  dsimp only at hinv ⊢
  obtain ⟨hlen, hnd, hch, hcd, hall⟩ := hinv
  unfold mmrMergeStep
  by_cases hd : st.done = true
  · rw [ite_eq_left hd]; exact ⟨hlen, hnd, by omega, hcd, hall⟩
  · rw [ite_eq_right hd]
    have hst_le : st.stack.length ≤ p.2.1.length := hnd (Bool.eq_false_iff.mpr hd)
    by_cases hemp : st.stack.isEmpty = true
    · rw [ite_eq_left hemp]; dsimp only
      exact ⟨by simp, by simp, by omega, hcd, fun q hq => by
        rw [List.mem_singleton.mp hq]; exact ⟨by omega, hcd⟩⟩
    · rw [ite_eq_right hemp]; dsimp only
      by_cases heq : (st.stack.headD st.cur).height = st.cur.height
      · rw [ite_eq_left heq]
        cases hst : st.stack with
        | nil => simp [hst] at hemp
        | cons top rest =>
          have hrl : rest.length ≤ p.2.1.length := by simp [hst] at hst_le; omega
          exact ⟨by simp; omega, fun _ => hrl, by simp; omega,
            (hpoly p.1 _).trans (le_max_left _ _),
            fun q hq => hall q (by rw [hst]; exact List.mem_cons_of_mem _ hq)⟩
      · rw [ite_eq_right heq]; dsimp only
        refine ⟨by simp; omega, by simp, by omega, hcd, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨by omega, hcd⟩
        · exact hall q hq'

private theorem computableInPolyTime_mmrMerge_pair {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) × MMRPeak D =>
        mmrMerge (byteHash H p.1) toBytes p.2.1 p.2.2)
      (encProd encParam (encProd (encList (encMMRPeak D encD)) (encMMRPeak D encD)))
      (encList (encMMRPeak D encD)) := by
  obtain ⟨poly, hpoly⟩ := hDlen
  let encI := encProd encParam (encProd (encList (encMMRPeak D encD)) (encMMRPeak D encD))
  let B := fun p : Param × List (MMRPeak D) × MMRPeak D =>
    max (poly.eval (encParam p.1).length)
      ((encList (encMMRPeak D encD) p.2.1).length + (encMMRPeak D encD p.2.2).length)
  let Hmax := fun p : Param × List (MMRPeak D) × MMRPeak D =>
    (encList (encMMRPeak D encD) p.2.1).length + p.2.2.height + p.2.1.length + 1
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encI) (encPar := encParam) (encState := encMMRMergeState D encD)
    (par := fun p => p.1) (count := fun p => p.2.1.length + 1)
    (init := fun p => ⟨false, p.2.2, p.2.1⟩)
    (step := fun d st => mmrMergeStep (byteHash H d) toBytes st)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_mmrMergeStep hH htoBytes)
    (fun p i st =>
      st.stack.length ≤ p.2.1.length + 1 ∧ (st.done = false → st.stack.length ≤ p.2.1.length) ∧
      st.cur.height ≤ p.2.2.height + i ∧ (encD st.cur.digest).length ≤ B p ∧
      (∀ q ∈ st.stack, q.height ≤ Hmax p ∧ (encD q.digest).length ≤ B p))
    (fun p => by
      have hpD : (encD p.2.2.digest).length ≤ B p :=
        (by enc_len [encMMRPeak_apply] :
          (encD p.2.2.digest).length ≤ (encMMRPeak D encD p.2.2).length).trans
          ((Nat.le_add_left _ _).trans (le_max_right _ _))
      refine ⟨Nat.le_succ _, fun _ => le_rfl, le_rfl, hpD, fun q hq => ?_⟩
      have hle := SizedListEncoding.length_elem_le (encA := encMMRPeak D encD)
        (encL := encList (encMMRPeak D encD)) p.2.1 q hq
      have hqh : q.height ≤ (encMMRPeak D encD q).length := by enc_len [encMMRPeak_apply]
      have hqd : (encD q.digest).length ≤ (encMMRPeak D encD q).length := by
        enc_len [encMMRPeak_apply]
      exact ⟨by dsimp only [Hmax]; omega,
        (hqd.trans hle).trans ((Nat.le_add_right _ _).trans (le_max_right _ _))⟩)
    (fun p i st hi hinv => mmrMergeStep_inv hpoly p i st hi hinv)
    (size := fun p => 2 * (p.2.1.length + 1) * (2 * (2 * Hmax p + 1 + B p) + 1) +
      4 * Hmax p + 2 * B p + 10)
    (by
      have hpolyB := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (by growth_poly : PolyBounded (fun p => (encI p).length) (fun p => (encParam p.1).length))
      have hB : PolyBounded (fun p => (encI p).length) B := by dsimp only [B]; growth_poly [hpolyB]
      have hH : PolyBounded (fun p => (encI p).length) Hmax := by dsimp only [Hmax]; growth_poly
      growth_poly [hB, hH])
    (fun p i st hi hinv => by
      obtain ⟨hlen, _, hch, hcd, hall⟩ := hinv
      have hstack := length_encList_le_mul (encMMRPeak D encD) (b := 2 * Hmax p + 1 + B p) hlen
        (fun q hq => by obtain ⟨hh, hd⟩ := hall q hq; enc_len [encMMRPeak_apply])
      have hcur_le : st.cur.height ≤ Hmax p := by dsimp only [Hmax]; omega
      have hmul : 2 * (p.2.1.length + 1) * (2 * (2 * Hmax p + 1 + B p) + 1) =
          2 * ((p.2.1.length + 1) * (2 * (2 * Hmax p + 1 + B p) + 1)) := Nat.mul_assoc ..
      enc_len [encMMRMergeState_apply, encMMRPeak_apply])).1
  exact ((encMMRMergeState_stack_polyTime D encD .id').comp hiter).of_enc_eq fun p =>
    congrArg (encList (encMMRPeak D encD))
      (mmrMergeStep_iter_eq (byteHash H p.1) toBytes (p.2.1.length + 1) p.2.1 p.2.2 le_rfl).symm

/-- `mmrPeaks` is computable in polynomial time whenever `H` and `toBytes` are computable in
polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_mmrPeaks {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {leaves : γ → List (List UInt8)}
    (hd : ComputableInPolyTime d encIn encParam)
    (hleaves : ComputableInPolyTime leaves encIn (encList encUInt8List)) :
    ComputableInPolyTime (fun x => mmrPeaks (byteHash H (d x)) toBytes (leaves x))
      encIn (encList (encMMRPeak D encD)) := by
  obtain ⟨poly, hpoly⟩ := hDlen
  let encP := encProd encParam (encList encUInt8List)
  let encSt := encProd encUnary (encList (encMMRPeak D encD))
  have hstep : ComputableInPolyTime
      (fun q : (Param × List (List UInt8)) × (ℕ × List (MMRPeak D)) =>
        (q.2.1 + 1, mmrMerge (byteHash H q.1.1) toBytes q.2.2
          ⟨0, leafHash (byteHash H q.1.1) (q.1.2.getD q.2.1 [])⟩))
      (encProd encP encSt) encSt := by
    have hleaf := computableInPolyTime_byteHash hH (encIn := encProd encP encSt)
      (d := fun q => q.1.1) (by realize_ppt)
      (computableInPolyTime_leafHashInput (encIn := encProd encP encSt)
        (f := fun q => q.1.2.getD q.2.1 []) (by realize_ppt))
    have _ := encMMRPeak_mk_polyTime D encD (.const 0) hleaf
    have _ := (computableInPolyTime_mmrMerge_pair hH ⟨poly, hpoly⟩ htoBytes).comp
      (encIn := encProd encP encSt)
      (g := fun q : (Param × List (List UInt8)) × (ℕ × List (MMRPeak D)) =>
        (q.1.1, q.2.2, ⟨0, leafHash (byteHash H q.1.1) (q.1.2.getD q.2.1 [])⟩)) (by realize_ppt)
    realize_ppt
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encP) (encPar := encP) (encState := encSt)
    (par := id) (count := fun p => p.2.length) (init := fun _ => (0, []))
    (step := fun p st => (st.1 + 1, mmrMerge (byteHash H p.1) toBytes st.2
      ⟨0, leafHash (byteHash H p.1) (p.2.getD st.1 [])⟩))
    .id' (by realize_ppt) (.const (0, [])) hstep
    (fun p i st => st.1 = i ∧ mmrPeakSize st.2 = i ∧
      ∀ q ∈ st.2, (encD q.digest).length ≤ poly.eval (encParam p.1).length)
    (fun _ => ⟨rfl, rfl, by simp⟩)
    (fun p _ st _ hinv => ⟨by omega, by rw [mmrPeakSize_mmrMerge, hinv.2.1]; simp,
      mem_mmrMerge_digest_bound (fun w => hpoly p.1 _) st.2 _ hinv.2.2 (hpoly p.1 _)⟩)
    (size := fun p => 2 * p.2.length + 1 +
      p.2.length * (2 * (2 * p.2.length + 1 + poly.eval (encParam p.1).length) + 1))
    (by
      have hpolyB := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (by growth_poly : PolyBounded (fun p => (encP p).length) (fun p => (encParam p.1).length))
      growth_poly [hpolyB])
    (fun p _ st hi hinv => by
      have hlen : st.2.length ≤ p.2.length := (length_le_mmrPeakSize st.2).trans (by omega)
      have hlist := length_encList_le_mul (encMMRPeak D encD)
        (b := 2 * p.2.length + 1 + poly.eval (encParam p.1).length) hlen (fun q hq => by
          have := (height_le_mmrPeakSize hq).trans (by omega : mmrPeakSize st.2 ≤ p.2.length)
          have := hinv.2.2 q hq
          enc_len [encMMRPeak_apply])
      enc_len [encSt])).1
  have hrev_eq : ∀ (d0 : Param) (L : List (List UInt8)) (k : ℕ), k ≤ L.length →
      ((fun st : ℕ × List (MMRPeak D) =>
        (st.1 + 1, mmrMerge (byteHash H d0) toBytes st.2
          ⟨0, leafHash (byteHash H d0) (L.getD st.1 [])⟩))^[k] (0, [])) =
      (k, mmrPeaksRev (byteHash H d0) toBytes (L.take k)) := by
    intro d0 L k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega),
        List.take_succ_eq_append_getElem (by omega : k < L.length),
        List.getD_eq_getElem L [] (by omega : k < L.length)]
      simp only [mmrPeaksRev, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hpeaksPair : ComputableInPolyTime
      (fun p : Param × List (List UInt8) => mmrPeaks (byteHash H p.1) toBytes p.2)
      encP (encList (encMMRPeak D encD)) :=
    ((by realize_ppt : ComputableInPolyTime (List.reverse (α := MMRPeak D)) _ _).comp
      ((ComputableInPolyTime.snd encUnary (encList (encMMRPeak D encD))).comp hiter)).of_enc_eq
      fun p => congrArg (encList (encMMRPeak D encD)) (by
        dsimp only [Function.comp_apply, id_eq]
        rw [hrev_eq p.1 p.2 p.2.length le_rfl, List.take_length]; rfl)
  exact hpeaksPair.comp (hd.prod hleaves)

/-! ### Polynomial-time certificates for `mmrBagPeaks` and `extractMMRBagCollision` -/

private def mmrBagFoldStep {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (acc : Option D) (p : MMRPeak D) : Option D :=
  if acc.isNone then some (mmrBagTailHash H toBytes p.height p.digest)
  else some (mmrBagNodeHash H toBytes p.height p.digest (acc.getD (H [])))

private theorem mmrBagPeaks_eq_foldl {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (peaks : List (MMRPeak D)) :
    mmrBagPeaks H toBytes peaks =
      (peaks.reverse.foldl (mmrBagFoldStep H toBytes) none).getD (H []) := by
  have hcons : ∀ (rest : List (MMRPeak D)), rest ≠ [] →
      rest.reverse.foldl (mmrBagFoldStep H toBytes) none = some (mmrBagPeaks H toBytes rest) := by
    intro rest
    induction rest with
    | nil => exact fun h => absurd rfl h
    | cons a tl ih =>
      intro _
      cases tl with
      | nil => simp [mmrBagFoldStep, mmrBagPeaks]
      | cons b tl' =>
        rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (List.cons_ne_nil b tl')]
        rfl
  cases peaks with
  | nil => rfl
  | cons a tl => rw [hcons (a :: tl) (List.cons_ne_nil a tl)]; rfl

private theorem computableInPolyTime_mmrBagPeaks_pair {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) => mmrBagPeaks (byteHash H p.1) toBytes p.2)
      (encProd encParam (encList (encMMRPeak D encD))) encD := by
  obtain ⟨poly, hpoly⟩ := hDlen
  let encI := encProd encParam (encList (encMMRPeak D encD))
  let encStep := encProd (encProd encParam (encSilentOption encD)) (encMMRPeak D encD)
  have hstep : ComputableInPolyTime
      (fun q : (Param × Option D) × MMRPeak D =>
        mmrBagFoldStep (byteHash H q.1.1) toBytes q.1.2 q.2)
      encStep (encSilentOption encD) := by
    have _ := computableInPolyTime_byteHash hH (encIn := encStep) (d := fun q => q.1.1)
      (by realize_ppt) (.const [])
    have _ := computableInPolyTime_byteHash hH (encIn := encStep) (d := fun q => q.1.1)
      (by realize_ppt) (computableInPolyTime_mmrBagTailInput htoBytes (encIn := encStep)
        (h := fun q => q.2.height) (pk := fun q => q.2.digest) (by realize_ppt) (by realize_ppt))
    have _ := computableInPolyTime_byteHash hH (encIn := encStep) (d := fun q => q.1.1)
      (by realize_ppt) (computableInPolyTime_mmrBagNodeInput htoBytes (encIn := encStep)
        (h := fun q => q.2.height) (pk := fun q => q.2.digest)
        (acc := fun q => q.1.2.getD (byteHash H q.1.1 []))
        (by realize_ppt) (by realize_ppt) (by realize_ppt))
    realize_ppt [mmrBagFoldStep, mmrBagTailHash, mmrBagNodeHash]
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encIn := encI) (encA := encMMRPeak D encD) (encL := encList (encMMRPeak D encD))
    (encP := encParam) (encB := encSilentOption encD)
    (par := fun p => p.1) (list := fun p => p.2.reverse) (init := fun _ => none)
    (step := fun d acc pk => mmrBagFoldStep (byteHash H d) toBytes acc pk)
    (by realize_ppt) (by realize_ppt) (.const none) hstep
    (fun p acc => match acc with
      | none => True
      | some d => (encD d).length ≤ poly.eval (encParam p.1).length)
    (fun _ => trivial)
    (fun p acc _ _ _ => by unfold mmrBagFoldStep; split_ifs <;> exact hpoly p.1 _)
    (size := fun p => poly.eval (encParam p.1).length + 1)
    (by
      have hpolyB := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (by growth_poly : PolyBounded (fun p => (encI p).length) (fun p => (encParam p.1).length))
      growth_poly [hpolyB])
    (fun _ acc hinv => by
      cases acc with
      | none => simp [encSilentOption_none]
      | some d => dsimp only at hinv; enc_len)
  have _ := computableInPolyTime_byteHash hH (encIn := encI) (d := fun p => p.1)
    (by realize_ppt) (.const [])
  have hres : ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) =>
        (p.2.reverse.foldl (mmrBagFoldStep (byteHash H p.1) toBytes) none).getD (byteHash H p.1 []))
      encI encD := by realize_ppt
  exact hres.of_enc_eq fun p => congrArg encD (mmrBagPeaks_eq_foldl (byteHash H p.1) toBytes p.2)

private theorem computableInPolyTime_mmrBagInput_pair {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) => mmrBagInput (byteHash H p.1) toBytes p.2)
      (encProd encParam (encList (encMMRPeak D encD))) encUInt8List := by
  let encI := encProd encParam (encList (encMMRPeak D encD))
  have hdef := encMMRPeak_mk_polyTime D encD (.const 0)
    (computableInPolyTime_byteHash hH (encIn := encI) (d := fun p => p.1)
      (by realize_ppt) (.const []))
  have hhd := ComputableInPolyTime.listHeadDWithInput (encIn := encI)
    (list := fun p : Param × List (MMRPeak D) => p.2) (by realize_ppt) hdef
  have htailBag := (computableInPolyTime_mmrBagPeaks_pair hH hDlen htoBytes).comp
    (encIn := encI) (g := fun p : Param × List (MMRPeak D) => (p.1, p.2.tail)) (by realize_ppt)
  have hhdH : ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) => (p.2.headD ⟨0, byteHash H p.1 []⟩).height) encI
      encUnary := (encMMRPeak_height_polyTime D encD .id').comp hhd
  have hhdD : ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) => (p.2.headD ⟨0, byteHash H p.1 []⟩).digest) encI
      encD := (encMMRPeak_digest_polyTime D encD .id').comp hhd
  have _ := computableInPolyTime_mmrBagNodeInput htoBytes (encIn := encI) hhdH hhdD htailBag
  have _ := computableInPolyTime_mmrBagTailInput htoBytes (encIn := encI) hhdH hhdD
  have hbr : ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) =>
        if p.2.isEmpty then []
        else if p.2.tail.isEmpty then
          mmrBagTailInput toBytes (p.2.headD ⟨0, byteHash H p.1 []⟩).height
            (p.2.headD ⟨0, byteHash H p.1 []⟩).digest
        else
          mmrBagNodeInput toBytes (p.2.headD ⟨0, byteHash H p.1 []⟩).height
            (p.2.headD ⟨0, byteHash H p.1 []⟩).digest
            (mmrBagPeaks (byteHash H p.1) toBytes p.2.tail)) encI encUInt8List := by realize_ppt
  exact hbr.of_enc_eq fun ⟨_, l⟩ => by cases l with | nil => rfl | cons _ tl => cases tl <;> rfl

private def bagColStep {D : Type} [DecidableEq D] (H : List UInt8 → D) (toBytes : D → List UInt8)
    (st : Option (List UInt8 × List UInt8) ⊕ (List (MMRPeak D) × List (MMRPeak D))) :
    Option (List UInt8 × List UInt8) ⊕ (List (MMRPeak D) × List (MMRPeak D)) :=
  st.elim Sum.inl fun ls =>
    let u := mmrBagInput H toBytes ls.1
    let v := mmrBagInput H toBytes ls.2
    if u ≠ v then
      if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
    else if 2 ≤ ls.1.length ∧ 2 ≤ ls.2.length then
      Sum.inr (ls.1.tail, ls.2.tail)
    else Sum.inl none

private theorem bagColStep_iter_inl {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (k : ℕ) (opt : Option (List UInt8 × List UInt8)) :
    (bagColStep H toBytes)^[k] (Sum.inl opt) = Sum.inl opt := by
  induction k with
  | zero => rfl
  | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm

private theorem bagColStep_iter_eq {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ (k : ℕ) (l₁ l₂ : List (MMRPeak D)), l₁.length + 1 ≤ k →
      (bagColStep H toBytes)^[k] (Sum.inr (l₁, l₂)) =
        Sum.inl (extractMMRBagCollision H toBytes l₁ l₂)
  | 0, _, _, hk => by omega
  | k + 1, l₁, l₂, hk => by
    rw [Function.iterate_succ_apply, bagColStep]
    unfold extractMMRBagCollision
    simp only [Sum.elim_inr]
    by_cases hbag : mmrBagPeaks H toBytes l₁ ≠ mmrBagPeaks H toBytes l₂
    · have hHne : H (mmrBagInput H toBytes l₁) ≠ H (mmrBagInput H toBytes l₂) := by
        simpa only [hash_mmrBagInput] using hbag
      have huv : mmrBagInput H toBytes l₁ ≠ mmrBagInput H toBytes l₂ := fun e => hHne (congrArg H e)
      rw [ite_eq_left hbag, ite_eq_left huv, ite_eq_right hHne, bagColStep_iter_inl]
    · rw [ite_eq_right hbag]
      have hHeq : H (mmrBagInput H toBytes l₁) = H (mmrBagInput H toBytes l₂) := by
        simpa only [hash_mmrBagInput] using not_not.mp hbag
      by_cases huv : mmrBagInput H toBytes l₁ ≠ mmrBagInput H toBytes l₂
      · rw [ite_eq_left huv, ite_eq_left huv, ite_eq_left hHeq, bagColStep_iter_inl]
      · rw [ite_eq_right huv, ite_eq_right huv]
        match l₁, l₂ with
        | _ :: q₁ :: r₁, _ :: q₂ :: r₂ =>
          simp only [List.length_cons, List.tail_cons]
          rw [ite_eq_left (by omega : 2 ≤ r₁.length + 1 + 1 ∧ 2 ≤ r₂.length + 1 + 1)]
          exact bagColStep_iter_eq H toBytes k (q₁ :: r₁) (q₂ :: r₂)
            (by simp only [List.length_cons] at hk ⊢; omega)
        | [], _ | [_], _ | _ :: _ :: _, [] | _ :: _ :: _, [_] =>
          simp [bagColStep_iter_inl]

private theorem computableInPolyTime_bagColStep {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : Param × (Option (List UInt8 × List UInt8) ⊕ (List (MMRPeak D) × List (MMRPeak D))) =>
        bagColStep (byteHash H q.1) toBytes q.2)
      (encProd encParam (encSum encByteCollisionOption
        (encProd (encList (encMMRPeak D encD)) (encList (encMMRPeak D encD)))))
      (encSum encByteCollisionOption
        (encProd (encList (encMMRPeak D encD)) (encList (encMMRPeak D encD)))) := by
  let encL := encProd (encList (encMMRPeak D encD)) (encList (encMMRPeak D encD))
  have hbagIn := computableInPolyTime_mmrBagInput_pair hH hDlen htoBytes
  have hbranch : ComputableInPolyTime
      (fun q : Param × (List (MMRPeak D) × List (MMRPeak D)) =>
        let u := mmrBagInput (byteHash H q.1) toBytes q.2.1
        let v := mmrBagInput (byteHash H q.1) toBytes q.2.2
        if u ≠ v then
          if byteHash H q.1 u = byteHash H q.1 v then Sum.inl (some (u, v)) else Sum.inl none
        else if 2 ≤ q.2.1.length ∧ 2 ≤ q.2.2.length then
          Sum.inr (q.2.1.tail, q.2.2.tail)
        else Sum.inl none) (encProd encParam encL) (encSum encByteCollisionOption encL) := by
    have hu := hbagIn.comp (encIn := encProd encParam encL)
      (g := fun q : Param × _ => (q.1, q.2.1)) (by realize_ppt)
    have hv := hbagIn.comp (encIn := encProd encParam encL)
      (g := fun q : Param × _ => (q.1, q.2.2)) (by realize_ppt)
    have _ := computableInPolyTime_byteHash hH (d := fun q : Param × _ => q.1) (by realize_ppt) hu
    have _ := computableInPolyTime_byteHash hH (d := fun q : Param × _ => q.1) (by realize_ppt) hv
    realize_ppt
  realize_ppt [bagColStep]

/-- `extractMMRBagCollision` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_extractMMRBagCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {p₁ p₂ : γ → List (MMRPeak D)}
    (hd : ComputableInPolyTime d encIn encParam)
    (hp₁ : ComputableInPolyTime p₁ encIn (encList (encMMRPeak D encD)))
    (hp₂ : ComputableInPolyTime p₂ encIn (encList (encMMRPeak D encD))) :
    ComputableInPolyTime
      (fun x => extractMMRBagCollision (byteHash H (d x)) toBytes (p₁ x) (p₂ x))
      encIn encByteCollisionOption := by
  let encL := encProd (encList (encMMRPeak D encD)) (encList (encMMRPeak D encD))
  let encP := encProd encParam encL
  obtain ⟨qBag, hqBag⟩ :=
    (computableInPolyTime_mmrBagInput_pair hH hDlen htoBytes).polyBounded_length.exists_polynomial
  let L := fun x : Param × (List (MMRPeak D) × List (MMRPeak D)) =>
    (encList (encMMRPeak D encD) x.2.1).length + (encList (encMMRPeak D encD) x.2.2).length
  let U := fun x : Param × (List (MMRPeak D) × List (MMRPeak D)) =>
    qBag.eval (2 * (encParam x.1).length + 1 + L x)
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encP) (encPar := encParam) (encState := encSum encByteCollisionOption encL)
    (par := fun x => x.1) (count := fun x => x.2.1.length + 1) (init := fun x => Sum.inr x.2)
    (step := fun d st => bagColStep (byteHash H d) toBytes st)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_bagColStep hH hDlen htoBytes)
    (fun x _ st => match st with
      | Sum.inl none => True
      | Sum.inl (some (u, v)) => (encUInt8List u).length ≤ U x ∧ (encUInt8List v).length ≤ U x
      | Sum.inr (l₁, l₂) =>
        (encList (encMMRPeak D encD) l₁).length ≤ (encList (encMMRPeak D encD) x.2.1).length ∧
        (encList (encMMRPeak D encD) l₂).length ≤ (encList (encMMRPeak D encD) x.2.2).length)
    (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun x _ st _ hinv => by
      cases st with
      | inl opt => exact hinv
      | inr ls =>
        rcases ls with ⟨l₁, l₂⟩
        unfold bagColStep; simp only [Sum.elim_inr]; dsimp only at hinv ⊢
        split_ifs
        · exact ⟨(hqBag (x.1, l₁)).trans (Polynomial.eval_mono qBag (by dsimp only [L]; enc_len)),
            (hqBag (x.1, l₂)).trans (Polynomial.eval_mono qBag (by dsimp only [L]; enc_len))⟩
        · trivial
        · exact ⟨(length_encList_sublist _ (List.tail_sublist l₁)).trans hinv.1,
            (length_encList_sublist _ (List.tail_sublist l₂)).trans hinv.2⟩
        · trivial)
    (size := fun x => 3 * U x + 3 * L x + 8)
    (by
      have hL : PolyBounded (fun x => (encP x).length) L := by dsimp only [L]; growth_poly
      have hU : PolyBounded (fun x => (encP x).length) U := by
        dsimp only [U]
        exact PolyBounded.of_polynomiallyBounded_comp
          (Cslib.PolynomiallyBounded.polynomial_eval qBag) (by growth_poly [hL])
      growth_poly [hL, hU])
    (fun x _ st _ hinv => by
      cases st with
      | inl opt =>
        exact (length_encSum_opt_le _ (U := U x) (by cases opt <;> exact hinv)).trans (by omega)
      | inr ls =>
        rcases ls with ⟨l₁, l₂⟩; dsimp only at hinv; enc_len [encL, L])).1
  have helim : ComputableInPolyTime
      (fun x : Param × (List (MMRPeak D) × List (MMRPeak D)) =>
        ((bagColStep (byteHash H x.1) toBytes)^[x.2.1.length + 1] (Sum.inr x.2)).elim
          id (fun _ => none)) encP encByteCollisionOption := by realize_ppt
  exact (helim.of_enc_eq fun x => by
    rw [bagColStep_iter_eq (byteHash H x.1) toBytes (x.2.1.length + 1) x.2.1 x.2.2 le_rfl]).comp
    (hd.prod (hp₁.prod hp₂))

/-! ### Bottom-up perfect binary mountain roots and subtree paths -/

private def mmrPairLevel {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (level : ℕ) (hs : List D) : List D :=
  (List.range (hs.length / 2)).map fun i =>
    mmrNodeHash H toBytes level (hs.getD (2 * i) (H [])) (hs.getD (2 * i + 1) (H []))

private theorem length_mmrPairLevel {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (level : ℕ) (hs : List D) : (mmrPairLevel H toBytes level hs).length = hs.length / 2 := by
  simp [mmrPairLevel]

private def mmrLevelHashes {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (xs : List (List UInt8)) : ℕ → List D
  | 0 => xs.map (leafHash H)
  | ℓ + 1 => mmrPairLevel H toBytes (ℓ + 1) (mmrLevelHashes H toBytes xs ℓ)

private theorem mmrLevelHashes_spec {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {peakH : ℕ} {xs : List (List UInt8)} (hx : xs.length = 2 ^ peakH) :
    ∀ ℓ ≤ peakH,
      ∃ hlen : (mmrLevelHashes H toBytes xs ℓ).length = 2 ^ (peakH - ℓ),
        ∀ i (hi : i < 2 ^ (peakH - ℓ)),
          (mmrLevelHashes H toBytes xs ℓ)[i]'(hlen.symm ▸ hi) =
            mmrPerfectRoot H toBytes ℓ ((xs.drop (i * 2 ^ ℓ)).take (2 ^ ℓ))
  | 0, _ => by
    have hlen : (mmrLevelHashes H toBytes xs 0).length = 2 ^ (peakH - 0) := by
      simp [mmrLevelHashes, hx]
    refine ⟨hlen, fun i hi => ?_⟩
    simp only [Nat.sub_zero] at hi
    simp only [mmrLevelHashes, List.getElem_map, Nat.pow_zero, Nat.mul_one, mmrPerfectRoot]
    rw [List.drop_eq_getElem_cons (by omega : i < xs.length), List.take_succ_cons, List.take_zero]
    rfl
  | ℓ + 1, hle => by
    obtain ⟨hlen_prev, hget_prev⟩ := mmrLevelHashes_spec H toBytes hx ℓ (by omega)
    have hdiv : 2 ^ (peakH - ℓ) / 2 = 2 ^ (peakH - (ℓ + 1)) := by
      have hexp : peakH - ℓ = (peakH - (ℓ + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ']
      omega
    have hlen : (mmrLevelHashes H toBytes xs (ℓ + 1)).length = 2 ^ (peakH - (ℓ + 1)) := by
      simp [mmrLevelHashes, length_mmrPairLevel, hlen_prev, hdiv]
    refine ⟨hlen, fun i hi => ?_⟩
    simp only [mmrLevelHashes, mmrPairLevel, List.getElem_map, List.getElem_range]
    have h2i : 2 * i < 2 ^ (peakH - ℓ) := by
      have hexp : peakH - ℓ = (peakH - (ℓ + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ']; omega
    have h2i1 : 2 * i + 1 < 2 ^ (peakH - ℓ) := by
      have hexp : peakH - ℓ = (peakH - (ℓ + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ']; omega
    rw [List.getD_eq_getElem _ _ (hlen_prev.symm ▸ h2i),
      List.getD_eq_getElem _ _ (hlen_prev.symm ▸ h2i1),
      hget_prev (2 * i) h2i, hget_prev (2 * i + 1) h2i1]
    simp only [mmrPerfectRoot, List.take_take, List.drop_take, List.drop_drop]
    have hmin : min (2 ^ ℓ) (2 ^ (ℓ + 1)) = 2 ^ ℓ :=
      Nat.min_eq_left (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ ℓ))
    have hsub : 2 ^ (ℓ + 1) - 2 ^ ℓ = 2 ^ ℓ := by rw [Nat.pow_succ']; omega
    have hm1 : 2 * i * 2 ^ ℓ = i * 2 ^ (ℓ + 1) := by rw [Nat.pow_succ']; ring
    have hm2 : (2 * i + 1) * 2 ^ ℓ = i * 2 ^ (ℓ + 1) + 2 ^ ℓ := by
      rw [Nat.add_mul, Nat.one_mul, hm1]
    rw [hmin, hsub, hm1, hm2]

private theorem mmrLevelHashes_headD {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {peakH : ℕ} {xs : List (List UInt8)} (hx : xs.length = 2 ^ peakH) :
    (mmrLevelHashes H toBytes xs peakH).headD (H []) = mmrPerfectRoot H toBytes peakH xs := by
  obtain ⟨hlen, hget⟩ := mmrLevelHashes_spec H toBytes hx peakH le_rfl
  simp only [Nat.sub_self, Nat.pow_zero] at hlen hget
  match hcur : mmrLevelHashes H toBytes xs peakH with
  | [] => simp [hcur] at hlen
  | d :: _ =>
    have h0 := hget 0 Nat.zero_lt_one
    simp only [hcur, List.getElem_cons_zero, Nat.zero_mul, List.drop_zero,
      List.take_of_length_le hx.le] at h0
    simpa [List.headD_cons] using h0

private structure MMRLevelState (D : Type) where
  curH : ℕ
  curIdx : ℕ
  hs : List D
  path : List D

private enc_structure encMMRLevelState (D : Type) (encD : D ↪ List Bool) :
    MMRLevelState D where
  curH : encUnary, curIdx : encUnary, hs : (encList encD), path : (encList encD)

private def mmrLevelStep {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (targetH : ℕ) (st : MMRLevelState D) : MMRLevelState D :=
  let nextHs := mmrPairLevel H toBytes (st.curH + 1) st.hs
  if st.curH < targetH then
    ⟨st.curH + 1, st.curIdx, nextHs, st.path⟩
  else
    let sibIdx := if st.curIdx % 2 = 0 then st.curIdx + 1 else st.curIdx - 1
    let sib := st.hs.getD sibIdx (H [])
    ⟨st.curH + 1, st.curIdx / 2, nextHs, st.path ++ [sib]⟩

private theorem mmrLevelStep_iter_invariants {D : Type} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (targetH subIdx : ℕ) (xs : List (List UInt8)) :
    ∀ k,
      let st := (mmrLevelStep H toBytes targetH)^[k] ⟨0, subIdx, xs.map (leafHash H), []⟩
      st.curH = k ∧
      st.curIdx = (if k ≤ targetH then subIdx else subIdx / 2 ^ (k - targetH)) ∧
      st.hs = mmrLevelHashes H toBytes xs k ∧
      ∃ hlen : st.path.length = k - targetH,
        ∀ m (hm : m < k - targetH),
          st.path[m]'(hlen.symm ▸ hm) =
            (mmrLevelHashes H toBytes xs (targetH + m)).getD
              (let c := subIdx / 2 ^ m; if c % 2 = 0 then c + 1 else c - 1) (H [])
  | 0 => by simp [mmrLevelHashes]
  | k + 1 => by
    obtain ⟨hH, hIdx, hHs, hPlen, hPget⟩ :=
      mmrLevelStep_iter_invariants H toBytes targetH subIdx xs k
    dsimp only
    rw [Function.iterate_succ_apply']
    set st := (mmrLevelStep H toBytes targetH)^[k] ⟨0, subIdx, xs.map (leafHash H), []⟩
    unfold mmrLevelStep
    dsimp only
    rw [hH, hHs]
    by_cases hlt : k < targetH
    · rw [ite_eq_left hlt]
      refine ⟨rfl, ?_, rfl, by dsimp only; omega, fun m hm => by omega⟩
      rw [ite_eq_left (by omega : k + 1 ≤ targetH), hIdx, ite_eq_left (by omega : k ≤ targetH)]
    · rw [ite_eq_right hlt]
      have hidx_eq : st.curIdx = subIdx / 2 ^ (k - targetH) := by
        rw [hIdx]
        by_cases hle : k ≤ targetH
        · rw [ite_eq_left hle, show k - targetH = 0 by omega]; simp
        · rw [ite_eq_right hle]
      have hlen_next : ∀ d : D, (st.path ++ [d]).length = k + 1 - targetH := fun _ => by
        simp only [List.length_append, List.length_singleton, hPlen]; omega
      refine ⟨rfl, ?_, rfl, hlen_next _, fun m hm => ?_⟩
      · rw [ite_eq_right (by omega : ¬ k + 1 ≤ targetH), hidx_eq, Nat.div_div_eq_div_mul,
          ← Nat.pow_succ, show k + 1 - targetH = (k - targetH) + 1 by omega]
      · by_cases hmk : m < k - targetH
        · rw [List.getElem_append_left (by omega)]
          exact hPget m hmk
        · have hmeq : m = k - targetH := by omega
          subst hmeq
          rw [List.getElem_append_right (by omega)]
          simp only [hPlen, Nat.sub_self, List.getElem_cons_zero, hidx_eq,
            show targetH + (k - targetH) = k by omega]

private theorem sibIdx_lt_two_pow {c k : ℕ} (hk : 1 ≤ k) (hc : c < 2 ^ k) :
    (if c % 2 = 0 then c + 1 else c - 1) < 2 ^ k := by
  have hev : 2 ^ k % 2 = 0 := by
    rw [show k = (k - 1) + 1 by omega, Nat.pow_succ']
    omega
  split_ifs <;> omega

private theorem mmrPerfectSubtreePath_getElem {D : Type} (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ (peakH targetH subIdx : ℕ) (xs : List (List UInt8)),
      targetH ≤ peakH → subIdx < 2 ^ (peakH - targetH) → xs.length = 2 ^ peakH →
      ∀ m (hm : m < peakH - targetH),
        (mmrPerfectSubtreePath H toBytes peakH targetH subIdx xs)[m]'(by
          rw [length_mmrPerfectSubtreePath]; exact hm) =
          let c := subIdx / 2 ^ m
          let sibIdx := if c % 2 = 0 then c + 1 else c - 1
          mmrPerfectRoot H toBytes (targetH + m)
            ((xs.drop (sibIdx * 2 ^ (targetH + m))).take (2 ^ (targetH + m)))
  | 0, _, _, _, _, _, _, _, hm => by omega
  | peakH + 1, targetH, subIdx, xs, hle, hsub, hlen, m, hm => by
    have hnot : ¬ peakH + 1 ≤ targetH := by omega
    have hlt : targetH ≤ peakH := by omega
    have hsub2 : subIdx < 2 * 2 ^ (peakH - targetH) := by
      rw [show peakH + 1 - targetH = (peakH - targetH) + 1 by omega, Nat.pow_succ'] at hsub
      exact hsub
    have htakeLen : (xs.take (2 ^ peakH)).length = 2 ^ peakH := by
      rw [List.length_take, hlen, Nat.min_eq_left (Nat.pow_le_pow_right Nat.two_pos (by omega))]
    have hdropLen : (xs.drop (2 ^ peakH)).length = 2 ^ peakH := by
      rw [List.length_drop, hlen, Nat.pow_succ']; omega
    unfold mmrPerfectSubtreePath
    simp only [hnot, ↓reduceIte]
    by_cases hside : subIdx < 2 ^ (peakH - targetH)
    · simp only [hside, ↓reduceIte]
      by_cases hmlt : m < peakH - targetH
      · rw [List.getElem_append_left (by rw [length_mmrPerfectSubtreePath]; exact hmlt)]
        rw [mmrPerfectSubtreePath_getElem H toBytes peakH targetH subIdx (xs.take (2 ^ peakH))
          hlt hside htakeLen m hmlt]
        dsimp only
        have hc_lt : subIdx / 2 ^ m < 2 ^ (peakH - targetH - m) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
            Nat.sub_add_cancel (by omega : m ≤ peakH - targetH)]
          exact hside
        have hsib_lt := sibIdx_lt_two_pow (by omega : 1 ≤ peakH - targetH - m) hc_lt
        have hbound : (if (subIdx / 2 ^ m) % 2 = 0 then subIdx / 2 ^ m + 1
              else subIdx / 2 ^ m - 1) * 2 ^ (targetH + m) + 2 ^ (targetH + m) ≤ 2 ^ peakH := by
          have h1 := Nat.mul_le_mul_right (2 ^ (targetH + m)) (Nat.succ_le_of_lt hsib_lt)
          rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, ← Nat.pow_add,
            show peakH - targetH - m + (targetH + m) = peakH by omega] at h1
          exact h1
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      · have hmeq : m = peakH - targetH := by omega
        subst hmeq
        rw [List.getElem_append_right (by rw [length_mmrPerfectSubtreePath])]
        simp only [length_mmrPerfectSubtreePath, Nat.sub_self, List.getElem_cons_zero]
        have hc0 : subIdx / 2 ^ (peakH - targetH) = 0 := Nat.div_eq_of_lt hside
        simp only [hc0, Nat.zero_mod, ↓reduceIte, Nat.zero_add, Nat.one_mul,
          show targetH + (peakH - targetH) = peakH by omega, List.take_of_length_le hdropLen.le]
    · simp only [hside, ↓reduceIte]
      by_cases hmlt : m < peakH - targetH
      · rw [List.getElem_append_left (by rw [length_mmrPerfectSubtreePath]; exact hmlt)]
        rw [mmrPerfectSubtreePath_getElem H toBytes peakH targetH (subIdx - 2 ^ (peakH - targetH))
          (xs.drop (2 ^ peakH)) hlt (by omega) hdropLen m hmlt]
        dsimp only
        have hpow_fac : 2 ^ (peakH - targetH) = 2 ^ (peakH - targetH - m) * 2 ^ m := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : m ≤ peakH - targetH)]
        have hq_shift : subIdx / 2 ^ m =
            (subIdx - 2 ^ (peakH - targetH)) / 2 ^ m + 2 ^ (peakH - targetH - m) := by
          conv_lhs =>
            rw [show subIdx = (subIdx - 2 ^ (peakH - targetH)) +
              2 ^ (peakH - targetH - m) * 2 ^ m by rw [← hpow_fac]; omega]
          exact Nat.add_mul_div_right _ _ (Nat.two_pow_pos m)
        have heven : 2 ^ (peakH - targetH - m) % 2 = 0 := by
          rw [show peakH - targetH - m = (peakH - targetH - m - 1) + 1 by omega, Nat.pow_succ']
          omega
        have hpar : (subIdx / 2 ^ m) % 2 = ((subIdx - 2 ^ (peakH - targetH)) / 2 ^ m) % 2 := by
          rw [hq_shift]; omega
        rw [List.drop_drop]
        congr 2
        have hshift_mul : 2 ^ peakH = 2 ^ (peakH - targetH - m) * 2 ^ (targetH + m) := by
          rw [← Nat.pow_add, show peakH - targetH - m + (targetH + m) = peakH by omega]
        rw [hpar]
        set q := (subIdx - 2 ^ (peakH - targetH)) / 2 ^ m
        by_cases hp0 : q % 2 = 0
        · rw [ite_eq_left hp0, ite_eq_left hp0, hq_shift, hshift_mul, ← Nat.add_mul]
          congr 1; exact congrArg (· * 2 ^ (targetH + m)) (by omega)
        · rw [ite_eq_right hp0, ite_eq_right hp0, hq_shift, hshift_mul, ← Nat.add_mul]
          have hpos_q : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => hp0 (by simp [hq0])
          congr 1
          exact congrArg (· * 2 ^ (targetH + m))
            (by rw [Nat.add_comm q _, Nat.add_sub_assoc hpos_q])
      · have hmeq : m = peakH - targetH := by omega
        subst hmeq
        rw [List.getElem_append_right (by rw [length_mmrPerfectSubtreePath])]
        simp only [length_mmrPerfectSubtreePath, Nat.sub_self, List.getElem_cons_zero]
        have hc1 : subIdx / 2 ^ (peakH - targetH) = 1 := by
          have hpos := Nat.two_pow_pos (peakH - targetH)
          exact le_antisymm
            (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega)))
            ((Nat.le_div_iff_mul_le hpos).mpr (by omega))
        simp only [hc1, show (1 : ℕ) % 2 = 0 ↔ False by decide, ↓reduceIte, Nat.sub_self,
          Nat.zero_mul, List.drop_zero, show targetH + (peakH - targetH) = peakH by omega]

private theorem mmrLevelStep_path_eq {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {peakH targetH subIdx : ℕ} {xs : List (List UInt8)}
    (hle : targetH ≤ peakH) (hsub : subIdx < 2 ^ (peakH - targetH)) (hx : xs.length = 2 ^ peakH) :
    ((mmrLevelStep H toBytes targetH)^[peakH] ⟨0, subIdx, xs.map (leafHash H), []⟩).path =
      mmrPerfectSubtreePath H toBytes peakH targetH subIdx xs := by
  obtain ⟨_, _, _, hPlen, hPget⟩ :=
    mmrLevelStep_iter_invariants H toBytes targetH subIdx xs peakH
  apply List.ext_getElem
  · rw [hPlen, length_mmrPerfectSubtreePath]
  · intro m h1 h2
    have hm : m < peakH - targetH := by omega
    rw [hPget m hm,
      mmrPerfectSubtreePath_getElem H toBytes peakH targetH subIdx xs hle hsub hx m hm]
    obtain ⟨hlen_m, hget_m⟩ := mmrLevelHashes_spec H toBytes hx (targetH + m) (by omega)
    have hc_lt : subIdx / 2 ^ m < 2 ^ (peakH - (targetH + m)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        show peakH - (targetH + m) + m = peakH - targetH by omega]
      exact hsub
    have hsib_lt := sibIdx_lt_two_pow (by omega : 1 ≤ peakH - (targetH + m)) hc_lt
    rw [List.getD_eq_getElem _ _ (hlen_m.symm ▸ hsib_lt), hget_m _ hsib_lt]

private theorem computableInPolyTime_mmrPairLevel {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun p : (Param × ℕ) × List D => mmrPairLevel (byteHash H p.1.1) toBytes p.1.2 p.2)
      (encProd (encProd encParam encUnary) (encList encD)) (encList encD) := by
  let encQ := encProd (encProd (encProd encParam encUnary) (encList encD)) encUnary
  have hnil := computableInPolyTime_byteHash hH (encIn := encQ) (d := fun q => q.1.1.1)
    (by realize_ppt) (.const [])
  have hl := ComputableInPolyTime.listGetD_dyn (encIn := encQ) (list := fun q => q.1.2)
    (index := fun q => 2 * q.2) (by realize_ppt) (by realize_ppt) hnil
  have hr := ComputableInPolyTime.listGetD_dyn (encIn := encQ) (list := fun q => q.1.2)
    (index := fun q => 2 * q.2 + 1) (by realize_ppt) (by realize_ppt) hnil
  exact ComputableInPolyTime.listTabulate (by realize_ppt)
    (computableInPolyTime_mmrNodeHash hH htoBytes (encIn := encQ)
      (d := fun q => q.1.1.1) (h := fun q => q.1.1.2) (by realize_ppt) (by realize_ppt) hl hr)

/-- Input bundle for bottom-up level-by-level MMR mountain root and path evaluation. -/
structure MMRLevelIn (Param : Type) where
  /-- Hash family parameter. -/
  param : Param
  /-- Height of the perfect mountain. -/
  peakH : ℕ
  /-- Starting subtree height (`0` for leaf inclusion, old peak height for consistency). -/
  targetH : ℕ
  /-- Subtree index at `targetH`. -/
  subIdx : ℕ
  /-- Leaf slice covered by the mountain. -/
  xs : List (List UInt8)

/-- Canonical encoding of `MMRLevelIn Param`. -/
enc_structure encMMRLevelIn (Param : Type) (encParam : Param ↪ List Bool) :
    MMRLevelIn Param where
  param : encParam, peakH : encUnary, targetH : encUnary, subIdx : encUnary,
  xs : (encList encUInt8List)

private theorem computableInPolyTime_mmrLevelStep {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : (Param × ℕ) × MMRLevelState D =>
        mmrLevelStep (byteHash H q.1.1) toBytes q.1.2 q.2)
      (encProd (encProd encParam encUnary) (encMMRLevelState D encD))
      (encMMRLevelState D encD) := by
  let encQ := encProd (encProd encParam encUnary) (encMMRLevelState D encD)
  have _ := (computableInPolyTime_mmrPairLevel hH htoBytes).comp (encIn := encQ)
    (g := fun q : (Param × ℕ) × MMRLevelState D => ((q.1.1, q.2.curH + 1), q.2.hs))
    (by realize_ppt)
  have hnil := computableInPolyTime_byteHash hH (encIn := encQ) (d := fun q => q.1.1)
    (by realize_ppt) (.const [])
  have _ := ComputableInPolyTime.listGetD_dyn (encIn := encQ) (list := fun q => q.2.hs)
    (index := fun q => if q.2.curIdx % 2 = 0 then q.2.curIdx + 1 else q.2.curIdx - 1)
    (by realize_ppt) (by realize_ppt) hnil
  realize_ppt [mmrLevelStep]

private theorem computableInPolyTime_mmrLevelIter {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : MMRLevelIn Param =>
        (mmrLevelStep (byteHash H x.param) toBytes x.targetH)^[x.peakH]
          ⟨0, x.subIdx, x.xs.map (leafHash (byteHash H x.param)), []⟩)
      (encMMRLevelIn Param encParam) (encMMRLevelState D encD) := by
  obtain ⟨poly, hpoly⟩ := hDlen
  have _ : ComputableInPolyTime (fun p : Param × List UInt8 => leafHash (byteHash H p.1) p.2)
      (encProd encParam encUInt8List) encD :=
    computableInPolyTime_byteHash hH (.fst _ _) (computableInPolyTime_leafHashInput (.snd _ _))
  have hinitHs : ComputableInPolyTime
      (fun x : MMRLevelIn Param => x.xs.map (leafHash (byteHash H x.param)))
      (encMMRLevelIn Param encParam) (encList encD) := by realize_ppt
  refine (ComputableInPolyTime.iterateWith_spec
    (encIn := encMMRLevelIn Param encParam) (encPar := encProd encParam encUnary)
    (encState := encMMRLevelState D encD)
    (par := fun x => (x.param, x.targetH)) (count := fun x => x.peakH)
    (init := fun x => ⟨0, x.subIdx, x.xs.map (leafHash (byteHash H x.param)), []⟩)
    (step := fun p st => mmrLevelStep (byteHash H p.1) toBytes p.2 st)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_mmrLevelStep hH htoBytes)
    (fun x i st =>
      st.curH = i ∧ st.curIdx ≤ x.subIdx ∧ st.hs.length ≤ x.xs.length ∧ st.path.length ≤ i ∧
      (∀ d ∈ st.hs, (encD d).length ≤ poly.eval (encParam x.param).length) ∧
      (∀ d ∈ st.path, (encD d).length ≤ poly.eval (encParam x.param).length))
    (fun x => ⟨rfl, le_rfl, by simp, Nat.zero_le _,
      fun d hd => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd
        exact hpoly x.param _,
      by simp⟩)
    (fun x _ st _ ⟨hH, hIdx, hHs, hPl, hD1, hD2⟩ => by
      have hpairMem : ∀ d ∈ mmrPairLevel (byteHash H x.param) toBytes (st.curH + 1) st.hs,
          (encD d).length ≤ poly.eval (encParam x.param).length := fun d hd => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd
        exact hpoly x.param _
      unfold mmrLevelStep
      dsimp only
      by_cases hlt : st.curH < x.targetH
      · rw [ite_eq_left hlt]
        dsimp only
        refine ⟨by omega, hIdx, ?_, by omega, hpairMem, hD2⟩
        rw [length_mmrPairLevel]
        omega
      · rw [ite_eq_right hlt]
        dsimp only
        refine ⟨by omega, (Nat.div_le_self _ _).trans hIdx, ?_, ?_, hpairMem, fun d hd => ?_⟩
        · rw [length_mmrPairLevel]
          omega
        · simp
          omega
        · rcases List.mem_append.mp hd with hd' | hd'
          · exact hD2 d hd'
          · rw [List.mem_singleton.mp hd']
            set sIdx := if st.curIdx % 2 = 0 then st.curIdx + 1 else st.curIdx - 1
            by_cases hltS : sIdx < st.hs.length
            · rw [List.getD_eq_getElem _ _ hltS]
              exact hD1 _ (List.getElem_mem hltS)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hltS)]
              exact hpoly x.param _)
    (size := fun x => 2 * x.peakH + 2 * x.subIdx + 4 +
      (2 * x.xs.length + x.peakH) * (2 * poly.eval (encParam x.param).length + 1))
    (by
      have hpolyB := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (encMMRLevelIn_param_polyTime Param encParam .id').polyBounded_length
      growth_poly [hpolyB])
    (fun x _ st hi ⟨_, _, hHs, hPl, hD1, hD2⟩ => by
      have h1 := length_encList_le_mul encD hHs hD1
      have h2 := length_encList_le_mul encD (hPl.trans hi) hD2
      have hmul : (2 * x.xs.length + x.peakH) * (2 * poly.eval (encParam x.param).length + 1) =
          2 * (x.xs.length * (2 * poly.eval (encParam x.param).length + 1)) +
            x.peakH * (2 * poly.eval (encParam x.param).length + 1) := by
        rw [Nat.add_mul, Nat.mul_assoc]
      enc_len [encMMRLevelState_apply])).1

/-- Bottom-up level-by-level evaluator for `mmrPerfectRoot` avoiding exponential recursion. -/
def mmrPerfectRootFast {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (peakH : ℕ) (xs : List (List UInt8)) : D :=
  ((mmrLevelStep H toBytes peakH)^[peakH] ⟨0, 0, xs.map (leafHash H), []⟩).hs.headD (H [])

/-- `mmrPerfectRootFast` agrees with `mmrPerfectRoot` on every `2 ^ peakH`-leaf slice. -/
theorem mmrPerfectRootFast_eq {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {peakH : ℕ} {xs : List (List UInt8)} (hx : xs.length = 2 ^ peakH) :
    mmrPerfectRootFast H toBytes peakH xs = mmrPerfectRoot H toBytes peakH xs := by
  unfold mmrPerfectRootFast
  obtain ⟨_, _, hHs, _, _⟩ := mmrLevelStep_iter_invariants H toBytes peakH 0 xs peakH
  rw [hHs, mmrLevelHashes_headD H toBytes hx]

/-- `mmrPerfectRootFast` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`. -/
theorem computableInPolyTime_mmrPerfectRootFast {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {peakH : γ → ℕ} {xs : γ → List (List UInt8)}
    (hd : ComputableInPolyTime d encIn encParam)
    (hpeakH : ComputableInPolyTime peakH encIn encUnary)
    (hxs : ComputableInPolyTime xs encIn (encList encUInt8List)) :
    ComputableInPolyTime
      (fun x => mmrPerfectRootFast (byteHash H (d x)) toBytes (peakH x) (xs x)) encIn encD := by
  have hiter := (computableInPolyTime_mmrLevelIter hH hDlen htoBytes).comp
    (encMMRLevelIn_mk_polyTime Param encParam (encIn := encIn)
      (x0 := d) (x1 := peakH) (x2 := peakH) (x3 := fun _ => 0) (x4 := xs)
      hd hpeakH hpeakH (.const 0) hxs)
  have hhs := (encMMRLevelState_hs_polyTime D encD .id').comp hiter
  have hnil : ComputableInPolyTime (fun x => byteHash H (d x) []) encIn encD :=
    computableInPolyTime_byteHash hH hd (.const [])
  exact ComputableInPolyTime.listHeadDWithInput hhs hnil

/-- Bottom-up level-by-level evaluator for `mmrPerfectSubtreePath`. -/
def mmrSubtreePathFast {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (peakH targetH subIdx : ℕ) (xs : List (List UInt8)) : List D :=
  ((mmrLevelStep H toBytes targetH)^[peakH] ⟨0, subIdx, xs.map (leafHash H), []⟩).path

/-- `mmrSubtreePathFast` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`. -/
theorem computableInPolyTime_mmrSubtreePathFast {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : MMRLevelIn Param =>
        mmrSubtreePathFast (byteHash H x.param) toBytes x.peakH x.targetH x.subIdx x.xs)
      (encMMRLevelIn Param encParam) (encList encD) :=
  (encMMRLevelState_path_polyTime D encD .id').comp
    (computableInPolyTime_mmrLevelIter hH hDlen htoBytes)

/-- Any digest output by `mmrPerfectRootFast` respects the polynomial encoded-digest bound of
`H`. -/
theorem mmrPerfectRootFast_encLen_le {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8} {poly : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (d : Param) (k : ℕ) (l : List (List UInt8)) :
    (encD (mmrPerfectRootFast (byteHash H d) toBytes k l)).length ≤
      poly.eval (encParam d).length := by
  unfold mmrPerfectRootFast
  obtain ⟨_, _, hHs, _, _⟩ := mmrLevelStep_iter_invariants (byteHash H d) toBytes k 0 l k
  rw [hHs]
  have hall : ∀ m (y : D), y ∈ mmrLevelHashes (byteHash H d) toBytes l m →
      (encD y).length ≤ poly.eval (encParam d).length := by
    intro m
    induction m with
    | zero => intro y hy; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; exact hpoly d _
    | succ m _ =>
      intro y hy
      simp only [mmrLevelHashes, mmrPairLevel, List.mem_map] at hy
      obtain ⟨_, _, rfl⟩ := hy
      exact hpoly d _
  cases hcur : mmrLevelHashes (byteHash H d) toBytes l k with
  | nil => exact hpoly d _
  | cons a _ => exact hall k a (by simp [hcur])


/-- `mmrSubtreePathFast` agrees with `mmrPerfectSubtreePath` on every `2 ^ peakH`-leaf slice
whenever `targetH ≤ peakH` and `subIdx < 2 ^ (peakH - targetH)`. -/
theorem mmrSubtreePathFast_eq {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {peakH targetH subIdx : ℕ} {xs : List (List UInt8)}
    (hle : targetH ≤ peakH) (hsub : subIdx < 2 ^ (peakH - targetH))
    (hx : xs.length = 2 ^ peakH) :
    mmrSubtreePathFast H toBytes peakH targetH subIdx xs =
      mmrPerfectSubtreePath H toBytes peakH targetH subIdx xs :=
  mmrLevelStep_path_eq H toBytes hle hsub hx

end Cslib.Crypto.Protocols.Transparency
