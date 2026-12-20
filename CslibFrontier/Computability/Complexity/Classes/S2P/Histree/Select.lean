/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.S2P.Histree.Canonical

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD

/-!
# Deterministic symmetric `Histree` selector `selectDesc`

Zeyong Li's first-disagreement scanner (`Cslib.Complexity.findFirstDiff`), binary-tree descent
(`Cslib.Complexity.descentStep`), deterministic symmetric selector (`Cslib.Complexity.selectDesc`),
master soundness (`Cslib.Complexity.selectDesc_honest`), and polynomial-time certificates [Li2024].

## Main definitions

* `Cslib.Complexity.RootDiffState`, `Cslib.Complexity.encRootDiffState`,
  `Cslib.Complexity.findFirstDiff`.
* `Cslib.Complexity.DescentState`, `Cslib.Complexity.encDescentState`,
  `Cslib.Complexity.descentStep`, `Cslib.Complexity.selectDesc`.

## Main results

* `Cslib.Complexity.findFirstDiff_not_found_spec`, `Cslib.Complexity.findFirstDiff_found_spec`,
  `Cslib.Complexity.descentStep_final_spec`, `Cslib.Complexity.selectDesc_honest`.
* `Cslib.Complexity.computableInPolyTime_findFirstDiff`,
  `Cslib.Complexity.computableInPolyTime_descentIterate`,
  `Cslib.Complexity.computableInPolyTime_selectDesc`.

## References

* [Z. Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly
  Uniform*][Li2024]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-! ### Deterministic symmetric selector `selectDesc` -/

/-- State for scanning maximal roots of `De` for the first disagreement with `Dl`. -/
structure RootDiffState where
  /-- Current position along `De.uPath`. -/
  step : ℕ
  /-- Whether a disagreeing maximal root has been found. -/
  found : Bool
  /-- Path of the first disagreeing maximal root (when `found = true`). -/
  rp : List Bool
  /-- Label assigned to `rp` by `De`. -/
  ae : List Bool
  /-- Label assigned to `rp` by `Dl`. -/
  al : List Bool

/-- Framed structured encoding of `RootDiffState`. -/
enc_structure encRootDiffState : RootDiffState where
  step : encUnary, found : encBool, rp : encBits, ae : encBits, al : encBits

private def rootDiffStep (C : List Bool → List Bool) (N : ℕ) (De Dl : HistreeDesc)
    (st : RootDiffState) : RootDiffState :=
  let k := st.step
  if st.found then { st with step := k + 1 }
  else if De.uPath.getD k false then
    let rp := De.uPath.take k ++ [false]
    let ae := De.leftSeeds.getD ((De.uPath.take k).count true) []
    let al := (evalDesc C N Dl rp).getD []
    if ae != al then ⟨k + 1, true, rp, ae, al⟩
    else { st with step := k + 1 }
  else { st with step := k + 1 }

/-- Find the left-most maximal root of `De` where `De` and `Dl` disagree. -/
def findFirstDiff (C : List Bool → List Bool) (N : ℕ)
    (De Dl : HistreeDesc) : RootDiffState :=
  if !De.isFailed then
    let ae := De.rootSeed
    let al := (evalDesc C N Dl []).getD []
    if ae != al then ⟨0, true, [], ae, al⟩ else ⟨0, false, [], [], []⟩
  else
    let st := (rootDiffStep C N De Dl)^[De.uPath.length] ⟨0, false, [], [], []⟩
    if st.found then st
    else
      let rpL := De.uPath ++ [false]
      let alL := (evalDesc C N Dl rpL).getD []
      if De.vL != alL then ⟨De.uPath.length, true, rpL, De.vL, alL⟩
      else
        let rpR := De.uPath ++ [true]
        let alR := (evalDesc C N Dl rpR).getD []
        if De.vR != alR then ⟨De.uPath.length, true, rpR, De.vR, alR⟩
        else ⟨De.uPath.length, false, [], [], []⟩

/-- State for descending from a disagreeing node to either a colliding preimage or the lex-first
disagreeing leaf. -/
structure DescentState where
  /-- Whether a colliding internal preimage has been reached. -/
  done : Bool
  /-- Tie-break verdict (`wordLt ve vl`) recorded when `done = true`. -/
  pickEarly : Bool
  /-- Current tree path during descent. -/
  cur : List Bool
  /-- Label assigned to `cur` by `De`. -/
  ve : List Bool
  /-- Label assigned to `cur` by `Dl`. -/
  vl : List Bool

/-- Framed structured encoding of `DescentState`. -/
enc_structure encDescentState : DescentState where
  done : encBool, pickEarly : encBool, cur : encBits, ve : encBits, vl : encBits

/-- Single descent step from a disagreeing node toward a colliding preimage or lex-first
disagreeing leaf. -/
def descentStep (C : List Bool → List Bool) (N d : ℕ)
    (st : DescentState) : DescentState :=
  if st.done || decide (d ≤ st.cur.length) then st
  else
    let ye := clampOut C N st.ve
    let yl := clampOut C N st.vl
    if ye == yl then
      { st with done := true, pickEarly := BitString.wordLt st.ve st.vl }
    else if ye.take N != yl.take N then
      { st with cur := st.cur ++ [false], ve := ye.take N, vl := yl.take N }
    else
      { st with cur := st.cur ++ [true], ve := ye.drop N, vl := yl.drop N }

/-- **Zeyong Li's deterministic symmetric selector** `Select(C, D₁, D₂)` [Li2024].
`resolveLeaf j a₁ a₂ De` returns `true` to pick `a₁` (i.e. `De`) and `false` to pick `a₂` (`Dl`),
using `evalDesc C N De` to inspect strictly earlier agreed leaves `j' <_{lex} j`. -/
def selectDesc (C : List Bool → List Bool) (N d : ℕ)
    (resolveLeaf : List Bool → List Bool → List Bool → HistreeDesc → Bool)
    (D₁ D₂ : HistreeDesc) : HistreeDesc :=
  if !D₁.wellFormed N d then D₂
  else if !D₂.wellFormed N d then D₁
  else if D₁ == D₂ then D₁
  else
    let swapped := descStopLt D₂ D₁
    let De := if swapped then D₂ else D₁
    let Dl := if swapped then D₁ else D₂
    let diff := findFirstDiff C N De Dl
    let pickEarly : Bool :=
      if !diff.found then false
      else
        let final := (descentStep C N d)^[d] ⟨false, false, diff.rp, diff.ae, diff.al⟩
        if final.done then final.pickEarly
        else resolveLeaf final.cur final.ve final.vl De
    if pickEarly then De else Dl

/-! ### Correctness of `findFirstDiff` and `descentStep` -/

private theorem rootDiffStep_iterate_step (C : List Bool → List Bool) (N : ℕ)
    (De Dl : HistreeDesc) (m : ℕ) (st : RootDiffState) :
    ((rootDiffStep C N De Dl)^[m] st).step = st.step + m := by
  induction m generalizing st with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, show (rootDiffStep C N De Dl st).step = st.step + 1 by
      unfold rootDiffStep
      dsimp only
      split_ifs <;> rfl]
    omega

private theorem rootDiffStep_iterate_spec (C : List Bool → List Bool) (N : ℕ)
    (De Dl : HistreeDesc) (m : ℕ) :
    let st := (rootDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩
    (st.found = false ∧
      ∀ k < m, De.uPath.getD k false = true →
        De.leftSeeds.getD ((De.uPath.take k).count true) [] =
          (evalDesc C N Dl (De.uPath.take k ++ [false])).getD []) ∨
    (st.found = true ∧ ∃ k < m, De.uPath.getD k false = true ∧
      st.rp = De.uPath.take k ++ [false] ∧
      st.ae = De.leftSeeds.getD ((De.uPath.take k).count true) [] ∧
      st.al = (evalDesc C N Dl st.rp).getD [] ∧
      st.ae ≠ st.al ∧
      ∀ k' < k, De.uPath.getD k' false = true →
        De.leftSeeds.getD ((De.uPath.take k').count true) [] =
          (evalDesc C N Dl (De.uPath.take k' ++ [false])).getD []) := by
  induction m with
  | zero => exact Or.inl ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    set st := (rootDiffStep C N De Dl)^[m] ⟨0, false, [], [], []⟩
    rcases ih with ⟨hf, hall⟩ | ⟨hf, k, hk, hgk, hrp, hae, hal, hne, hprev⟩
    · have hstep : st.step = m := by
        simpa using rootDiffStep_iterate_step C N De Dl m ⟨0, false, [], [], []⟩
      unfold rootDiffStep
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hstep]
      by_cases hdiff : De.uPath.getD m false = true ∧
          De.leftSeeds.getD ((De.uPath.take m).count true) [] ≠
            (evalDesc C N Dl (De.uPath.take m ++ [false])).getD []
      · simp only [hdiff.1, ↓reduceIte, bne_iff_ne.2 hdiff.2]
        exact Or.inr ⟨trivial, m, Nat.lt_succ_self m, hdiff.1, rfl, rfl, trivial, hdiff.2, hall⟩
      · refine Or.inl ⟨?_, fun j hj hgj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim
          (fun hlt => hall j hlt hgj) fun h => ?_⟩
        · split_ifs with h1 h2
          · exact absurd (bne_iff_ne.1 h2) (fun h => hdiff ⟨h1, h⟩)
          · rfl
          · rfl
        · subst h
          exact of_not_not fun hne => hdiff ⟨hgj, hne⟩
    · have hst : rootDiffStep C N De Dl st = { st with step := st.step + 1 } := by
        simp [rootDiffStep, hf]
      rw [hst]
      exact Or.inr ⟨hf, k, Nat.lt_succ_of_lt hk, hgk, hrp, hae, hal, hne, hprev⟩

private theorem histreeDesc_eq_of_failed_roots_eq {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} (hDe : De.wellFormed N d = true) (hDl : Dl.wellFormed N d = true)
    (hfe : De.isFailed = true) (hfl : Dl.isFailed = true) (heq : De.uPath = Dl.uPath)
    (hvL : De.vL = (evalDesc C N Dl (De.uPath ++ [false])).getD [])
    (hvR : De.vR = (evalDesc C N Dl (De.uPath ++ [true])).getD [])
    (hls : ∀ k < De.uPath.length, De.uPath.getD k false = true →
      De.leftSeeds.getD ((De.uPath.take k).count true) [] =
        (evalDesc C N Dl (De.uPath.take k ++ [false])).getD []) :
    De = Dl := by
  obtain ⟨hrE, _, hlsE, _⟩ := (HistreeDesc.wellFormed_iff_of_isFailed_true hfe).1 hDe
  obtain ⟨hrL, _, hlsL, _⟩ := (HistreeDesc.wellFormed_iff_of_isFailed_true hfl).1 hDl
  have hvL_eq : De.vL = Dl.vL := by simpa [heq, evalDesc_failed_child hfl false] using hvL
  have hvR_eq : De.vR = Dl.vR := by simpa [heq, evalDesc_failed_child hfl true] using hvR
  have hls_eq : De.leftSeeds = Dl.leftSeeds := List.ext_getElem (by rw [hlsE, hlsL, heq])
    fun i hi₁ hi₂ => by
      obtain ⟨k, hk, hgk, hcnt⟩ := exists_index_count_true_eq De.uPath i (hlsE ▸ hi₁)
      have hev_k : evalDesc C N Dl (De.uPath.take k ++ [false]) =
          some (Dl.leftSeeds.getD i []) := by
        rw [heq] at hk hgk hcnt ⊢
        rw [evalDesc_failed_leftSibling hfl hk hgk, hcnt]
      have heq_i := hls k hk hgk
      rwa [hcnt, hev_k, Option.getD_some, List.getD_eq_getElem _ _ hi₁,
        List.getD_eq_getElem _ _ hi₂] at heq_i
  cases De
  cases Dl
  simp_all

private theorem evalDesc_append_eq_of_getD {C : List Bool → List Bool} {N : ℕ}
    {De Dl : HistreeDesc} (hle : descStopLt Dl De = false) {p v : List Bool}
    (he : evalDesc C N De p = some v) (hget : v = (evalDesc C N Dl p).getD []) (π : List Bool) :
    evalDesc C N De (p ++ π) = evalDesc C N Dl (p ++ π) := by
  obtain ⟨al, hal⟩ := Option.isSome_iff_exists.1
    (isSome_evalDesc_of_descStopLt_false hle (Option.isSome_iff_exists.2 ⟨v, he⟩))
  rw [hal, Option.getD_some] at hget
  rw [evalDesc_append he π, evalDesc_append hal π, hget]

private theorem postOrderLt_append_false_true (p π₁ π₂ : List Bool) :
    postOrderLt (p ++ false :: π₁) (p ++ true :: π₂) = true := by
  induction p with
  | nil => simp [postOrderLt_cons_cons]
  | cons _ _ ih => simpa [postOrderLt_cons_cons] using ih

private theorem evalDesc_eq_of_failed_roots {C : List Bool → List Bool} {N : ℕ}
    {De Dl : HistreeDesc} (hfe : De.isFailed = true) (hle : descStopLt Dl De = false)
    {u : List Bool} (hs : (evalDesc C N De u).isSome = true)
    (hleft : ∀ k < De.uPath.length, De.uPath.getD k false = true →
      (De.uPath.take k ++ [false]) <+: u →
      De.leftSeeds.getD ((De.uPath.take k).count true) [] =
        (evalDesc C N Dl (De.uPath.take k ++ [false])).getD [])
    (hvL : (De.uPath ++ [false]) <+: u →
      De.vL = (evalDesc C N Dl (De.uPath ++ [false])).getD [])
    (hvR : (De.uPath ++ [true]) <+: u →
      De.vR = (evalDesc C N Dl (De.uPath ++ [true])).getD []) :
    evalDesc C N De u = evalDesc C N Dl u := by
  rcases evalDesc_isSome_root_prefix hs with ⟨hbad, _⟩ | ⟨_, hroot⟩
  · exact absurd (hfe.symm.trans hbad) Bool.noConfusion
  · rcases hroot with ⟨k, hk, hgk, ⟨π, rfl⟩⟩ | ⟨π, rfl⟩ | ⟨π, rfl⟩
    · exact evalDesc_append_eq_of_getD hle (evalDesc_failed_leftSibling hfe hk hgk)
        (hleft k hk hgk (List.prefix_append _ π)) π
    · exact evalDesc_append_eq_of_getD hle (evalDesc_failed_child hfe false)
        (hvL (List.prefix_append _ π)) π
    · exact evalDesc_append_eq_of_getD hle (evalDesc_failed_child hfe true)
        (hvR (List.prefix_append _ π)) π

/-- When `findFirstDiff` finds no disagreeing maximal root of `De` against a distinct `Dl`
with `descStopLt Dl De = false`, `De` must fail at `De.uPath`, `De` and `Dl` agree on every node
in `De`'s domain, and `Dl` assigns a label at `De.uPath`. -/
theorem findFirstDiff_not_found_spec {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} (hDe : De.wellFormed N d = true) (hDl : Dl.wellFormed N d = true)
    (hne : De ≠ Dl) (hle : descStopLt Dl De = false)
    (hfound : (findFirstDiff C N De Dl).found = false) :
    De.isFailed = true ∧ De.uPath.length < d ∧
    (∀ u : List Bool, (evalDesc C N De u).isSome = true →
      evalDesc C N De u = evalDesc C N Dl u) ∧
    ∃ vl, evalDesc C N Dl De.uPath = some vl := by
  unfold findFirstDiff at hfound
  cases hfe : De.isFailed
  · simp only [hfe, Bool.not_false, ↓reduceIte] at hfound
    have hfl : Dl.isFailed = false :=
      Bool.eq_false_iff.2 fun h => by simp [descStopLt, h, hfe] at hle
    have hreq : De.rootSeed = Dl.rootSeed := of_not_not fun h => by
      simp [evalDesc_of_isFailed_false hfl, ggmEval_nil, bne_iff_ne.2 h] at hfound
    have hDe' := (HistreeDesc.wellFormed_iff_of_isFailed_false hfe).1 hDe
    have hDl' := (HistreeDesc.wellFormed_iff_of_isFailed_false hfl).1 hDl
    exfalso
    apply hne
    cases De
    cases Dl
    simp_all
  · simp only [hfe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfound
    have hu_lt_d := ((HistreeDesc.wellFormed_iff_of_isFailed_true hfe).1 hDe).2.1
    rcases rootDiffStep_iterate_spec C N De Dl De.uPath.length with
      ⟨hno_l, hls_eq⟩ | ⟨hfound_l, _⟩
    · simp only [hno_l, Bool.false_eq_true, ↓reduceIte] at hfound
      have hvL : De.vL = (evalDesc C N Dl (De.uPath ++ [false])).getD [] :=
        of_not_not fun h => by simp [bne_iff_ne.2 h] at hfound
      simp only [hvL, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hfound
      have hvR : De.vR = (evalDesc C N Dl (De.uPath ++ [true])).getD [] :=
        of_not_not fun h => by simp [bne_iff_ne.2 h] at hfound
      have hstrict : Dl.isFailed = false ∨ postOrderLt De.uPath Dl.uPath = true := by
        cases hfl : Dl.isFailed
        · exact Or.inl rfl
        · right
          simp only [descStopLt, hfl, hfe, Bool.not_true, Bool.false_or, Bool.true_and] at hle
          rcases postOrderLt_trichotomy De.uPath Dl.uPath with heq | hlt | hgt
          · exact absurd
              (histreeDesc_eq_of_failed_roots_eq hDe hDl hfe hfl heq hvL hvR hls_eq) hne
          · exact hlt
          · exact absurd (hgt.symm.trans hle) Bool.noConfusion
      exact ⟨rfl, hu_lt_d, fun _ hs => evalDesc_eq_of_failed_roots hfe hle hs
        (fun k hk hgk _ => hls_eq k hk hgk) (fun _ => hvL) (fun _ => hvR),
        Option.isSome_iff_exists.1 ((isSome_evalDesc_iff De.uPath).2 hstrict)⟩
    · simp [hfound_l] at hfound

private theorem evalDesc_eq_before_leftSibling {C : List Bool → List Bool} {N : ℕ}
    {De Dl : HistreeDesc} (hle : descStopLt Dl De = false) (hfe : De.isFailed = true)
    {k : ℕ} (hk : k < De.uPath.length) (hgk : De.uPath.getD k false = true)
    (hprev_k : ∀ k' < k, De.uPath.getD k' false = true →
      De.leftSeeds.getD ((De.uPath.take k').count true) [] =
        (evalDesc C N Dl (De.uPath.take k' ++ [false])).getD [])
    {u : List Bool} (hs : (evalDesc C N De u).isSome = true)
    (hnp : ¬((De.uPath.take k ++ [false]) <+: u))
    (hlt : postOrderLt u (De.uPath.take k ++ [false]) = true) :
    evalDesc C N De u = evalDesc C N Dl u := by
  have htake_succ : De.uPath.take (k + 1) = De.uPath.take k ++ [true] := by
    rw [List.take_succ_eq_append_getElem hk, ← List.getD_eq_getElem _ false hk, hgk]
  have huPath_pre : (De.uPath.take k ++ [true]) <+: De.uPath :=
    htake_succ ▸ List.take_prefix (k + 1) De.uPath
  have hcontra {r : List Bool} (hr : (De.uPath.take k ++ [true]) <+: r)
      (hru : postOrderLt r (De.uPath.take k ++ [false]) = true) : False := by
    obtain ⟨π, rfl⟩ := hr
    have hlt' : postOrderLt (De.uPath.take k ++ [false]) ((De.uPath.take k ++ [true]) ++ π) =
        true := by
      simpa [List.append_assoc] using postOrderLt_append_false_true (De.uPath.take k) [] π
    exact Bool.noConfusion ((postOrderLt_asymm hlt').symm.trans hru)
  refine evalDesc_eq_of_failed_roots hfe hle hs (fun k' hk' hgk' hpre => ?_)
    (fun hL => False.elim <| hcontra (huPath_pre.trans ((List.prefix_append _ _).trans hL)) hlt)
    (fun hR => False.elim <| hcontra (huPath_pre.trans ((List.prefix_append _ _).trans hR)) hlt)
  rcases lt_trichotomy k' k with hlt' | rfl | hgt'
  · exact hprev_k k' hlt' hgk'
  · exact absurd hpre hnp
  · have h1 : De.uPath.take k ++ [true] <+: De.uPath.take k' := by
      rw [← htake_succ, List.prefix_iff_eq_take, List.take_take,
        List.length_take_of_le (by omega), Nat.min_eq_left hgt']
    exact False.elim <| hcontra (h1.trans ((List.prefix_append _ _).trans hpre)) hlt

/-- When `findFirstDiff` reports a disagreement `diff`, `diff.rp` has length at most `d`,
evaluates to `diff.ae ≠ diff.al` under `De` and `Dl`, and `De`/`Dl` agree on every earlier node
outside `diff.rp`'s subtree. -/
theorem findFirstDiff_found_spec {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} (hDe : De.wellFormed N d = true)
    (hle : descStopLt Dl De = false) (hfound : (findFirstDiff C N De Dl).found = true) :
    let diff := findFirstDiff C N De Dl
    diff.rp.length ≤ d ∧
    evalDesc C N De diff.rp = some diff.ae ∧
    evalDesc C N Dl diff.rp = some diff.al ∧
    diff.ae ≠ diff.al ∧
    ∀ u : List Bool, (evalDesc C N De u).isSome = true →
      ¬(diff.rp <+: u) → postOrderLt u diff.rp = true →
      evalDesc C N De u = evalDesc C N Dl u := by
  have hdom_l {u ae : List Bool} (he : evalDesc C N De u = some ae) :
      ∃ al, evalDesc C N Dl u = some al :=
    Option.isSome_iff_exists.1
      (isSome_evalDesc_of_descStopLt_false hle (Option.isSome_iff_exists.2 ⟨ae, he⟩))
  let P (rp ae al : List Bool) : Prop :=
    rp.length ≤ d ∧ evalDesc C N De rp = some ae ∧ evalDesc C N Dl rp = some al ∧ ae ≠ al ∧
      ∀ u : List Bool, (evalDesc C N De u).isSome = true → ¬(rp <+: u) →
        postOrderLt u rp = true → evalDesc C N De u = evalDesc C N Dl u
  change P (findFirstDiff C N De Dl).rp (findFirstDiff C N De Dl).ae (findFirstDiff C N De Dl).al
  unfold findFirstDiff at hfound ⊢
  cases hfe : De.isFailed
  · simp only [hfe, Bool.not_false, ↓reduceIte] at hfound ⊢
    have hne_r : De.rootSeed ≠ (evalDesc C N Dl []).getD [] := fun h => by simp [h] at hfound
    have he0 : evalDesc C N De [] = some De.rootSeed := evalDesc_of_isFailed_false hfe []
    obtain ⟨al0, hal0⟩ := hdom_l he0
    simp only [bne_iff_ne.2 hne_r, ↓reduceIte]
    exact ⟨Nat.zero_le d, he0, by simp [hal0], by simpa [hal0] using hne_r,
      fun _ _ hnp _ => absurd List.nil_prefix hnp⟩
  · simp only [hfe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
    have hu_lt_d := ((HistreeDesc.wellFormed_iff_of_isFailed_true hfe).1 hDe).2.1
    rcases rootDiffStep_iterate_spec C N De Dl De.uPath.length with
      ⟨hno_l, hall_l⟩ | ⟨hfound_l, k, hk, hgk, hrp, hae, hal, hne_a, hprev_k⟩
    · simp only [hno_l, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
      have hchild_spec (b : Bool)
          (hvb : (if b then De.vR else De.vL) ≠ (evalDesc C N Dl (De.uPath ++ [b])).getD [])
          (hvL_eq : b = true → De.vL = (evalDesc C N Dl (De.uPath ++ [false])).getD []) :
          P (De.uPath ++ [b]) (if b then De.vR else De.vL)
            ((evalDesc C N Dl (De.uPath ++ [b])).getD []) := by
        have he0 := evalDesc_failed_child (C := C) (N := N) hfe b
        obtain ⟨al0, hal0⟩ := hdom_l he0
        refine ⟨by simp [hu_lt_d], he0, by simp [hal0], hvb, fun u hs hnp hlt =>
          evalDesc_eq_of_failed_roots hfe hle hs (fun k hk hgk _ => hall_l k hk hgk) ?_ ?_⟩
        · cases b
          · exact fun h => absurd h hnp
          · exact fun _ => hvL_eq rfl
        · cases b
          · rintro ⟨π, rfl⟩
            have hlt' : postOrderLt (De.uPath ++ [false]) ((De.uPath ++ [true]) ++ π) = true := by
              simpa [List.append_assoc] using postOrderLt_append_false_true De.uPath [] π
            exact absurd ((postOrderLt_asymm hlt').symm.trans hlt) Bool.noConfusion
          · exact fun h => absurd h hnp
      by_cases hvL : De.vL ≠ (evalDesc C N Dl (De.uPath ++ [false])).getD []
      · simp only [bne_iff_ne.2 hvL, ↓reduceIte]
        exact hchild_spec false hvL (fun h => Bool.noConfusion h)
      · push Not at hvL
        simp only [hvL, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
        have hvR : De.vR ≠ (evalDesc C N Dl (De.uPath ++ [true])).getD [] := fun h => by
          simp [h] at hfound
        simp only [bne_iff_ne.2 hvR, ↓reduceIte]
        exact hchild_spec true hvR (fun _ => hvL)
    · simp only [hfound_l, ↓reduceIte]
      have he0 := evalDesc_failed_leftSibling (C := C) (N := N) hfe hk hgk
      obtain ⟨al0, hal0⟩ := hdom_l he0
      have hrp_le : (De.uPath.take k ++ [false]).length ≤ d := by
        simp [Nat.min_eq_left hk.le, hk.trans hu_lt_d]
      exact ⟨hrp ▸ hrp_le, hrp ▸ hae ▸ he0, by rw [hrp, hal, hrp, hal0, Option.getD_some], hne_a,
        fun u hs hnp hlt => evalDesc_eq_before_leftSibling hle hfe hk hgk hprev_k hs
          (hrp ▸ hnp) (hrp ▸ hlt)⟩

private def DescentInv (C : List Bool → List Bool) (N d : ℕ) (De Dl : HistreeDesc)
    (rp : List Bool) (m : ℕ) (st : DescentState) : Prop :=
  rp <+: st.cur ∧ st.cur.length ≤ d ∧
  (st.done = false → st.cur.length = min d (rp.length + m)) ∧
  evalDesc C N De st.cur = some st.ve ∧
  evalDesc C N Dl st.cur = some st.vl ∧
  st.ve ≠ st.vl ∧
  (∀ u : List Bool, rp <+: u →
    (∃ k, rp.length ≤ k ∧ k < st.cur.length ∧
      st.cur.getD k false = true ∧ (st.cur.take k ++ [false]) <+: u) →
    evalDesc C N De u = evalDesc C N Dl u) ∧
  (st.done = true →
    st.cur.length < d ∧ clampOut C N st.ve = clampOut C N st.vl ∧
    st.pickEarly = BitString.wordLt st.ve st.vl)

private theorem descentStep_iterate_inv {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} {rp ae al : List Bool} (hrp_len : rp.length ≤ d)
    (he_rp : evalDesc C N De rp = some ae) (hl_rp : evalDesc C N Dl rp = some al)
    (hne_rp : ae ≠ al) (m : ℕ) :
    DescentInv C N d De Dl rp m ((descentStep C N d)^[m] ⟨false, false, rp, ae, al⟩) := by
  induction m with
  | zero =>
    exact ⟨List.prefix_rfl, hrp_len, fun _ => by simp [Nat.min_eq_right hrp_len], he_rp, hl_rp,
      hne_rp, fun _ _ ⟨_, hge, hlt, _⟩ => absurd hlt (Nat.not_lt_of_ge hge),
      fun h => Bool.noConfusion h⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set st := (descentStep C N d)^[m] ⟨false, false, rp, ae, al⟩
    obtain ⟨hpre, hlen, hprog, he, hl, hne, hleft, hdone⟩ := ih
    unfold descentStep
    cases hnd : st.done
    · by_cases hlt_d : st.cur.length < d
      · simp only [Bool.false_or, decide_eq_false (Nat.not_le_of_lt hlt_d),
          Bool.false_eq_true, ↓reduceIte]
        set ye := clampOut C N st.ve
        set yl := clampOut C N st.vl
        by_cases hye : ye = yl
        · simp only [beq_iff_eq.2 hye, ↓reduceIte]
          exact ⟨hpre, hlen, fun h => Bool.noConfusion h, he, hl, hne, hleft,
            fun _ => ⟨hlt_d, hye, rfl⟩⟩
        · simp only [beq_eq_false_iff_ne.2 hye, Bool.false_eq_true, ↓reduceIte]
          have hbr (b : Bool) (hne' : ggmStep C N st.ve b ≠ ggmStep C N st.vl b)
              (hlast : b = true → ye.take N = yl.take N) :
              DescentInv C N d De Dl rp (m + 1)
                ⟨false, st.pickEarly, st.cur ++ [b], ggmStep C N st.ve b,
                  ggmStep C N st.vl b⟩ := by
            refine ⟨hpre.trans (List.prefix_append st.cur [b]), by simp [hlt_d], fun _ => ?_,
              evalDesc_append he [b], evalDesc_append hl [b], hne',
              fun u hu ⟨k, hge, hkl, hbit, hpre_u⟩ => ?_,
              fun h => Bool.noConfusion h⟩
            · have hp := hprog hnd
              simp only [List.length_append, List.length_singleton]
              omega
            · simp only [List.length_append, List.length_singleton] at hkl
              rcases Nat.lt_succ_iff_lt_or_eq.1 hkl with hkl' | rfl
              · exact hleft u hu ⟨k, hge, hkl', by rwa [List.getD_append _ _ _ _ hkl'] at hbit,
                  by rwa [List.take_append_of_le_length hkl'.le] at hpre_u⟩
              · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
                  at hbit
                obtain ⟨π, rfl⟩ := List.take_left ▸ hpre_u
                rw [evalDesc_append (evalDesc_append he [false]) π,
                  evalDesc_append (evalDesc_append hl [false]) π]
                simpa [ggmEval, ggmStep] using
                  congrArg (fun v => some (ggmEval C N v π)) (hlast hbit)
          by_cases htk : ye.take N = yl.take N
          · simp only [htk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have hdp_ne : ye.drop N ≠ yl.drop N := fun hdp => hye (by
              rw [← List.take_append_drop N ye, ← List.take_append_drop N yl, htk, hdp])
            exact hbr true hdp_ne fun _ => htk
          · simp only [bne_iff_ne.2 htk, ↓reduceIte]
            exact hbr false htk fun hb => Bool.noConfusion hb
      · simp only [Bool.false_or, decide_eq_true (Nat.le_of_not_lt hlt_d), ↓reduceIte]
        have hp := hprog hnd
        exact ⟨hpre, hlen, fun _ => by omega, he, hl, hne, hleft, hdone⟩
    · simp only [Bool.true_or, ↓reduceIte]
      exact ⟨hpre, hlen, fun h => Bool.noConfusion (hnd.symm.trans h), he, hl, hne, hleft, hdone⟩

/-- Terminal specification of `d` iterations of `descentStep` from a root disagreement `rp`:
the final node `final.cur` has length at most `d` and disagrees between `De` and `Dl`, every
post-order-earlier node of length at most `d` is in `De`'s domain and agrees between `De` and `Dl`,
and `final.done` characterizes whether descent stopped early at an internal collision or reached a
depth-`d` leaf. -/
theorem descentStep_final_spec {C : List Bool → List Bool} {N d : ℕ}
    {De Dl : HistreeDesc} {rp ae al : List Bool} (hrp_len : rp.length ≤ d)
    (he_rp : evalDesc C N De rp = some ae) (hl_rp : evalDesc C N Dl rp = some al)
    (hne_rp : ae ≠ al)
    (hbefore_rp : ∀ u : List Bool, (evalDesc C N De u).isSome = true →
      ¬(rp <+: u) → postOrderLt u rp = true → evalDesc C N De u = evalDesc C N Dl u) :
    let final := (descentStep C N d)^[d] ⟨false, false, rp, ae, al⟩
    final.cur.length ≤ d ∧
    evalDesc C N De final.cur = some final.ve ∧
    evalDesc C N Dl final.cur = some final.vl ∧
    final.ve ≠ final.vl ∧
    (∀ u : List Bool, u.length ≤ d → postOrderLt u final.cur = true →
      (evalDesc C N De u).isSome = true ∧ evalDesc C N De u = evalDesc C N Dl u) ∧
    (final.done = true →
      final.cur.length < d ∧ clampOut C N final.ve = clampOut C N final.vl ∧
      final.pickEarly = BitString.wordLt final.ve final.vl) ∧
    (final.done = false → final.cur.length = d) := by
  dsimp only
  obtain ⟨hpre, hlen, hprog, he, hl, hne, hleft, hdone⟩ :=
    descentStep_iterate_inv hrp_len he_rp hl_rp hne_rp d
  set final := (descentStep C N d)^[d] ⟨false, false, rp, ae, al⟩
  have hnd_eq : final.done = false → final.cur.length = d := fun hnd => by
    simpa [Nat.min_eq_left (Nat.le_add_left d rp.length)] using hprog hnd
  refine ⟨hlen, he, hl, hne, fun u hu_len hlt => ?_, hdone, hnd_eq⟩
  have hs_e : (evalDesc C N De u).isSome = true :=
    (isSome_evalDesc_iff u).2
      (((isSome_evalDesc_iff final.cur).1 (Option.isSome_iff_exists.2 ⟨_, he⟩)).imp_right
        (postOrderLt_trans hlt))
  refine ⟨hs_e, ?_⟩
  by_cases hu_pre : rp <+: u
  · have hchild (b : Bool) (hb : (final.cur ++ [b]) <+: u) :
        evalDesc C N De u = evalDesc C N Dl u := by
      obtain ⟨π, rfl⟩ := hb
      have hdone_t : final.done = true := Bool.eq_true_of_not_eq_false fun hd => by
        simp only [List.length_append, List.length_singleton, hnd_eq hd] at hu_len
        omega
      rw [evalDesc_append (evalDesc_append he [b]), evalDesc_append (evalDesc_append hl [b])]
      simp [ggmEval, ggmStep, (hdone hdone_t).2.1]
    rcases (postOrderLt_iff_prefix_cases u final.cur).2 hlt with ⟨k, hkf, hfk, hpre_u⟩ | hL | hR
    · have hge_rp : rp.length ≤ k := Nat.le_of_not_lt fun hlt_rp => by
        obtain ⟨_, hu_eq⟩ := hpre_u
        obtain ⟨_, rfl⟩ := hu_pre
        obtain ⟨_, hfeq⟩ := hpre
        have hget := congrArg (fun l => l.getD k false) hu_eq
        rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp [hkf.le]),
          List.length_take_of_le hkf.le, Nat.sub_self, List.singleton_append,
          List.getD_cons_zero, List.getD_append _ _ _ _ hlt_rp] at hget
        rw [← hfeq, List.getD_append _ _ _ _ hlt_rp] at hfk
        exact Bool.noConfusion (hget.trans hfk)
      exact hleft u hu_pre ⟨k, hge_rp, hkf, hfk, hpre_u⟩
    · exact hchild false hL
    · exact hchild true hR
  · refine hbefore_rp u hs_e hu_pre ?_
    obtain ⟨_ | ⟨b, rest⟩, hsuf⟩ := hpre
    · exact (List.append_nil _ ▸ hsuf) ▸ hlt
    · have hcb : (rp ++ [b]) <+: final.cur := ⟨rest, by simpa [List.append_assoc] using hsuf⟩
      exact postOrderLt_trans hlt ((postOrderLt_iff_prefix_cases final.cur rp).1
        (by cases b <;> simp [hcb]))

/-! ### Soundness of `selectDesc` -/

private theorem selectDesc_inner_honest {C : List Bool → List Bool} {N d : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N)
    {resolveLeaf : List Bool → List Bool → List Bool → HistreeDesc → Bool}
    (hres : ∀ (j a₁ a₂ : List Bool) (De : HistreeDesc),
      j.length = d → a₁.length = N → a₂.length = N → a₁ ≠ a₂ → (a₁ = f j ∨ a₂ = f j) →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        (evalDesc C N De j').getD [] = f j') →
      resolveLeaf j a₁ a₂ De = decide (a₁ = f j))
    {De Dl : HistreeDesc} (hDe : De.wellFormed N d = true) (hDl : Dl.wellFormed N d = true)
    (hne : De ≠ Dl) (hle : descStopLt Dl De = false)
    (hor : De = canonicalHistreeDesc C N d f ∨ Dl = canonicalHistreeDesc C N d f) :
    (let diff := findFirstDiff C N De Dl
      let pickEarly : Bool :=
        if !diff.found then false
        else
          let final := (descentStep C N d)^[d] ⟨false, false, diff.rp, diff.ae, diff.al⟩
          if final.done then final.pickEarly
          else resolveLeaf final.cur final.ve final.vl De
      if pickEarly then De else Dl) = canonicalHistreeDesc C N d f := by
  set Dstar := canonicalHistreeDesc C N d f
  have hleaf (j v : List Bool) (hj : j.length = d) (hv : evalDesc C N Dstar j = some v) :
      v = f j := (evalDesc_canonicalHistreeDesc_spec hf hv).1 hj
  dsimp only
  set diff := findFirstDiff C N De Dl
  cases hfound : diff.found
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨hfe, _, hagree, b, hb⟩ := findFirstDiff_not_found_spec hDe hDl hne hle hfound
    have hb_len := length_of_evalDesc_eq_some hDl hb
    have hCb : C b = De.vL ++ De.vR := by
      have hc (bit : Bool) : (if bit then De.vR else De.vL) = ggmStep C N b bit :=
        Option.some.inj <| ((evalDesc_failed_child hfe bit).symm.trans
          (hagree _ (Option.isSome_iff_exists.2 ⟨_, evalDesc_failed_child hfe bit⟩))).trans
          (by simpa [ggmEval] using evalDesc_append hb [bit])
      rw [show De.vL = ggmStep C N b false from hc false,
        show De.vR = ggmStep C N b true from hc true]
      simp [ggmStep, clampOut_eq (hC b hb_len), List.take_append_drop]
    rcases hor with rfl | rfl
    · exact absurd hCb (canonicalHistreeDesc_failed_not_in_range hf hfe b hb_len)
    · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hrp_le, he_rp, hl_rp, hne_rp, hbefore_rp⟩ :=
      findFirstDiff_found_spec (C := C) (N := N) hDe hle hfound
    obtain ⟨_, he, hl, hvne, hbefore_f, hdone, hnd⟩ :=
      descentStep_final_spec hrp_le he_rp hl_rp hne_rp hbefore_rp
    set final := (descentStep C N d)^[d] ⟨false, false, diff.rp, diff.ae, diff.al⟩
    have hve_len := length_of_evalDesc_eq_some hDe he
    have hvl_len := length_of_evalDesc_eq_some hDl hl
    cases hfd : final.done
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcd := hnd hfd
      have hleft' : ∀ j' : List Bool, j'.length = d →
          BitString.binaryValue j' < BitString.binaryValue final.cur →
          (evalDesc C N De j').getD [] = f j' := fun j' hj' hlt => by
        obtain ⟨hsome, heq⟩ := hbefore_f j' hj'.le (by
          simpa [postOrderLt, BitString.wordLt, hj', hcd] using
            (wordLt_iff_binaryValue_lt (hj'.trans hcd.symm)).2 hlt)
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
        rw [hv, Option.getD_some, hleaf j' v hj' (hor.elim (· ▸ hv) (· ▸ heq.symm.trans hv))]
      rw [hres final.cur final.ve final.vl De hcd hve_len hvl_len hvne
        (hor.elim (fun h => Or.inl (hleaf _ _ hcd (h ▸ he)))
          (fun h => Or.inr (hleaf _ _ hcd (h ▸ hl)))) hleft']
      rcases hor with rfl | rfl
      · simp [hleaf _ _ hcd he]
      · simp [show final.ve ≠ f final.cur from (hleaf _ _ hcd hl) ▸ hvne]
    · simp only [↓reduceIte]
      obtain ⟨hlt_d, hclamp, hpick⟩ := hdone hfd
      rw [clampOut_eq (hC final.ve hve_len), clampOut_eq (hC final.vl hvl_len)] at hclamp
      have hbv_ne : BitString.binaryValue final.ve ≠ BitString.binaryValue final.vl := fun h =>
        hvne (BitString.binaryValue_injective_of_length_eq (hve_len.trans hvl_len.symm) h)
      have hlt_iff := wordLt_iff_binaryValue_lt (hve_len.trans hvl_len.symm)
      rw [hpick]
      rcases hor with rfl | rfl
      · have := (evalDesc_canonicalHistreeDesc_spec hf he).2
          hlt_d final.vl hvl_len hclamp.symm
        simp [hlt_iff.2 (by omega)]
      · have := (evalDesc_canonicalHistreeDesc_spec hf hl).2
          hlt_d final.ve hve_len hclamp
        simp [Bool.eq_false_iff.2 fun hw => (by omega : ¬_ < _) (hlt_iff.1 hw)]

/-- **Master soundness of `selectDesc`** [Li2024]: if `resolveLeaf` identifies the
honest value `f j` whenever `evalDesc C N De` agrees with `f` on all strictly lex-earlier leaves,
then `selectDesc` selects `D* := canonicalHistreeDesc C N d f` against every challenger `D'`. -/
theorem selectDesc_honest {C : List Bool → List Bool} {N d : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {f : List Bool → List Bool} (hf : ∀ j, j.length = d → (f j).length = N)
    {resolveLeaf : List Bool → List Bool → List Bool → HistreeDesc → Bool}
    (hres : ∀ (j a₁ a₂ : List Bool) (De : HistreeDesc),
      j.length = d → a₁.length = N → a₂.length = N → a₁ ≠ a₂ → (a₁ = f j ∨ a₂ = f j) →
      (∀ j' : List Bool, j'.length = d → BitString.binaryValue j' < BitString.binaryValue j →
        (evalDesc C N De j').getD [] = f j') →
      resolveLeaf j a₁ a₂ De = decide (a₁ = f j))
    (D' : HistreeDesc) :
    let Dstar := canonicalHistreeDesc C N d f
    selectDesc C N d resolveLeaf Dstar D' = Dstar ∧
    selectDesc C N d resolveLeaf D' Dstar = Dstar := by
  intro Dstar
  have hwfStar : Dstar.wellFormed N d = true := canonicalHistreeDesc_wellFormed hf
  have hsym (D₁ D₂ : HistreeDesc) (hor : D₁ = Dstar ∨ D₂ = Dstar) :
      selectDesc C N d resolveLeaf D₁ D₂ = Dstar := by
    unfold selectDesc
    cases hw1 : D₁.wellFormed N d
    · simpa using hor.elim (fun h => absurd (h ▸ hwfStar) (by simp [hw1])) id
    · cases hw2 : D₂.wellFormed N d
      · simpa using hor.elim id (fun h => absurd (h ▸ hwfStar) (by simp [hw2]))
      · by_cases heq : D₁ = D₂
        · subst heq
          simpa using hor.elim id id
        · simp only [Bool.not_true, Bool.false_eq_true, beq_eq_false_iff_ne.2 heq, ↓reduceIte]
          cases hsw : descStopLt D₂ D₁
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact selectDesc_inner_honest hC hf hres hw1 hw2 heq hsw hor
          · simp only [↓reduceIte]
            exact selectDesc_inner_honest hC hf hres hw2 hw1 (Ne.symm heq)
              (descStopLt_asymm hsw) hor.symm
  exact ⟨hsym Dstar D' (Or.inl rfl), hsym D' Dstar (Or.inr rfl)⟩

/-! ### Polynomial-time certificates for `findFirstDiff`, `descentStep`, and `selectDesc` -/

@[local fun_prop]
private theorem computableInPolyTime_bits_beq {α : Type} {encIn : α ↪ List Bool}
    {f g : α → List Bool} (hf : ComputableInPolyTime f encIn encBits)
    (hg : ComputableInPolyTime g encIn encBits) :
    ComputableInPolyTime (fun a => f a == g a) encIn encBool :=
  ComputableInPolyTime.beq hf hg

@[local fun_prop]
private theorem computableInPolyTime_bits_bne {α : Type} {encIn : α ↪ List Bool}
    {f g : α → List Bool} (hf : ComputableInPolyTime f encIn encBits)
    (hg : ComputableInPolyTime g encIn encBits) :
    ComputableInPolyTime (fun a => f a != g a) encIn encBool :=
  ComputableInPolyTime.bne hf hg

/-- `findFirstDiff` is computable in polynomial time when `C` is. -/
theorem computableInPolyTime_findFirstDiff {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {De Dl : γ → HistreeDesc}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hDe : ComputableInPolyTime De encIn encHistreeDesc)
    (hDl : ComputableInPolyTime Dl encIn encHistreeDesc)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => findFirstDiff (C (par a)) (N a) (De a) (Dl a))
      encIn encRootDiffState := by
  have hstep : ComputableInPolyTime
      (fun p : γ × RootDiffState => rootDiffStep (C (par p.1)) (N p.1) (De p.1) (Dl p.1) p.2)
      (encProd encIn encRootDiffState) encRootDiffState := by
    have _ := computableInPolyTime_evalDesc (encIn := encProd encIn encRootDiffState) (C := C)
      (par := fun p : γ × RootDiffState => par p.1) (N := fun p => N p.1)
      (D := fun p => Dl p.1) (node := fun p => (De p.1).uPath.take p.2.step ++ [false])
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hC
    unfold rootDiffStep
    dsimp only
    fun_prop
  have _ : ComputableInPolyTime
      (fun a => (rootDiffStep (C (par a)) (N a) (De a) (Dl a))^[(De a).uPath.length]
        ⟨0, false, [], [], []⟩) encIn encRootDiffState := by
    refine ComputableInPolyTime.iterateWithInput_of_bounded_growth
      (by fun_prop) (by fun_prop) hstep
      (growth := fun a =>
        2 * (De a).uPath.length + 2 * (encHistreeDesc (De a)).length +
          (encHistreeDesc (Dl a)).length + N a + 10)
      ⟨by growth_poly, fun a st => ?_⟩
    unfold rootDiffStep
    dsimp only
    split_ifs <;>
      simp only [encRootDiffState_apply, length_encProd, encUnary_apply, encBool_apply,
        encBits_apply, List.length_replicate, List.length_singleton, List.length_append,
        List.length_take]
    all_goals try omega
    have h1 := (De a).length_getD_leftSeeds_le_enc (((De a).uPath.take st.step).count true)
    have h2 : ((evalDesc (C (par a)) (N a) (Dl a) ((De a).uPath.take st.step ++ [false])).getD
        []).length ≤ N a + (encHistreeDesc (Dl a)).length := by
      cases hv : evalDesc (C (par a)) (N a) (Dl a) ((De a).uPath.take st.step ++ [false]) with
      | none => simp
      | some v => exact length_of_evalDesc_eq_some_le hv
    omega
  have _ := computableInPolyTime_evalDesc (encIn := encIn) hpar hN hDl
    (ComputableInPolyTime.const []) hC
  have _ := computableInPolyTime_evalDesc (encIn := encIn) hpar hN hDl
    (by fun_prop : ComputableInPolyTime (fun a => (De a).uPath ++ [false]) encIn encBits) hC
  have _ := computableInPolyTime_evalDesc (encIn := encIn) hpar hN hDl
    (by fun_prop : ComputableInPolyTime (fun a => (De a).uPath ++ [true]) encIn encBits) hC
  unfold findFirstDiff
  dsimp only
  fun_prop

/-- Iterating `descentStep` `d` times from a `RootDiffState` is computable in polynomial time when
`C` and the initial difference state are. -/
theorem computableInPolyTime_descentIterate {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N d : γ → ℕ} {diffFn : γ → RootDiffState}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hdiff : ComputableInPolyTime diffFn encIn encRootDiffState)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime
      (fun a => (descentStep (C (par a)) (N a) (d a))^[d a]
        ⟨false, false, (diffFn a).rp, (diffFn a).ae, (diffFn a).al⟩)
      encIn encDescentState := by
  have hstep : ComputableInPolyTime
      (fun p : γ × DescentState => descentStep (C (par p.1)) (N p.1) (d p.1) p.2)
      (encProd encIn encDescentState) encDescentState := by
    have _ := computableInPolyTime_clampOut (encIn := encProd encIn encDescentState) (C := C)
      (par := fun p : γ × DescentState => par p.1) (N := fun p => N p.1)
      (v := fun p => p.2.ve) (by fun_prop) (by fun_prop) (by fun_prop) hC
    have _ := computableInPolyTime_clampOut (encIn := encProd encIn encDescentState) (C := C)
      (par := fun p : γ × DescentState => par p.1) (N := fun p => N p.1)
      (v := fun p => p.2.vl) (by fun_prop) (by fun_prop) (by fun_prop) hC
    unfold descentStep
    dsimp only
    fun_prop
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth
    hd (by fun_prop) hstep (growth := fun a => 3 * N a + 2)
    ⟨by growth_poly, fun a st => ?_⟩
  unfold descentStep
  dsimp only
  split_ifs <;>
    simp only [encDescentState_apply, length_encProd, encBool_apply, encBits_apply,
      List.length_singleton, List.length_append, List.length_take, List.length_drop,
      length_clampOut] <;>
    omega

/-- `selectDesc` is computable in polynomial time when `C` and `resolveLeaf` are. -/
theorem computableInPolyTime_selectDesc {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N d : γ → ℕ} {D₁ D₂ : γ → HistreeDesc}
    {C : π → List Bool → List Bool}
    {resolveLeaf : π → List Bool → List Bool → List Bool → HistreeDesc → Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hD₁ : ComputableInPolyTime D₁ encIn encHistreeDesc)
    (hD₂ : ComputableInPolyTime D₂ encIn encHistreeDesc)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits)
    (hres : ComputableInPolyTime
      (fun p : π × (List Bool × (List Bool × (List Bool × HistreeDesc))) =>
        resolveLeaf p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encP (encProd encBits (encProd encBits (encProd encBits encHistreeDesc)))) encBool) :
    ComputableInPolyTime (fun a => selectDesc (C (par a)) (N a) (d a)
      (resolveLeaf (par a)) (D₁ a) (D₂ a)) encIn encHistreeDesc := by
  let De : γ → HistreeDesc := fun a => if descStopLt (D₂ a) (D₁ a) then D₂ a else D₁ a
  let Dl : γ → HistreeDesc := fun a => if descStopLt (D₂ a) (D₁ a) then D₁ a else D₂ a
  have hDe : ComputableInPolyTime De encIn encHistreeDesc := by fun_prop
  have hDl : ComputableInPolyTime Dl encIn encHistreeDesc := by fun_prop
  have hdiff := computableInPolyTime_findFirstDiff hpar hN hDe hDl hC
  let finalFn : γ → DescentState := fun a =>
    (descentStep (C (par a)) (N a) (d a))^[d a]
      ⟨false, false, (findFirstDiff (C (par a)) (N a) (De a) (Dl a)).rp,
        (findFirstDiff (C (par a)) (N a) (De a) (Dl a)).ae,
        (findFirstDiff (C (par a)) (N a) (De a) (Dl a)).al⟩
  have hfinal : ComputableInPolyTime finalFn encIn encDescentState :=
    computableInPolyTime_descentIterate hpar hN hd hdiff hC
  have _ : ComputableInPolyTime
      (fun a => resolveLeaf (par a) (finalFn a).cur (finalFn a).ve (finalFn a).vl (De a))
      encIn encBool :=
    hres.comp (by fun_prop : ComputableInPolyTime
      (fun a => (par a, (finalFn a).cur, (finalFn a).ve, (finalFn a).vl, De a)) encIn _)
  have _ : ComputableInPolyTime
      (fun a => if !(findFirstDiff (C (par a)) (N a) (De a) (Dl a)).found then false
        else if (finalFn a).done then (finalFn a).pickEarly
        else resolveLeaf (par a) (finalFn a).cur (finalFn a).ve (finalFn a).vl (De a))
      encIn encBool := by fun_prop
  unfold selectDesc
  dsimp only
  fun_prop

end Cslib.Complexity
