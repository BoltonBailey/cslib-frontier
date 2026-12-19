/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.Canonicalizer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Core
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
public import Mathlib.Analysis.Complex.Exponential

import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Macro-tree decomposition, conditional expectations, and deduplication for Tal `#FormulaSAT`

Computable read-once macro-tree decomposition (`nnfDecomp`, `macroTreeDecompToks`,
`reassembleMacroTree`), exact integer conditional-expectation greedy variable selection
(`chooseFreeSet`) with McDiarmid tail bounds (`chooseFreeSet_spec`), and
radix-sort key injectivity and sorted run-length deduplication (`toksKey`, `dedupSorted`)
supporting Tal's deterministic subexponential-savings `#FormulaSAT` algorithm for subcubic De
Morgan formulas.

## Main definitions

* `MacroTree`, `nnfDecomp`, `MacroTok`, `SpineState`, `macroTreeDecompToks`,
  `reassembleMacroTok`, `reassembleMacroTree`: read-once macro-tree decomposition into
  `≤ 2 * k`-leaf components and canonicalizing reassembly after restriction.
* `ChooseFreeState`, `chooseFreeStep`, `chooseFreeSet`:
  deterministic conditional-expectation free-set selector using exact integer-scaled expectations
  and binomial tails.
* `toksKey`, `dedupRun`, `dedupSorted`: self-delimiting radix-sort keys and streaming run-length
  deduplication.

## Main results

* `nnfDecomp_spec`, `macroTreeDecompToks_eq`, `spineWalkStep_bounds`,
  `reassembleMacroTree_spec`: structural, token-level, and semantic invariants of macro-tree
  decomposition and canonicalized reassembly.
* `chooseFreeSet_spec`: McDiarmid tail and bad-branch count guarantee for
  deterministic greedy variable selection.
* `evalBits_toksKey_inj`, `encList_dedupRun`, `dedupSorted_weighted_sum`,
  `dedupSorted_mem_and_cnt`, `length_dedupSorted_le`, `dedupSorted_map_fst_nodup_of_flatMap`:
  key injectivity and deduplication invariants.

## References

* Avishay Tal, *#SAT Algorithms from Shrinkage*, Electronic Colloquium on Computational Complexity
  (ECCC), TR15-114, 2015.
* [J. Håstad, *The Shrinkage Exponent of de Morgan Formulas is 2*][Hastad1998]
* [C. McDiarmid, *On the method of bounded differences*][McDiarmid1989], Lemma 1.2
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Turing.MultiTapeTM Finset Function
open scoped BigOperators

/-! ### Read-once macro-tree decomposition and canonicalized reassembly -/

/-- A read-once binary `and`/`or` macro-tree whose leaves are small `DMFormula n` components. -/
inductive MacroTree (n : ℕ) where
  | leaf (G : DMFormula n) : MacroTree n
  | and (L R : MacroTree n) : MacroTree n
  | or (L R : MacroTree n) : MacroTree n

/-- List of leaf subformulas of a `MacroTree` in left-to-right order. -/
@[expose]
def MacroTree.leaves {n : ℕ} : MacroTree n → List (DMFormula n)
  | .leaf G => [G]
  | .and L R => L.leaves ++ R.leaves
  | .or L R => L.leaves ++ R.leaves

/-- Semantic Boolean evaluation of a `MacroTree` on an assignment `x`. -/
@[expose]
def MacroTree.eval {n : ℕ} : MacroTree n → BitString n → Bool
  | .leaf G, x => G.eval x
  | .and L R, x => L.eval x && R.eval x
  | .or L R, x => L.eval x || R.eval x

private def MacroTree.flattenWith {n : ℕ} (f : DMFormula n → DMFormula n) :
    MacroTree n → DMFormula n
  | .leaf G => f G
  | .and L R => .and (L.flattenWith f) (R.flattenWith f)
  | .or L R => .or (L.flattenWith f) (R.flattenWith f)

private theorem MacroTree.leafSize_flattenWith {n : ℕ} (f : DMFormula n → DMFormula n)
    (M : MacroTree n) :
    (M.flattenWith f).leafSize = (M.leaves.map fun G => (f G).leafSize).sum := by
  induction M with
  | leaf _ => simp [MacroTree.flattenWith, MacroTree.leaves]
  | and _ _ ihL ihR | or _ _ ihL ihR => simp [MacroTree.flattenWith, MacroTree.leaves, ihL, ihR]

private theorem MacroTree.eval_flattenWith {n : ℕ} (f : DMFormula n → DMFormula n)
    (M : MacroTree n) (x y : BitString n) (h : ∀ G ∈ M.leaves, (f G).eval x = G.eval y) :
    (M.flattenWith f).eval x = M.eval y := by
  induction M with
  | leaf G => exact h G (by simp [MacroTree.leaves])
  | and _ _ ihL ihR | or _ _ ihL ihR =>
    simp only [MacroTree.flattenWith, DMFormula.eval_and, DMFormula.eval_or, MacroTree.eval]
    rw [ihL fun G hG => h G (by simp [MacroTree.leaves, hG]),
      ihR fun G hG => h G (by simp [MacroTree.leaves, hG])]

private theorem MacroTree.occ_flattenWith {n : ℕ} (f : DMFormula n → DMFormula n)
    (i : Fin n) (M : MacroTree n) :
    (M.flattenWith f).occ i = (M.leaves.map fun G => (f G).occ i).sum := by
  induction M with
  | leaf _ => simp [MacroTree.flattenWith, MacroTree.leaves]
  | and _ _ ihL ihR | or _ _ ihL ihR =>
    simp [MacroTree.flattenWith, MacroTree.leaves, ihL, ihR]

/-- Computable heavy-spine split on `DMFormula n` directly returning either a branch
`C'[u₁ ∘ u₂]` (`C'.leafSize ≤ k`, `u₁.leafSize > k`, `u₂.leafSize > k`) or a single cut
`C'[v]` (`k < C'.leafSize ≤ 2 * k`). -/
private inductive SpineSplit (n : ℕ) where
  | branch (C' : DMContext n) (isOr : Bool) (u₁ u₂ : DMFormula n) : SpineSplit n
  | cut (C' : DMContext n) (v : DMFormula n) : SpineSplit n

/-- Walk the heavy spine of `u` to find a balanced branch or cut below threshold `k`. -/
private def nnfHeavySpine {n : ℕ} (k : ℕ) : DMFormula n → DMContext n → SpineSplit n
  | .const c, C => .cut C (.const c)
  | .lit i p, C => .cut C (.lit i p)
  | .and u₁ u₂, C =>
    if k < u₁.leafSize ∧ k < u₂.leafSize then .branch C false u₁ u₂
    else if u₁.leafSize ≤ k then
      let C1 := C.comp (.andRight u₁ .hole)
      if C.leafSize + u₁.leafSize ≤ k then nnfHeavySpine k u₂ C1 else .cut C1 u₂
    else
      let C1 := C.comp (.andLeft .hole u₂)
      if C.leafSize + u₂.leafSize ≤ k then nnfHeavySpine k u₁ C1 else .cut C1 u₁
  | .or u₁ u₂, C =>
    if k < u₁.leafSize ∧ k < u₂.leafSize then .branch C true u₁ u₂
    else if u₁.leafSize ≤ k then
      let C1 := C.comp (.orRight u₁ .hole)
      if C.leafSize + u₁.leafSize ≤ k then nnfHeavySpine k u₂ C1 else .cut C1 u₂
    else
      let C1 := C.comp (.orLeft .hole u₂)
      if C.leafSize + u₂.leafSize ≤ k then nnfHeavySpine k u₁ C1 else .cut C1 u₁

private def dmContextOcc {n : ℕ} (i : Fin n) : DMContext n → ℕ
  | .hole => 0
  | .andLeft C G => dmContextOcc i C + G.occ i
  | .andRight F C => F.occ i + dmContextOcc i C
  | .orLeft C G => dmContextOcc i C + G.occ i
  | .orRight F C => F.occ i + dmContextOcc i C

private theorem occ_plug {n : ℕ} (i : Fin n) (C : DMContext n) (H : DMFormula n) :
    (C.plug H).occ i = dmContextOcc i C + H.occ i := by
  induction C with
  | hole => simp [DMContext.plug, dmContextOcc]
  | andLeft _ _ ih | andRight _ _ ih | orLeft _ _ ih | orRight _ _ ih =>
    simp only [DMContext.plug, DMFormula.occ_and, DMFormula.occ_or, dmContextOcc, ih]; omega

private theorem nnfHeavySpine_spec {n k : ℕ} (hk : 1 ≤ k) :
    ∀ (u : DMFormula n) (C : DMContext n),
      C.leafSize ≤ k → 2 * k < C.leafSize + u.leafSize →
      match nnfHeavySpine k u C with
      | .branch C' isOr u₁ u₂ =>
        C.plug u = C'.plug (if isOr then .or u₁ u₂ else .and u₁ u₂) ∧
        C'.leafSize ≤ k ∧ k < u₁.leafSize ∧ k < u₂.leafSize
      | .cut C' v =>
        C.plug u = C'.plug v ∧ k < C'.leafSize ∧ C'.leafSize ≤ 2 * k := by
  let P (u : DMFormula n) (C : DMContext n) : Prop :=
    match nnfHeavySpine k u C with
    | .branch C' isOr u₁ u₂ =>
      C.plug u = C'.plug (if isOr then .or u₁ u₂ else .and u₁ u₂) ∧
      C'.leafSize ≤ k ∧ k < u₁.leafSize ∧ k < u₂.leafSize
    | .cut C' v =>
      C.plug u = C'.plug v ∧ k < C'.leafSize ∧ C'.leafSize ≤ 2 * k
  change ∀ (u : DMFormula n) (C : DMContext n),
    C.leafSize ≤ k → 2 * k < C.leafSize + u.leafSize → P u C
  intro u
  have hstep : ∀ {u₁ u₂ : DMFormula n} (isOr : Bool),
      (∀ C, C.leafSize ≤ k → 2 * k < C.leafSize + u₁.leafSize → P u₁ C) →
      (∀ C, C.leafSize ≤ k → 2 * k < C.leafSize + u₂.leafSize → P u₂ C) →
      ∀ C, let u' := if isOr then .or u₁ u₂ else .and u₁ u₂
        C.leafSize ≤ k → 2 * k < C.leafSize + u'.leafSize → P u' C := by
    intro u₁ u₂ isOr ih₁ ih₂ C u' hC hbig
    have hleaf : u'.leafSize = u₁.leafSize + u₂.leafSize := by cases isOr <;> simp [u']
    rw [hleaf] at hbig
    have hlift : ∀ {v : DMFormula n} (Cv : DMContext n),
        Cv.plug v = C.plug u' → P v Cv →
        match nnfHeavySpine k v Cv with
        | .branch C' isOr' a b =>
          C.plug u' = C'.plug (if isOr' then .or a b else .and a b) ∧
          C'.leafSize ≤ k ∧ k < a.leafSize ∧ k < b.leafSize
        | .cut C' w => C.plug u' = C'.plug w ∧ k < C'.leafSize ∧ C'.leafSize ≤ 2 * k := by
      intro v Cv hCv hP
      dsimp only [P] at hP
      cases hsp : nnfHeavySpine k v Cv <;> rw [hsp] at hP <;> simpa only [hCv] using hP
    cases isOr <;> (
      simp only [P, u', Bool.false_eq_true, ↓reduceIte] at hlift ⊢
      unfold nnfHeavySpine
      split_ifs with hboth h1 hsum1 hsum2
      · exact ⟨rfl, hC, hboth.1, hboth.2⟩
      · exact hlift _ (by simp [DMContext.plug]) (ih₂ _ (by simp [DMContext.leafSize]; omega)
          (by simp [DMContext.leafSize]; omega))
      · exact ⟨by simp [DMContext.plug], by simp [DMContext.leafSize]; omega,
          by simp [DMContext.leafSize]; omega⟩
      · exact hlift _ (by simp [DMContext.plug]) (ih₁ _ (by simp [DMContext.leafSize]; omega)
          (by simp [DMContext.leafSize]; omega))
      · exact ⟨by simp [DMContext.plug], by simp [DMContext.leafSize]; omega,
          by simp [DMContext.leafSize]; omega⟩)
  induction u with
  | const _ | lit _ _ => intro C hC hbig; simp at hbig; omega
  | and _ _ ih₁ ih₂ => exact hstep false ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact hstep true ih₁ ih₂

/-- Fuel-bounded computable macro-tree decomposition of a `DMFormula n` into components of leaf
size `≤ 2 * k`. -/
private def nnfDecompAux {n : ℕ} (k : ℕ) : ℕ → DMFormula n → MacroTree n
  | 0, F => .leaf F
  | fuel + 1, F =>
    if F.leafSize ≤ 2 * k then .leaf F
    else
      match nnfHeavySpine k F .hole with
      | .branch C' isOr u₁ u₂ =>
        let B0 := nnfSimplify (C'.plug (.const false))
        let B1 := nnfSimplify (C'.plug (.const true))
        let T1 := nnfDecompAux k fuel u₁
        let T2 := nnfDecompAux k fuel u₂
        let Tmid := if isOr then .or T1 T2 else .and T1 T2
        .or (.and Tmid (.leaf B1)) (.leaf B0)
      | .cut C' v =>
        let B0 := nnfSimplify (C'.plug (.const false))
        let B1 := nnfSimplify (C'.plug (.const true))
        let Tv := nnfDecompAux k fuel v
        .or (.and Tv (.leaf B1)) (.leaf B0)

/-- Recursive macro-tree decomposition of an NNF formula at leaf threshold `2 * k`. -/
def nnfDecomp {n : ℕ} (k : ℕ) (F : DMFormula n) : MacroTree n :=
  nnfDecompAux k F.leafSize F

/-- Shared invariant step for the mux wrapper `.or (.and Tmid (.leaf B1)) (.leaf B0)` produced
by both the `branch` and `cut` arms of `nnfDecompAux`. -/
private theorem mux_macroTree_spec {n k : ℕ} {F H : DMFormula n} {C' : DMContext n}
    {Tmid : MacroTree n} (hFeq : F = C'.plug H) (hC' : C'.leafSize ≤ 2 * k)
    (hsz : ∀ G ∈ Tmid.leaves, G.leafSize ≤ 2 * k)
    (hev : ∀ x : BitString n, Tmid.eval x = H.eval x)
    (hvar : ∀ i : Fin n, (Tmid.leaves.map (DMFormula.occ i)).sum ≤ 2 * H.occ i) :
    let M : MacroTree n :=
      .or (.and Tmid (.leaf (nnfSimplify (C'.plug (.const true)))))
        (.leaf (nnfSimplify (C'.plug (.const false))))
    (∀ G ∈ M.leaves, G.leafSize ≤ 2 * k) ∧
    (∀ x : BitString n, M.eval x = F.eval x) ∧
    (∀ i : Fin n, (M.leaves.map (DMFormula.occ i)).sum ≤ 2 * F.occ i) := by
  have hB_sz : ∀ c : Bool, (nnfSimplify (C'.plug (.const c))).leafSize ≤ 2 * k := fun c =>
    (leafSize_nnfSimplify_le _).trans (by simp; omega)
  have hBi : ∀ (c : Bool) (i : Fin n),
      (nnfSimplify (C'.plug (.const c))).occ i ≤ dmContextOcc i C' :=
    fun c i => (occ_nnfSimplify_le i _).trans
      (by simp only [occ_plug, DMFormula.occ_const, Nat.add_zero, le_refl])
  refine ⟨fun G hG => ?_, fun x => ?_, fun i => ?_⟩
  · simp only [MacroTree.leaves, List.mem_append, List.mem_singleton] at hG
    rcases hG with (h1 | rfl) | rfl
    exacts [hsz G h1, hB_sz true, hB_sz false]
  · rw [hFeq, C'.eval_plug_eq_or_and]
    simp [MacroTree.eval, eval_nnfSimplify, hev x]
  · have hFi : F.occ i = dmContextOcc i C' + H.occ i := by rw [hFeq, occ_plug]
    have hb0 := hBi false i
    have hb1 := hBi true i
    have hv := hvar i
    simp only [MacroTree.leaves, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    omega

private theorem nnfDecompAux_spec {n k : ℕ} (hk : 1 ≤ k) :
    ∀ (fuel : ℕ) (F : DMFormula n), F.leafSize ≤ fuel →
      let M := nnfDecompAux k fuel F
      (∀ G ∈ M.leaves, G.leafSize ≤ 2 * k) ∧
      (∀ x : BitString n, M.eval x = F.eval x) ∧
      (F.leafSize ≤ k → M.leaves.length ≤ 1) ∧
      (k < F.leafSize → 2 * k * (M.leaves.length + 2) ≤ 6 * F.leafSize) ∧
      (∀ i : Fin n, (M.leaves.map (DMFormula.occ i)).sum ≤ 2 * F.occ i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro F hF
    refine ⟨fun G hG => ?_, fun _ => rfl, fun _ => by simp [nnfDecompAux, MacroTree.leaves],
      fun _ => by omega, fun i => by simp [nnfDecompAux, MacroTree.leaves]; omega⟩
    simp only [nnfDecompAux, MacroTree.leaves, List.mem_singleton] at hG
    subst hG
    omega
  | succ fuel ih =>
    intro F hF
    by_cases hsmall : F.leafSize ≤ 2 * k
    · refine ⟨fun G hG => ?_, fun _ => by simp [nnfDecompAux, hsmall, MacroTree.eval],
        fun _ => by simp [nnfDecompAux, hsmall, MacroTree.leaves],
        fun _ => by simp [nnfDecompAux, hsmall, MacroTree.leaves]; omega,
        fun i => by simp [nnfDecompAux, hsmall, MacroTree.leaves]; omega⟩
      simp only [nnfDecompAux, hsmall, ↓reduceIte, MacroTree.leaves, List.mem_singleton] at hG
      subst hG
      exact hsmall
    · have hsp := nnfHeavySpine_spec hk F .hole (by simp) (by simp; omega)
      dsimp only [nnfDecompAux]
      rw [ite_eq_right hsmall]
      cases hres : nnfHeavySpine k F .hole with
      | branch C' isOr u₁ u₂ =>
        rw [hres] at hsp
        obtain ⟨heq, hC', hu₁, hu₂⟩ := hsp
        have hFleaf : F.leafSize = C'.leafSize + u₁.leafSize + u₂.leafSize := by
          change F = _ at heq
          rw [heq, DMContext.leafSize_plug]
          cases isOr <;> simp <;> omega
        obtain ⟨hsz₁, hev₁, _, hlen₁, hvar₁⟩ := ih u₁ (by omega)
        obtain ⟨hsz₂, hev₂, _, hlen₂, hvar₂⟩ := ih u₂ (by omega)
        let Tmid := if isOr then MacroTree.or (nnfDecompAux k fuel u₁) (nnfDecompAux k fuel u₂)
          else .and (nnfDecompAux k fuel u₁) (nnfDecompAux k fuel u₂)
        have hmid_sz : ∀ G ∈ Tmid.leaves, G.leafSize ≤ 2 * k := fun G hG => by
          cases isOr <;>
            simp only [Tmid, Bool.false_eq_true, ↓reduceIte, MacroTree.leaves, List.mem_append]
              at hG <;>
            exact hG.elim (hsz₁ G) (hsz₂ G)
        have hmid_ev : ∀ x, Tmid.eval x =
            (if isOr then DMFormula.or u₁ u₂ else .and u₁ u₂).eval x := fun x => by
          cases isOr <;> simp [Tmid, MacroTree.eval, hev₁ x, hev₂ x]
        have hmid_var : ∀ i, (Tmid.leaves.map (DMFormula.occ i)).sum ≤
            2 * (if isOr then DMFormula.or u₁ u₂ else .and u₁ u₂).occ i := fun i => by
          have h1 := hvar₁ i
          have h2 := hvar₂ i
          cases isOr <;> simp [Tmid, MacroTree.leaves] <;> omega
        obtain ⟨hsz, hev, hvar⟩ := mux_macroTree_spec heq (by omega) hmid_sz hmid_ev hmid_var
        refine ⟨hsz, hev, fun _ => by omega, fun _ => ?_, hvar⟩
        have h1 := hlen₁ hu₁
        have h2 := hlen₂ hu₂
        cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, MacroTree.leaves,
          List.length_append, List.length_singleton] <;> nlinarith
      | cut C' v =>
        rw [hres] at hsp
        obtain ⟨heq, hClo, hChi⟩ := hsp
        have hFleaf : F.leafSize = C'.leafSize + v.leafSize := by
          change F = _ at heq
          rw [heq, DMContext.leafSize_plug]
        obtain ⟨hszv, hevv, hlenv_le, hlenv_gt, hvarv⟩ := ih v (by omega)
        obtain ⟨hsz, hev, hvar⟩ := mux_macroTree_spec heq hChi hszv hevv hvarv
        refine ⟨hsz, hev, fun _ => by omega, fun _ => ?_, hvar⟩
        simp only [MacroTree.leaves, List.length_append, List.length_singleton]
        by_cases hvgt : k < v.leafSize
        · have := hlenv_gt hvgt
          nlinarith
        · have := hlenv_le (by omega)
          nlinarith

theorem nnfDecomp_spec {n k : ℕ} (hk : 1 ≤ k) (F : DMFormula n) :
    let M := nnfDecomp k F
    (∀ G ∈ M.leaves, G.leafSize ≤ 2 * k) ∧
    (∀ x : BitString n, M.eval x = F.eval x) ∧
    k * M.leaves.length ≤ 3 * F.leafSize + k ∧
    (∀ i : Fin n, (M.leaves.map (DMFormula.occ i)).sum ≤ 2 * F.occ i) := by
  obtain ⟨hsz, hev, hle, hgt, hvar⟩ := nnfDecompAux_spec hk F.leafSize F le_rfl
  refine ⟨hsz, hev, ?_, hvar⟩
  dsimp only [nnfDecomp]
  by_cases h : k < F.leafSize
  · have := hgt h; nlinarith
  · have := hle (by omega); nlinarith

/-- A prefix token of a `MacroTree`: `tag = 0` is a leaf component `comp`, `1` is `and`,
`2` is `or`. -/
structure MacroTok where
  /-- Macro-tree token tag (`0` leaf component, `1` AND gate, `2` OR gate). -/
  tag : ℕ
  /-- Leaf component NNF tokens (empty for internal gate tokens). -/
  comp : List NnfTok
  deriving DecidableEq

instance : Inhabited MacroTok := ⟨⟨0, []⟩⟩

/-- Polish-prefix `MacroTok` serialization of a `MacroTree`. -/
@[expose]
def macroTreeToTokens {n : ℕ} : MacroTree n → List MacroTok
  | .leaf G => [⟨0, nnfToTokens G⟩]
  | .and L R => ⟨1, []⟩ :: macroTreeToTokens L ++ macroTreeToTokens R
  | .or L R => ⟨2, []⟩ :: macroTreeToTokens L ++ macroTreeToTokens R

/-- Extract the leaf component `NnfTok` lists from a `MacroTok` stream. -/
@[expose]
def macroLeafComps (mt : List MacroTok) : List (List NnfTok) :=
  (mt.filter fun t => decide (t.tag = 0)).map (·.comp)

theorem macroLeafComps_toTokens {n : ℕ} (M : MacroTree n) :
    macroLeafComps (macroTreeToTokens M) = M.leaves.map nnfToTokens := by
  induction M with
  | leaf _ => simp [macroLeafComps, macroTreeToTokens, MacroTree.leaves]
  | and _ _ ihL ihR | or _ _ ihL ihR =>
    simp only [macroLeafComps, macroTreeToTokens, MacroTree.leaves, List.cons_append,
      List.filter_cons, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_append, List.map_append]
      at ihL ihR ⊢
    rw [ihL, ihR]

/-- Length of the first complete prefix NNF subformula in `toks`. -/
@[expose]
def prefixSpanStep (st : ℕ × ℕ) (tok : NnfTok) : ℕ × ℕ :=
  if st.1 = 0 then st
  else if tok.tag = 4 || tok.tag = 5 then (st.1 + 1, st.2 + 1)
  else (st.1 - 1, st.2 + 1)

/-- Length of the leading complete Polish-prefix NNF subformula in `toks`. -/
@[expose]
def prefixSpan (toks : List NnfTok) : ℕ :=
  (toks.foldl prefixSpanStep (1, 0)).2

private theorem foldl_prefixSpanStep_zero (rest : List NnfTok) (acc : ℕ) :
    rest.foldl prefixSpanStep (0, acc) = (0, acc) := by
  induction rest with
  | nil => rfl
  | cons _ _ ih => simp [prefixSpanStep, ih]

private theorem foldl_prefixSpanStep_nnf {n : ℕ} (F : DMFormula n) :
    ∀ (rest : List NnfTok) (need acc : ℕ), 1 ≤ need →
      (nnfToTokens F ++ rest).foldl prefixSpanStep (need, acc) =
        rest.foldl prefixSpanStep (need - 1, acc + (nnfToTokens F).length) := by
  induction F with
  | const c =>
    intro rest need acc hn
    cases c <;> simp [nnfToTokens, prefixSpanStep, show need ≠ 0 by omega]
  | lit _ p =>
    intro rest need acc hn
    cases p <;> simp [nnfToTokens, prefixSpanStep, show need ≠ 0 by omega]
  | and A B ihA ihB | or A B ihA ihB =>
    intro rest need acc hn
    simp only [nnfToTokens, List.cons_append, List.append_assoc, List.foldl_cons,
      prefixSpanStep, show need ≠ 0 by omega, ↓reduceIte, decide_true, Bool.true_or, Bool.or_true]
    rw [ihA (nnfToTokens B ++ rest) (need + 1) (acc + 1) (by omega),
      show need + 1 - 1 = need by omega, ihB rest need (acc + 1 + (nnfToTokens A).length) hn]
    congr 2; simp only [List.length_cons, List.length_append]; omega

private theorem prefixSpan_nnf_append {n : ℕ} (F : DMFormula n) (rest : List NnfTok) :
    prefixSpan (nnfToTokens F ++ rest) = (nnfToTokens F).length := by
  unfold prefixSpan
  rw [foldl_prefixSpanStep_nnf F rest 1 0 le_rfl, Nat.sub_self, Nat.zero_add,
    foldl_prefixSpanStep_zero]

/-- Prefix/suffix token representation of a one-hole `DMContext n`:
`ctxToPair C = (L, R)` satisfies `nnfToTokens (C.plug H) = L ++ nnfToTokens H ++ R`. -/
private def ctxToPair {n : ℕ} : DMContext n → List NnfTok × List NnfTok
  | .hole => ([], [])
  | .andLeft C G => (⟨4, 0⟩ :: (ctxToPair C).1, (ctxToPair C).2 ++ nnfToTokens G)
  | .andRight F C => (⟨4, 0⟩ :: nnfToTokens F ++ (ctxToPair C).1, (ctxToPair C).2)
  | .orLeft C G => (⟨5, 0⟩ :: (ctxToPair C).1, (ctxToPair C).2 ++ nnfToTokens G)
  | .orRight F C => (⟨5, 0⟩ :: nnfToTokens F ++ (ctxToPair C).1, (ctxToPair C).2)

private theorem ctxToPair_plug {n : ℕ} (C : DMContext n) (H : DMFormula n) :
    nnfToTokens (C.plug H) = (ctxToPair C).1 ++ nnfToTokens H ++ (ctxToPair C).2 := by
  induction C with
  | hole => simp [DMContext.plug, ctxToPair]
  | andLeft _ _ ih | andRight _ _ ih | orLeft _ _ ih | orRight _ _ ih =>
    simp [DMContext.plug, ctxToPair, nnfToTokens, ih, List.append_assoc]

private theorem ctxToPair_comp {n : ℕ} (C₁ C₂ : DMContext n) :
    ctxToPair (C₁.comp C₂) =
      ((ctxToPair C₁).1 ++ (ctxToPair C₂).1, (ctxToPair C₂).2 ++ (ctxToPair C₁).2) := by
  induction C₁ with
  | hole => simp [DMContext.comp, ctxToPair]
  | andLeft _ _ ih | andRight _ _ ih | orLeft _ _ ih | orRight _ _ ih =>
    simp [DMContext.comp, ctxToPair, ih, List.append_assoc]

private theorem leafCount_ctxToPair {n : ℕ} (C : DMContext n) :
    leafCountToks (ctxToPair C).1 + leafCountToks (ctxToPair C).2 = C.leafSize := by
  have h := leafCountToks_nnfToTokens (C.plug (.const false))
  rw [ctxToPair_plug, DMContext.leafSize_plug, DMFormula.leafSize_const, Nat.add_zero] at h
  simp only [leafCountToks, List.countP_append, nnfToTokens, List.countP_singleton,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, decide_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
  exact h

/-- State for iterative token-level heavy-spine walk. -/
structure SpineState where
  /-- Termination flag for the iterative heavy-spine walk. -/
  done : Bool
  /-- Whether the walk stopped at a heavy two-sided branch rather than a cut. -/
  isBranch : Bool
  /-- Whether the stopped branch gate is OR (`true`) or AND (`false`). -/
  isOr : Bool
  /-- Accumulated left context tokens around the current focus subformula. -/
  ctxL : List NnfTok
  /-- Accumulated right context tokens around the current focus subformula. -/
  ctxR : List NnfTok
  /-- Current focus subformula tokens being walked. -/
  cur : List NnfTok
  /-- First extracted child subformula tokens when `done = true`. -/
  u1 : List NnfTok
  /-- Second extracted child subformula tokens for a branch when `done = true`. -/
  u2 : List NnfTok
  deriving DecidableEq

instance : Inhabited SpineState := ⟨⟨false, false, false, [], [], [], [], []⟩⟩

/-- Single iterative transition step of `heavySpineToks`. -/
@[expose]
def spineWalkStep (k : ℕ) (st : SpineState) : SpineState :=
  if st.done then st
  else
    match st.cur with
    | op :: rest =>
      if op.tag = 4 || op.tag = 5 then
        let sp := prefixSpan rest
        let a := rest.take sp
        let b := rest.drop sp
        let la := leafCountToks a
        let lb := leafCountToks b
        let lc := leafCountToks st.ctxL + leafCountToks st.ctxR
        if k < la && k < lb then
          { st with done := true, isBranch := true, isOr := decide (op.tag = 5), u1 := a, u2 := b }
        else if la ≤ k then
          let ctxL' := st.ctxL ++ (op :: a)
          if lc + la ≤ k then { st with ctxL := ctxL', cur := b }
          else { st with done := true, isBranch := false, ctxL := ctxL', u1 := b }
        else
          let ctxL' := st.ctxL ++ [op]
          let ctxR' := b ++ st.ctxR
          if lc + lb ≤ k then { st with ctxL := ctxL', ctxR := ctxR', cur := a }
          else { st with done := true, isBranch := false, ctxL := ctxL', ctxR := ctxR', u1 := a }
      else { st with done := true, isBranch := false, u1 := st.cur }
    | [] => { st with done := true, isBranch := false, u1 := [] }

/-- Computable token-level heavy-spine walk matching `nnfHeavySpine`. -/
@[expose]
def heavySpineToks (k : ℕ) (toks : List NnfTok) : SpineState :=
  (spineWalkStep k)^[toks.length] ⟨false, false, false, [], [], toks, [], []⟩

private theorem spineWalkStep_done (k : ℕ) (st : SpineState) (hd : st.done = true) (m : ℕ) :
    (spineWalkStep k)^[m] st = st := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply]; simp [spineWalkStep, hd, ih]

private theorem heavySpineToks_match {n k : ℕ} :
    ∀ (u : DMFormula n) (C : DMContext n) (m : ℕ),
      (nnfToTokens u).length ≤ m →
      let st := (spineWalkStep k)^[m]
        ⟨false, false, false, (ctxToPair C).1, (ctxToPair C).2, nnfToTokens u, [], []⟩
      st.done = true ∧
      match nnfHeavySpine k u C with
      | .branch C' isOr u₁ u₂ =>
        st.isBranch = true ∧ st.isOr = isOr ∧
        st.ctxL = (ctxToPair C').1 ∧ st.ctxR = (ctxToPair C').2 ∧
        st.u1 = nnfToTokens u₁ ∧ st.u2 = nnfToTokens u₂
      | .cut C' v =>
        st.isBranch = false ∧
        st.ctxL = (ctxToPair C').1 ∧ st.ctxR = (ctxToPair C').2 ∧
        st.u1 = nnfToTokens v := by
  intro u
  induction u with
  | const c | lit _ c =>
    intro C m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le'
      (show 1 ≤ m by cases c <;> simp [nnfToTokens] at hm <;> omega)
    rw [Function.iterate_succ_apply]
    cases c <;> simp [nnfToTokens, spineWalkStep, spineWalkStep_done, nnfHeavySpine]
  | and u₁ u₂ ih₁ ih₂ | or u₁ u₂ ih₁ ih₂ =>
    intro C m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by simp [nnfToTokens] at hm; omega)
    have hlen : (nnfToTokens u₁).length ≤ m' ∧ (nnfToTokens u₂).length ≤ m' := by
      simp only [nnfToTokens, List.cons_append, List.length_cons, List.length_append] at hm
      omega
    rw [Function.iterate_succ_apply]
    dsimp only [spineWalkStep, nnfToTokens, List.cons_append]
    simp only [Bool.false_eq_true, ↓reduceIte, decide_true, Bool.true_or, Bool.or_true,
      prefixSpan_nnf_append, List.take_left, List.drop_left, leafCountToks_nnfToTokens,
      leafCount_ctxToPair, show (4 : ℕ) ≠ 5 by decide, decide_false]
    unfold nnfHeavySpine
    by_cases hboth : k < u₁.leafSize ∧ k < u₂.leafSize
    · simp only [hboth, decide_true, Bool.and_self, ↓reduceIte]
      rw [spineWalkStep_done k _ rfl]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hbf : (decide (k < u₁.leafSize) && decide (k < u₂.leafSize)) = false := by
        by_cases h1 : k < u₁.leafSize <;> by_cases h2 : k < u₂.leafSize <;> simp_all
      simp only [hboth, hbf, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : u₁.leafSize ≤ k <;> simp only [h1, ↓reduceIte]
      · split_ifs with hsum
        · first
          | simpa only [ctxToPair_comp, ctxToPair, List.nil_append, List.append_nil] using
              ih₂ (C.comp (.andRight u₁ .hole)) m' hlen.2
          | simpa only [ctxToPair_comp, ctxToPair, List.nil_append, List.append_nil] using
              ih₂ (C.comp (.orRight u₁ .hole)) m' hlen.2
        · rw [spineWalkStep_done k _ rfl]
          simp [ctxToPair_comp, ctxToPair]
      · split_ifs with hsum
        · first
          | simpa only [ctxToPair_comp, ctxToPair, List.nil_append, List.append_nil] using
              ih₁ (C.comp (.andLeft .hole u₂)) m' hlen.1
          | simpa only [ctxToPair_comp, ctxToPair, List.nil_append, List.append_nil] using
              ih₁ (C.comp (.orLeft .hole u₂)) m' hlen.1
        · rw [spineWalkStep_done k _ rfl]
          simp [ctxToPair_comp, ctxToPair]

/-- Iterative worklist step for `macroTreeDecompToks`. -/
@[expose]
def macroDecompStep (k : ℕ) (st : List MacroTok × List MacroTok) :
    List MacroTok × List MacroTok :=
  match st.2 with
  | [] => st
  | item :: rest =>
    if item.tag ≠ 0 || leafCountToks item.comp ≤ 2 * k then
      (st.1 ++ [item], rest)
    else
      let sp := heavySpineToks k item.comp
      let b0 := simplifyNnfToks (sp.ctxL ++ [⟨2, 0⟩] ++ sp.ctxR)
      let b1 := simplifyNnfToks (sp.ctxL ++ [⟨3, 0⟩] ++ sp.ctxR)
      if sp.isBranch then
        let opTok : MacroTok := if sp.isOr then ⟨2, []⟩ else ⟨1, []⟩
        (st.1, ⟨2, []⟩ :: ⟨1, []⟩ :: opTok :: ⟨0, sp.u1⟩ :: ⟨0, sp.u2⟩ ::
          ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest)
      else
        (st.1, ⟨2, []⟩ :: ⟨1, []⟩ :: ⟨0, sp.u1⟩ :: ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest)

/-- Computable Polish-prefix macro-tree decomposition of an `NnfTok` formula. -/
@[expose]
def macroTreeDecompToks (k : ℕ) (toks : List NnfTok) : List MacroTok :=
  ((macroDecompStep k)^[20 * leafCountToks toks + 2] ([], [⟨0, toks⟩])).1

private theorem macroDecompStep_nil (k : ℕ) (out : List MacroTok) (m : ℕ) :
    (macroDecompStep k)^[m] (out, []) = (out, []) := by
  induction m with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply]; exact ih

private theorem simplifyNnfToks_ctx_const {n : ℕ} (C' : DMContext n) (c : Bool)
    {ctxL ctxR : List NnfTok} (hL : ctxL = (ctxToPair C').1) (hR : ctxR = (ctxToPair C').2) :
    simplifyNnfToks (ctxL ++ [⟨if c then 3 else 2, 0⟩] ++ ctxR) =
      nnfToTokens (nnfSimplify (C'.plug (.const c))) := by
  rw [hL, hR]
  have hc : [⟨if c then 3 else 2, 0⟩] = nnfToTokens (.const c : DMFormula n) := by
    cases c <;> rfl
  rw [hc, ← ctxToPair_plug, simplifyNnfToks_eq]

private theorem macroDecompStep_emit_prefix (k : ℕ) (hdr : List MacroTok)
    (hhdr : ∀ t ∈ hdr, t.tag ≠ 0 ∨ leafCountToks t.comp ≤ 2 * k)
    (out rest : List MacroTok) :
    (macroDecompStep k)^[hdr.length] (out, hdr ++ rest) = (out ++ hdr, rest) := by
  induction hdr generalizing out with
  | nil => simp
  | cons t ts ih =>
    rw [List.length_cons, List.cons_append, Function.iterate_succ_apply]
    have ht : (t.tag ≠ 0 || leafCountToks t.comp ≤ 2 * k) = true := by
      rcases hhdr t (List.mem_cons_self ..) with h | h <;> simp [h]
    simp only [macroDecompStep, ht, ↓reduceIte]
    rw [ih (fun x hx => hhdr x (List.mem_cons_of_mem _ hx)) (out ++ [t]),
      List.append_assoc, List.singleton_append]

private abbrev muxTail {n : ℕ} (C' : DMContext n) : List MacroTok :=
  [⟨0, nnfToTokens (nnfSimplify (C'.plug (.const true)))⟩,
   ⟨0, nnfToTokens (nnfSimplify (C'.plug (.const false)))⟩]

private theorem macroDecompStep_emit_mux {n k : ℕ} (C' : DMContext n)
    (hC' : C'.leafSize ≤ 2 * k) (F : DMFormula n) (T : MacroTree n)
    (hdr midWork midOut out rest : List MacroTok)
    (hhdr : ∀ t ∈ hdr, t.tag ≠ 0 ∨ leafCountToks t.comp ≤ 2 * k) (sm : ℕ)
    (hmid : (macroDecompStep k)^[sm] (out ++ hdr, midWork ++ muxTail C' ++ rest) =
      (out ++ hdr ++ midOut, muxTail C' ++ rest))
    (h1 : macroDecompStep k (out, ⟨0, nnfToTokens F⟩ :: rest) =
      (out, hdr ++ (midWork ++ muxTail C' ++ rest)))
    (hs : 2 + (sm + hdr.length) + 1 ≤ max 1 (20 * F.leafSize - 10))
    (hmt : out ++ hdr ++ midOut ++ muxTail C' = out ++ macroTreeToTokens T) :
    ∃ s ≤ max 1 (20 * F.leafSize - 10),
      (macroDecompStep k)^[s] (out, ⟨0, nnfToTokens F⟩ :: rest) =
        (out ++ macroTreeToTokens T, rest) := by
  have htail : ∀ t ∈ muxTail C', t.tag ≠ 0 ∨ leafCountToks t.comp ≤ 2 * k := fun t ht => by
    simp only [muxTail, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      exact Or.inr (by
        rw [leafCountToks_nnfToTokens]
        exact (leafSize_nnfSimplify_le _).trans (by simp; omega))
  refine ⟨2 + (sm + hdr.length) + 1, hs, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_one, h1, Function.iterate_add_apply,
    Function.iterate_add_apply,
    macroDecompStep_emit_prefix k hdr hhdr out (midWork ++ muxTail C' ++ rest), hmid,
    show (2 : ℕ) = (muxTail C').length from rfl,
    macroDecompStep_emit_prefix k (muxTail C') htail (out ++ hdr ++ midOut) rest, hmt]

private theorem macroDecompStep_exact_nnf {n k : ℕ} (hk : 1 ≤ k) :
    ∀ (fuel : ℕ) (F : DMFormula n), F.leafSize ≤ fuel →
      ∀ (out rest : List MacroTok),
        ∃ s : ℕ, s ≤ max 1 (20 * F.leafSize - 10) ∧
          (macroDecompStep k)^[s] (out, ⟨0, nnfToTokens F⟩ :: rest) =
            (out ++ macroTreeToTokens (nnfDecompAux k fuel F), rest) := by
  intro fuel
  induction fuel with
  | zero =>
    exact fun F hF out rest => ⟨1, le_max_left _ _, by
      simp [macroDecompStep, nnfDecompAux, macroTreeToTokens, leafCountToks_nnfToTokens,
        show F.leafSize ≤ 2 * k by omega]⟩
  | succ fuel ih =>
    intro F hF out rest
    by_cases hsmall : F.leafSize ≤ 2 * k
    · exact ⟨1, le_max_left _ _, by
        simp [macroDecompStep, nnfDecompAux, hsmall, macroTreeToTokens, leafCountToks_nnfToTokens]⟩
    · have hsp_spec := nnfHeavySpine_spec hk F .hole (by simp) (by simp; omega)
      have hwalk := heavySpineToks_match (k := k) F .hole (nnfToTokens F).length le_rfl
      dsimp only [nnfDecompAux]
      rw [ite_eq_right hsmall]
      cases hres : nnfHeavySpine k F .hole with
      | branch C' isOr u₁ u₂ =>
        rw [hres] at hsp_spec hwalk
        obtain ⟨heq, hC', hu₁, hu₂⟩ := hsp_spec
        obtain ⟨_, hbr, hor, hL, hR, hu1_eq, hu2_eq⟩ := hwalk
        have hFleaf : F.leafSize = C'.leafSize + u₁.leafSize + u₂.leafSize := by
          change F = _ at heq; rw [heq, DMContext.leafSize_plug]; cases isOr <;> simp <;> omega
        let hdr : List MacroTok := [⟨2, []⟩, ⟨1, []⟩, if isOr then ⟨2, []⟩ else ⟨1, []⟩]
        let t₁ := macroTreeToTokens (nnfDecompAux k fuel u₁)
        let t₂ := macroTreeToTokens (nnfDecompAux k fuel u₂)
        obtain ⟨s₁, hs₁, hit₁⟩ :=
          ih u₁ (by omega) (out ++ hdr) (⟨0, nnfToTokens u₂⟩ :: (muxTail C' ++ rest))
        obtain ⟨s₂, hs₂, hit₂⟩ := ih u₂ (by omega) (out ++ hdr ++ t₁) (muxTail C' ++ rest)
        refine macroDecompStep_emit_mux C' (by omega) F _ hdr
          [⟨0, nnfToTokens u₁⟩, ⟨0, nnfToTokens u₂⟩] (t₁ ++ t₂) out rest
          (fun t ht => Or.inl (by
            rcases (by simpa [hdr] using ht) with rfl | rfl | rfl <;> cases isOr <;> decide))
          (s₂ + s₁)
          (by rw [Function.iterate_add_apply, List.append_assoc, List.cons_append,
                List.cons_append, List.nil_append, hit₁, hit₂, List.append_assoc])
          (by dsimp only [ctxToPair] at hbr hor hL hR hu1_eq hu2_eq
              simp [macroDecompStep, leafCountToks_nnfToTokens, hsmall, heavySpineToks, hbr, hor,
                hL, hR, hu1_eq, hu2_eq, hdr, muxTail,
                by simpa using simplifyNnfToks_ctx_const C' false rfl rfl,
                by simpa using simplifyNnfToks_ctx_const C' true rfl rfl])
          (by simp only [hdr, List.length_cons, List.length_nil]; omega)
          (by cases isOr <;> simp [hdr, muxTail, t₁, t₂, macroTreeToTokens, List.append_assoc])
      | cut C' v =>
        rw [hres] at hsp_spec hwalk
        obtain ⟨heq, hClo, hChi⟩ := hsp_spec
        obtain ⟨_, hbr, hL, hR, hv_eq⟩ := hwalk
        have hFleaf : F.leafSize = C'.leafSize + v.leafSize := by
          change F = _ at heq; rw [heq, DMContext.leafSize_plug]
        let hdr : List MacroTok := [⟨2, []⟩, ⟨1, []⟩]
        obtain ⟨sv, hsv, hitv⟩ := ih v (by omega) (out ++ hdr) (muxTail C' ++ rest)
        refine macroDecompStep_emit_mux C' hChi F _ hdr [⟨0, nnfToTokens v⟩]
          (macroTreeToTokens (nnfDecompAux k fuel v)) out rest
          (fun t ht => Or.inl (by rcases (by simpa [hdr] using ht) with rfl | rfl <;> decide))
          sv (by simpa [List.append_assoc] using hitv)
          (by dsimp only [ctxToPair] at hbr hL hR hv_eq
              simp [macroDecompStep, leafCountToks_nnfToTokens, hsmall, heavySpineToks, hbr, hL, hR,
                hv_eq, hdr, muxTail,
                by simpa using simplifyNnfToks_ctx_const C' false rfl rfl,
                by simpa using simplifyNnfToks_ctx_const C' true rfl rfl])
          (by simp only [hdr, List.length_cons, List.length_nil]; omega)
          (by simp [hdr, muxTail, macroTreeToTokens, List.append_assoc])

theorem macroTreeDecompToks_eq {n k : ℕ} (hk : 1 ≤ k) (F : DMFormula n) :
    macroTreeDecompToks k (nnfToTokens F) = macroTreeToTokens (nnfDecomp k F) := by
  unfold macroTreeDecompToks nnfDecomp
  rw [leafCountToks_nnfToTokens]
  obtain ⟨s, hs, hit⟩ := macroDecompStep_exact_nnf hk F.leafSize F le_rfl [] []
  rw [show 20 * F.leafSize + 2 = (20 * F.leafSize + 2 - s) + s by omega,
    Function.iterate_add_apply, hit, List.nil_append, macroDecompStep_nil]

theorem spineWalkStep_bounds (k : ℕ) (toks : List NnfTok) (i : ℕ) :
    let st := (spineWalkStep k)^[i] ⟨false, false, false, [], [], toks, [], []⟩
    (st.done = false → st.ctxL.length + st.ctxR.length + st.cur.length ≤ toks.length) ∧
    st.ctxL.length + st.ctxR.length ≤ toks.length ∧ st.cur.length ≤ toks.length ∧
    st.u1.length ≤ toks.length ∧ st.u2.length ≤ toks.length ∧
    (∀ t ∈ st.ctxL, t ∈ toks) ∧ (∀ t ∈ st.ctxR, t ∈ toks) ∧
    (∀ t ∈ st.cur, t ∈ toks) ∧ (∀ t ∈ st.u1, t ∈ toks) ∧ (∀ t ∈ st.u2, t ∈ toks) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set st := (spineWalkStep k)^[i] ⟨false, false, false, [], [], toks, [], []⟩
    obtain ⟨hlen, hLR, hcurLen, hu1, hu2, hL, hR, hC, hU1, hU2⟩ := ih
    dsimp only [spineWalkStep]
    by_cases hdone : st.done = true
    · simp only [hdone, ↓reduceIte]
      exact ⟨(fun h => by cases h), hLR, hcurLen, hu1, hu2, hL, hR, hC, hU1, hU2⟩
    · have hdoneF : st.done = false := Bool.eq_false_iff.2 hdone
      have htot := hlen hdoneF
      simp only [hdoneF, Bool.false_eq_true, ↓reduceIte]
      cases hcur : st.cur with
      | nil =>
        simp only [hcur] at hcurLen hC ⊢
        exact ⟨(fun h => by cases h), hLR, hcurLen, by simp, hu2, hL, hR, hC,
          fun _ h => by simp at h, hU2⟩
      | cons op rest =>
        simp only [hcur] at htot hcurLen hC ⊢
        have hop : op ∈ toks := hC op (List.mem_cons_self ..)
        have hrest : ∀ t ∈ rest, t ∈ toks := fun t ht => hC t (List.mem_cons_of_mem _ ht)
        have hrl : rest.length + 1 = (op :: rest).length := rfl
        by_cases htag : (op.tag = 4 || op.tag = 5) = true
        · simp only [htag, ↓reduceIte]
          set sp := prefixSpan rest
          have htake : ∀ t ∈ rest.take sp, t ∈ toks := fun t ht => hrest t (List.mem_of_mem_take ht)
          have hdrop : ∀ t ∈ rest.drop sp, t ∈ toks := fun t ht => hrest t (List.mem_of_mem_drop ht)
          by_cases hboth : (k < leafCountToks (rest.take sp) &&
              k < leafCountToks (rest.drop sp)) = true
          · simp only [hboth, ↓reduceIte]
            exact ⟨(fun h => by cases h), hLR, hcurLen, by simp; omega, by simp; omega,
              hL, hR, hC, htake, hdrop⟩
          · simp only [hboth, Bool.false_eq_true, ↓reduceIte]
            by_cases hla : leafCountToks (rest.take sp) ≤ k
            · have hctxL' : ∀ t ∈ st.ctxL ++ op :: rest.take sp, t ∈ toks := fun t ht => by
                rcases List.mem_append.1 ht with ht | ht
                · exact hL t ht
                · rcases List.mem_cons.1 ht with rfl | ht
                  · exact hop
                  · exact htake t ht
              simp only [hla, ↓reduceIte]
              split_ifs
              · exact ⟨(fun _ => by simp; omega), by simp; omega, by simp; omega, hu1, hu2,
                  hctxL', hR, hdrop, hU1, hU2⟩
              · exact ⟨(fun h => by cases h), by simp; omega, hcurLen, by simp; omega, hu2,
                  hctxL', hR, hC, hdrop, hU2⟩
            · have hctxL' : ∀ t ∈ st.ctxL ++ [op], t ∈ toks := fun t ht =>
                (List.mem_append.1 ht).elim (hL t) fun h => (List.mem_singleton.1 h) ▸ hop
              have hctxR' : ∀ t ∈ rest.drop sp ++ st.ctxR, t ∈ toks := fun t ht =>
                (List.mem_append.1 ht).elim (hdrop t) (hR t)
              simp only [hla, ↓reduceIte]
              split_ifs
              · exact ⟨(fun _ => by simp; omega), by simp; omega, by simp; omega, hu1, hu2,
                  hctxL', hctxR', htake, hU1, hU2⟩
              · exact ⟨(fun h => by cases h), by simp; omega, hcurLen, by simp; omega, hu2,
                  hctxL', hctxR', hC, htake, hU2⟩
        · simp only [htag, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(fun h => by cases h), hLR, hcurLen, hcurLen, hu2, hL, hR, hC, hC, hU2⟩

private theorem occ_pos_of_mem_varsOfNnfToks {n u : ℕ} (hult : u < n)
    (F : DMFormula n) (hu : u ∈ varsOfNnfToks (nnfToTokens F)) :
    0 < F.occ ⟨u, hult⟩ := by
  rw [mem_varsOfNnfToks_iff] at hu
  obtain ⟨t, ht, htg, htu⟩ := hu
  induction F with
  | const c =>
    cases c <;> simp only [nnfToTokens, List.mem_singleton] at ht <;> subst ht <;> simp at htg
  | lit j p =>
    cases p <;> simp only [nnfToTokens, List.mem_singleton] at ht <;> subst ht <;>
      · have hji : j = ⟨u, hult⟩ := Fin.ext htu
        simp [hji]
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [nnfToTokens, List.cons_append, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | hA | hB
    · simp at htg
    · have := ihA hA
      simp only [DMFormula.occ_and, DMFormula.occ_or]
      omega
    · have := ihB hB
      simp only [DMFormula.occ_and, DMFormula.occ_or]
      omega

/-- Reassemble one `MacroTok` under `rho` using canonicalizer `table`. -/
@[expose]
def reassembleMacroTok (v : ℕ) (table : List MinNnfEntry)
    (rho : List (ℕ × Bool)) (tok : MacroTok) : List NnfTok :=
  if tok.tag = 0 then canonWithTable v table (restrictNnfToks rho tok.comp)
  else if tok.tag = 1 then [⟨4, 0⟩]
  else [⟨5, 0⟩]

/-- Reassemble a macro-tree under restriction `rho` by canonicalizing each leaf component in
`table`, flattening back to Polish-prefix `NnfTok`, and simplifying constants. -/
@[expose]
def reassembleMacroTree (v : ℕ) (table : List MinNnfEntry)
    (rho : List (ℕ × Bool)) (mt : List MacroTok) : List NnfTok :=
  simplifyNnfToks (mt.flatMap (reassembleMacroTok v table rho))

theorem reassembleMacroTree_spec {n v cap : ℕ}
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap)
    (ρ : PartialAssignment (Fin n)) (rho : List (ℕ × Bool))
    (hrho : ∀ i : Fin n, (rho.find? fun p => decide (p.1 = i.val)).map Prod.snd = ρ i)
    (M : MacroTree n) (hMsz : ∀ G ∈ M.leaves, G.leafSize ≤ v) :
    ∃ H : DMFormula n,
      reassembleMacroTree v (buildMinNnfTable v cap) rho (macroTreeToTokens M) = nnfToTokens H ∧
      (∀ x : BitString n, H.eval x = M.eval (ρ.fill x)) ∧
      H.leafSize ≤ (M.leaves.map fun G => Boolean.formulaSize (G.eval ∘ ρ.fill)).sum ∧
      H.IsConstOrNoConst ∧
      ∀ i : Fin n, H.occ i ≠ 0 → ρ i = none ∧ ∃ G ∈ M.leaves, G.occ i ≠ 0 := by
  classical
  have hleaf : ∀ G : DMFormula n, G.leafSize ≤ v →
      ∃ HG : DMFormula n,
        canonWithTable v (buildMinNnfTable v cap) (restrictNnfToks rho (nnfToTokens G)) =
          nnfToTokens HG ∧
        HG.eval = G.eval ∘ ρ.fill ∧
        HG.leafSize = Boolean.formulaSize (G.eval ∘ ρ.fill) ∧
        ∀ i : Fin n, HG.occ i ≠ 0 → ρ i = none ∧ G.occ i ≠ 0 := by
    intro G hGv
    let Gr := nnfSimplify (nnfRestrict ρ G)
    have hGr_ev : Gr.eval = G.eval ∘ ρ.fill := funext fun x =>
      (eval_nnfSimplify _ x).trans (eval_nnfRestrict ρ G x)
    obtain ⟨HG, hHG_tok, _, hHG_ev, hHG_sz, _, hHG_vars⟩ := canonWithTable_spec hcap Gr
      ((leafSize_nnfSimplify_le _).trans ((leafSize_nnfRestrict_le ρ G).trans hGv))
    refine ⟨HG, by rw [restrictNnfToks_eq ρ rho hrho G]; exact hHG_tok,
      hHG_ev.trans hGr_ev, hHG_sz.trans (congrArg Boolean.formulaSize hGr_ev), fun i hi => ?_⟩
    have hpos := occ_pos_of_mem_varsOfNnfToks i.isLt Gr (hHG_vars i hi)
    simp only [Fin.eta] at hpos
    have hle : Gr.occ i ≤ G.occ i := (occ_nnfSimplify_le i _).trans (occ_nnfRestrict_le ρ i G)
    refine ⟨?_, by omega⟩
    by_contra hne
    have h0 : Gr.occ i = 0 := Nat.le_zero.1 <|
      (occ_nnfSimplify_le i _).trans (by rw [occ_nnfRestrict_eq_zero ρ hne G])
    omega
  let pick (G : DMFormula n) : DMFormula n :=
    if h : G.leafSize ≤ v then Classical.choose (hleaf G h) else G
  have hflat : ∀ T : MacroTree n, (∀ G ∈ T.leaves, G.leafSize ≤ v) →
      (macroTreeToTokens T).flatMap (reassembleMacroTok v (buildMinNnfTable v cap) rho) =
        nnfToTokens (T.flattenWith pick) := by
    intro T
    induction T with
    | leaf G =>
      intro hT
      have hGv := hT G (by simp [MacroTree.leaves])
      simp only [macroTreeToTokens, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        reassembleMacroTok, ↓reduceIte, MacroTree.flattenWith, pick, hGv, ↓reduceDIte]
      exact (Classical.choose_spec (hleaf G hGv)).1
    | and _ _ ihL ihR | or _ _ ihL ihR =>
      intro hT
      simp only [macroTreeToTokens, List.cons_append, List.flatMap_cons, List.flatMap_append,
        reassembleMacroTok, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, MacroTree.flattenWith, nnfToTokens]
      rw [ihL fun G hG => hT G (by simp [MacroTree.leaves, hG]),
        ihR fun G hG => hT G (by simp [MacroTree.leaves, hG])]; rfl
  let raw : DMFormula n := M.flattenWith pick
  refine ⟨nnfSimplify raw, by rw [reassembleMacroTree, hflat M hMsz, simplifyNnfToks_eq],
    fun x => (eval_nnfSimplify raw x).trans <|
      M.eval_flattenWith pick x (ρ.fill x) fun G hG => by
        have hGv := hMsz G hG
        simp only [pick, hGv, ↓reduceDIte]
        exact congrFun (Classical.choose_spec (hleaf G hGv)).2.1 x,
    (leafSize_nnfSimplify_le raw).trans <| by
      rw [MacroTree.leafSize_flattenWith]
      exact le_of_eq <| congrArg List.sum <| List.map_congr_left fun G hG => by
        have hGv := hMsz G hG
        simp only [pick, hGv, ↓reduceDIte]
        exact (Classical.choose_spec (hleaf G hGv)).2.2.1,
    nnfSimplify_isConstOrNoConst raw, fun i hi => ?_⟩
  have hraw_ne : raw.occ i ≠ 0 := by
    have := occ_nnfSimplify_le i raw; omega
  rw [MacroTree.occ_flattenWith] at hraw_ne
  obtain ⟨c, hc, hne0⟩ : ∃ c ∈ M.leaves.map (fun G => (pick G).occ i), c ≠ 0 := by
    by_contra hall; push Not at hall; exact hraw_ne (List.sum_eq_zero hall)
  obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hc
  have hGv := hMsz G hG
  simp only [pick, hGv, ↓reduceDIte] at hne0
  have ⟨hρi, hGi⟩ := (Classical.choose_spec (hleaf G hGv)).2.2.2 i hne0
  exact ⟨hρi, G, hG, hGi⟩

/-! ### Conditional-expectation greedy variable selection and McDiarmid tail -/

/-- All length-`r` ternary lists over `{0, 1, 2}` (`0` = free, `1` = `false`, `2` = `true`). -/
@[expose]
def ternEnum : ℕ → List (List ℕ)
  | 0 => [[]]
  | r + 1 => (ternEnum r).flatMap fun s => [0 :: s, 1 :: s, 2 :: s]

theorem length_ternEnum (r : ℕ) : (ternEnum r).length = 3 ^ r := by
  induction r with
  | zero => rfl
  | succ _ ih => simp [ternEnum, List.length_flatMap, ih, pow_succ]

theorem mem_ternEnum_iff {r : ℕ} {t : List ℕ} :
    t ∈ ternEnum r ↔ t.length = r ∧ ∀ c ∈ t, c = 0 ∨ c = 1 ∨ c = 2 := by
  induction r generalizing t with
  | zero =>
    simp only [ternEnum, List.mem_singleton]
    exact ⟨by rintro rfl; simp, fun ⟨h, _⟩ => List.eq_nil_of_length_eq_zero h⟩
  | succ r ih =>
    simp only [ternEnum, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨s, hs, rfl | rfl | rfl⟩ <;>
      · obtain ⟨hsl, hsc⟩ := ih.1 hs
        refine ⟨by simp [hsl], fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hcs
        · simp
        · exact hsc c hcs
    · rintro ⟨hlen, hc⟩
      cases t with
      | nil => simp at hlen
      | cons a s =>
        have hs : s ∈ ternEnum r := ih.2 ⟨by simpa using hlen,
          fun c hcs => hc c (List.mem_cons_of_mem _ hcs)⟩
        rcases hc a (List.mem_cons_self ..) with rfl | rfl | rfl
        · exact ⟨s, hs, Or.inl rfl⟩
        · exact ⟨s, hs, Or.inr (Or.inl rfl)⟩
        · exact ⟨s, hs, Or.inr (Or.inr rfl)⟩

private theorem nodup_ternEnum (r : ℕ) : (ternEnum r).Nodup := by
  induction r with
  | zero => simp [ternEnum]
  | succ _ ih =>
    simp only [ternEnum, List.nodup_flatMap]
    refine ⟨fun _ _ => by simp, ih.imp_of_mem fun {_ _} _ _ hne _ ha₁ ha₂ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha₁ ha₂
      rcases ha₁ with rfl | rfl | rfl <;> rcases ha₂ with h | h | h <;> cases h <;> exact hne rfl⟩

/-- Convert a local ternary code list on `us` into a variable-assignment list `List (ℕ × Bool)`. -/
@[expose]
def ternToPartial (us t : List ℕ) : List (ℕ × Bool) :=
  (us.zip t).flatMap fun p =>
    if p.2 = 1 then [(p.1, false)]
    else if p.2 = 2 then [(p.1, true)]
    else []

/-- Exact integer single-coordinate weight under `p_step = 2 ^ (-a)` (scaled by `2 ^ (a + 1)`),
conditioned on previous free/fixed decisions `dec : List (ℕ × Bool)`. -/
@[expose]
def coordWeight (a : ℕ) (dec : List (ℕ × Bool)) (u c : ℕ) : ℕ :=
  match dec.find? fun p => decide (p.1 = u) with
  | some (_, true) => if c = 0 then 2 ^ (a + 1) else 0
  | some (_, false) => if c = 0 then 0 else 2 ^ a
  | none => if c = 0 then 2 else 2 ^ a - 1

/-- Product of `coordWeight` over `(u, c) ∈ us.zip t`. -/
@[expose]
def ternWeight (a : ℕ) (us : List ℕ) (dec : List (ℕ × Bool)) (t : List ℕ) : ℕ :=
  ((us.zip t).map fun p => coordWeight a dec p.1 p.2).prod

private theorem ternWeight_martingale {a u : ℕ} {dec : List (ℕ × Bool)}
    (hu : ∀ p ∈ dec, p.1 ≠ u) :
    ∀ {us t : List ℕ}, us.Nodup → t.length = us.length → (∀ c ∈ t, c = 0 ∨ c = 1 ∨ c = 2) →
      ternWeight a us ((u, true) :: dec) t + (2 ^ a - 1) * ternWeight a us ((u, false) :: dec) t =
        2 ^ a * ternWeight a us dec t := by
  have hpow : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hno_u : ∀ (b : Bool) (us t : List ℕ), u ∉ us →
      ternWeight a us ((u, b) :: dec) t = ternWeight a us dec t := fun b us t hnot => by
    unfold ternWeight; congr 1
    refine List.map_congr_left fun p hp => ?_
    have hne : p.1 ≠ u := fun h => hnot (h ▸ (List.of_mem_zip hp).1)
    simp only [coordWeight, List.find?_cons, decide_eq_false (Ne.symm hne)]
  intro us
  induction us with
  | nil =>
    intro t _ ht _; cases t with
    | nil => simp only [ternWeight, List.zip_nil_left, List.map_nil, List.prod_nil]; omega
    | cons _ _ => simp at ht
  | cons v us' ih =>
    intro t hnd ht hc; cases t with
    | nil => simp at ht
    | cons c t' =>
      rw [List.nodup_cons] at hnd
      have ht' : t'.length = us'.length := by simpa using ht
      by_cases hvu : v = u
      · subst hvu
        have hfind_none : dec.find? (fun p => decide (p.1 = v)) = none :=
          List.find?_eq_none.2 fun p hp => by simp [hu p hp]
        simp only [ternWeight, List.zip_cons_cons, List.map_cons, List.prod_cons]
        rw [show ((us'.zip t').map fun p => coordWeight a ((v, true) :: dec) p.1 p.2).prod =
              ((us'.zip t').map fun p => coordWeight a dec p.1 p.2).prod from
                hno_u true us' t' hnd.1,
          show ((us'.zip t').map fun p => coordWeight a ((v, false) :: dec) p.1 p.2).prod =
              ((us'.zip t').map fun p => coordWeight a dec p.1 p.2).prod from
                hno_u false us' t' hnd.1]
        have hhead : coordWeight a ((v, true) :: dec) v c +
            (2 ^ a - 1) * coordWeight a ((v, false) :: dec) v c =
            2 ^ a * coordWeight a dec v c := by
          simp only [coordWeight, List.find?_cons, decide_true, hfind_none]
          rcases hc c (List.mem_cons_self ..) with rfl | rfl | rfl <;> simp [pow_succ, Nat.mul_comm]
        have := congrArg (· * ((us'.zip t').map fun p => coordWeight a dec p.1 p.2).prod) hhead
        linarith
      · have hhead_eq : ∀ b : Bool, coordWeight a ((u, b) :: dec) v c = coordWeight a dec v c :=
          fun b => by simp only [coordWeight, List.find?_cons, decide_eq_false (Ne.symm hvu)]
        have hih := ih hnd.2 ht' fun x hx => hc x (List.mem_cons_of_mem _ hx)
        simp only [ternWeight, List.zip_cons_cons, List.map_cons, List.prod_cons,
          hhead_eq true, hhead_eq false] at hih ⊢
        have := congrArg (coordWeight a dec v c * ·) hih; linarith

/-- Scaled integer conditional expectation `2 ^ ((a + 1) * v) * 𝔼[L_min(G ↾ ρ) | dec]` for one
component `toks` (truncating `varsOfNnfToks toks` to at most `v` variables so malformed inputs
with `|vars| > v` still run in polynomial time). -/
@[expose]
def compExpScaled (v : ℕ) (table : List MinNnfEntry) (a : ℕ)
    (dec : List (ℕ × Bool)) (toks : List NnfTok) : ℕ :=
  let us := (varsOfNnfToks toks).take v
  2 ^ ((a + 1) * (v - us.length)) *
    ((ternEnum us.length).map fun t =>
      ternWeight a us dec t * canonLeafSize v table (restrictNnfToks (ternToPartial us t) toks)).sum

/-- Total scaled conditional expectation summed across all macro-tree components `comps`. -/
@[expose]
def totalExpScaled (v : ℕ) (table : List MinNnfEntry) (a : ℕ)
    (dec : List (ℕ × Bool)) (comps : List (List NnfTok)) : ℕ :=
  (comps.map (compExpScaled v table a dec)).sum

private theorem compExpScaled_martingale {v a : ℕ} (table : List MinNnfEntry)
    {u : ℕ} {dec : List (ℕ × Bool)} (hu : ∀ p ∈ dec, p.1 ≠ u) (toks : List NnfTok) :
    compExpScaled v table a ((u, true) :: dec) toks +
      (2 ^ a - 1) * compExpScaled v table a ((u, false) :: dec) toks =
      2 ^ a * compExpScaled v table a dec toks := by
  unfold compExpScaled; dsimp only; set us := (varsOfNnfToks toks).take v
  have hsum : ∀ (l : List (List ℕ)), (∀ t ∈ l, t ∈ ternEnum us.length) →
      (l.map fun t => ternWeight a us ((u, true) :: dec) t *
          canonLeafSize v table (restrictNnfToks (ternToPartial us t) toks)).sum +
        (2 ^ a - 1) * (l.map fun t => ternWeight a us ((u, false) :: dec) t *
          canonLeafSize v table (restrictNnfToks (ternToPartial us t) toks)).sum =
        2 ^ a * (l.map fun t => ternWeight a us dec t *
          canonLeafSize v table (restrictNnfToks (ternToPartial us t) toks)).sum := by
    intro l; induction l with
    | nil => intro _; simp
    | cons t l ih =>
      intro hl
      obtain ⟨htlen, htc⟩ := mem_ternEnum_iff.1 (hl t (List.mem_cons_self ..))
      have hnd : us.Nodup := (List.take_sublist v _).nodup (nodup_varsOfNnfToks toks)
      have hterm := congrArg (· * canonLeafSize v table (restrictNnfToks (ternToPartial us t) toks))
        (ternWeight_martingale (a := a) hu hnd htlen htc)
      have hih := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons]; linarith
  have := congrArg (2 ^ ((a + 1) * (v - us.length)) * ·) (hsum _ fun _ h => h)
  linarith

private theorem totalExpScaled_martingale {v a : ℕ} (table : List MinNnfEntry)
    {u : ℕ} {dec : List (ℕ × Bool)} (hu : ∀ p ∈ dec, p.1 ≠ u) (comps : List (List NnfTok)) :
    totalExpScaled v table a ((u, true) :: dec) comps +
      (2 ^ a - 1) * totalExpScaled v table a ((u, false) :: dec) comps =
      2 ^ a * totalExpScaled v table a dec comps := by
  induction comps with
  | nil => simp [totalExpScaled]
  | cons G _ ih =>
    simp only [totalExpScaled, List.map_cons, List.sum_cons] at ih ⊢
    have := compExpScaled_martingale (v := v) (a := a) table hu G; linarith

/-- One scaled binomial DP row transition for `binomRow`. -/
@[expose]
def binomRowStep (a : ℕ) (row : List ℕ) : List ℕ :=
  (List.range (row.length + 1)).map fun i =>
    (if i = 0 then 0 else row.getD (i - 1) 0) + (2 ^ a - 1) * row.getD i 0

/-- Exact integer scaled binomial distribution row after `r` remaining variables. -/
@[expose]
def binomRow (a r : ℕ) : List ℕ :=
  (binomRowStep a)^[r] [1]

theorem length_binomRow (a r : ℕ) : (binomRow a r).length = r + 1 := by
  induction r with
  | zero => rfl
  | succ _ ih =>
    rw [binomRow, Function.iterate_succ_apply']
    change (binomRowStep a (binomRow a _)).length = _; simp [binomRowStep, ih]

theorem getD_binomRow (a r i : ℕ) :
    (binomRow a r).getD i 0 = r.choose i * (2 ^ a - 1) ^ (r - i) := by
  induction r generalizing i with
  | zero => cases i <;> simp [binomRow]
  | succ r ih =>
    rw [binomRow, Function.iterate_succ_apply']
    change (binomRowStep a (binomRow a r)).getD i 0 = _
    have hlen := length_binomRow a r
    by_cases hi : i < r + 2
    · rw [binomRowStep, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega), Option.map_some, Option.getD_some]
      cases i with
      | zero =>
        simp only [↓reduceIte, zero_add, ih 0, Nat.choose_zero_right, one_mul, Nat.sub_zero,
          pow_succ']
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih j, ih (j + 1)]
        by_cases hjr : j ≤ r
        · rw [Nat.choose_succ_succ]
          by_cases hjeq : j = r
          · subst hjeq
            rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j)]
            simp
          · rw [Nat.succ_sub_succ, show r - j = (r - (j + 1)) + 1 by omega, pow_succ']
            ring
        · rw [Nat.choose_eq_zero_of_lt (by omega : r < j),
            Nat.choose_eq_zero_of_lt (by omega : r < j + 1),
            Nat.choose_eq_zero_of_lt (by omega : r + 1 < j + 1)]
          simp
    · rw [binomRowStep, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; omega),
        Option.getD_none, Nat.choose_eq_zero_of_lt (by omega), zero_mul]

/-- Exact integer-scaled binomial lower tail `2 ^ (a * n') * Pr[Bin(r, 2 ^ (-a)) + c < mLo]`. -/
@[expose]
def binomTailScaled (a n' c r mLo : ℕ) : ℕ :=
  2 ^ (a * (n' - r)) * ((binomRow a r).take (mLo - c)).sum

private theorem sum_take_binomRow_eq (a r k : ℕ) :
    ((binomRow a r).take k).sum =
      ∑ i ∈ Finset.range k, r.choose i * (2 ^ a - 1) ^ (r - i) := by
  have haux : ∀ m : ℕ, ((binomRow a r).take m).sum =
      ∑ i ∈ Finset.range m, (binomRow a r).getD i 0 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      by_cases hm : m < (binomRow a r).length
      · rw [List.take_succ_eq_append_getElem hm, List.sum_append, List.sum_singleton,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
          Nat.add_zero]
  rw [haux k]; exact Finset.sum_congr rfl fun i _ => getD_binomRow a r i

private theorem binomTailScaled_martingale {a n' c r mLo : ℕ} (hr : r + 1 ≤ n') :
    binomTailScaled a n' (c + 1) r mLo + (2 ^ a - 1) * binomTailScaled a n' c r mLo =
      2 ^ a * binomTailScaled a n' c (r + 1) mLo := by
  unfold binomTailScaled
  have hpow_eq : 2 ^ (a * (n' - r)) = 2 ^ a * 2 ^ (a * (n' - (r + 1))) := by
    rw [← pow_add, show a + a * (n' - (r + 1)) = a * (n' - r) by
      rw [show n' - r = (n' - (r + 1)) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_comm]]
  rw [hpow_eq, sum_take_binomRow_eq, sum_take_binomRow_eq, sum_take_binomRow_eq]
  have hsum :
      (∑ i ∈ Finset.range (mLo - (c + 1)), r.choose i * (2 ^ a - 1) ^ (r - i)) +
        (2 ^ a - 1) * (∑ i ∈ Finset.range (mLo - c), r.choose i * (2 ^ a - 1) ^ (r - i)) =
      ∑ i ∈ Finset.range (mLo - c), (r + 1).choose i * (2 ^ a - 1) ^ (r + 1 - i) := by
    by_cases hmc : mLo ≤ c
    · rw [show mLo - (c + 1) = 0 by omega, show mLo - c = 0 by omega]; simp
    · set k := mLo - (c + 1)
      rw [show mLo - c = k + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, pow_succ', Nat.succ_sub_succ]
      rw [mul_add, Finset.mul_sum]
      have hmid :
          (∑ i ∈ Finset.range k, r.choose i * (2 ^ a - 1) ^ (r - i)) +
            ∑ i ∈ Finset.range k, (2 ^ a - 1) * (r.choose (i + 1) * (2 ^ a - 1) ^ (r - (i + 1))) =
          ∑ i ∈ Finset.range k, (r + 1).choose (i + 1) * (2 ^ a - 1) ^ (r - i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.choose_succ_succ]
        by_cases hir : i + 1 ≤ r
        · rw [show r - i = (r - (i + 1)) + 1 by omega, pow_succ']; ring
        · simp [Nat.choose_eq_zero_of_lt (by omega : r < i + 1)]
      linarith
  have := congrArg (2 ^ a * 2 ^ (a * (n' - (r + 1))) * ·) hsum; linarith

/-- Combined exact integer potential:
`P(dec, c, rem) = W_X(dec) * D_E + 2 * B_X * D_X * W_E(c, rem)` where `D_X = 2 ^ ((a + 1) * v)`
and `D_E = 2 ^ (a * n')`. -/
@[expose]
def condPot (v : ℕ) (table : List MinNnfEntry) (a n' B_X mLo : ℕ)
    (comps : List (List NnfTok)) (dec : List (ℕ × Bool)) (c rem : ℕ) : ℕ :=
  totalExpScaled v table a dec comps * 2 ^ (a * n') +
    2 * B_X * 2 ^ ((a + 1) * v) * binomTailScaled a n' c rem mLo

private theorem condPot_martingale {v a n' B_X mLo c rem : ℕ} (hrem : rem + 1 ≤ n')
    (table : List MinNnfEntry) (comps : List (List NnfTok)) {u : ℕ} {dec : List (ℕ × Bool)}
    (hu : ∀ p ∈ dec, p.1 ≠ u) :
    condPot v table a n' B_X mLo comps ((u, true) :: dec) (c + 1) rem +
      (2 ^ a - 1) * condPot v table a n' B_X mLo comps ((u, false) :: dec) c rem =
      2 ^ a * condPot v table a n' B_X mLo comps dec c (rem + 1) := by
  unfold condPot
  have h1 := congrArg (· * 2 ^ (a * n'))
    (totalExpScaled_martingale (v := v) (a := a) table hu comps)
  have h2 := congrArg (2 * B_X * 2 ^ ((a + 1) * v) * ·)
    (binomTailScaled_martingale (a := a) (n' := n') (c := c) (r := rem) (mLo := mLo) hrem)
  linarith

/-- State of the greedy conditional-expectation free-set scan (`chooseFreeStep`). -/
structure ChooseFreeState where
  /-- Decisions recorded so far (`(u, true)` for free, `(u, false)` for fixed). -/
  dec : List (ℕ × Bool)
  /-- Number of variables chosen as free so far. -/
  freeCount : ℕ
  /-- Number of remaining undecided variables. -/
  rem : ℕ
  deriving DecidableEq

instance : Inhabited ChooseFreeState := ⟨⟨[], 0, 0⟩⟩

/-- One greedy step of deterministic free-set selection on variable `u`. -/
@[expose]
def chooseFreeStep (v : ℕ) (table : List MinNnfEntry) (a n' B_X mLo : ℕ)
    (comps : List (List NnfTok)) (st : ChooseFreeState) (u : ℕ) : ChooseFreeState :=
  let rem' := st.rem - 1
  let pIn := condPot v table a n' B_X mLo comps ((u, true) :: st.dec) (st.freeCount + 1) rem'
  let pOut := condPot v table a n' B_X mLo comps ((u, false) :: st.dec) st.freeCount rem'
  if pIn ≤ pOut then ⟨(u, true) :: st.dec, st.freeCount + 1, rem'⟩
  else ⟨(u, false) :: st.dec, st.freeCount, rem'⟩

/-- Deterministic free-set selector returning `(J, fixVars)` with `J.length = mLo` (when
`vLight` has `n' ≥ mLo` variables and initial potential `< B_X * D_X * D_E`). -/
@[expose]
def chooseFreeSet (v : ℕ) (table : List MinNnfEntry) (a B_X mLo : ℕ)
    (vLight : List ℕ) (comps : List (List NnfTok)) : List ℕ × List ℕ :=
  let n' := vLight.length
  let res := vLight.foldl (chooseFreeStep v table a n' B_X mLo comps) ⟨[], 0, n'⟩
  let rawJ := vLight.filter fun u =>
    match res.dec.find? fun p => decide (p.1 = u) with
    | some (_, true) => true
    | _ => false
  let J := rawJ.take mLo
  let fixVars := vLight.filter fun u => !(J.contains u)
  (J, fixVars)

private theorem chooseFreeStep_pot_le {v a n' B_X mLo : ℕ}
    (table : List MinNnfEntry) (comps : List (List NnfTok)) :
    ∀ (vs : List ℕ) (st : ChooseFreeState),
      vs.Nodup → vs.length = st.rem → st.rem ≤ n' →
      (∀ u ∈ vs, ∀ p ∈ st.dec, p.1 ≠ u) →
      let res := vs.foldl (chooseFreeStep v table a n' B_X mLo comps) st
      res.rem = 0 ∧
      res.freeCount = st.freeCount + (vs.filter fun u =>
        match res.dec.find? fun p => decide (p.1 = u) with
        | some (_, true) => true | _ => false).length ∧
      (∀ p ∈ res.dec, p ∈ st.dec ∨ p.1 ∈ vs) ∧
      (∀ u ∈ vs, ∃ b : Bool, res.dec.find? (fun p => decide (p.1 = u)) = some (u, b)) ∧
      condPot v table a n' B_X mLo comps res.dec res.freeCount 0 ≤
        condPot v table a n' B_X mLo comps st.dec st.freeCount st.rem := by
  have hprefix : ∀ (l : List ℕ) (st0 : ChooseFreeState),
      ∃ pref, (l.foldl (chooseFreeStep v table a n' B_X mLo comps) st0).dec = pref ++ st0.dec ∧
        ∀ p ∈ pref, p.1 ∈ l := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl, fun _ h => by simp at h⟩
    | cons x xs ihx =>
      intro st0
      dsimp only [List.foldl_cons, chooseFreeStep]
      have hbranch : ∀ (b : Bool) (c1 : ℕ),
          ∃ pref, (xs.foldl (chooseFreeStep v table a n' B_X mLo comps)
              ⟨(x, b) :: st0.dec, c1, st0.rem - 1⟩).dec = pref ++ st0.dec ∧
            ∀ p ∈ pref, p.1 ∈ x :: xs := fun b c1 => by
        obtain ⟨pref, hEq, hmem⟩ := ihx ⟨(x, b) :: st0.dec, c1, st0.rem - 1⟩
        refine ⟨pref ++ [(x, b)], by simp only [hEq, List.append_assoc, List.singleton_append],
          fun p hp => (List.mem_append.1 hp).elim (fun h => List.mem_cons_of_mem _ (hmem p h))
            (fun h => (List.mem_singleton.1 h) ▸ List.mem_cons_self ..)⟩
      split_ifs <;> exact hbranch _ _
  intro vs
  induction vs with
  | nil =>
    intro ⟨dec, c, rem⟩ _ hlen _ _
    obtain rfl : rem = 0 := hlen.symm
    exact ⟨rfl, by simp, fun _ hp => Or.inl hp, fun _ hu => by simp at hu, le_rfl⟩
  | cons u vs' ih =>
    intro ⟨dec, c, rem⟩ hnd hlen hrem hdisj
    dsimp only at hlen hrem hdisj
    rw [List.nodup_cons] at hnd
    have hrem_eq : rem = vs'.length + 1 := by simpa using hlen.symm
    have hmart := condPot_martingale (v := v) (a := a) (n' := n') (B_X := B_X) (mLo := mLo)
      (c := c) (rem := vs'.length) (by omega) table comps (hdisj u (List.mem_cons_self ..))
    have hstep_le :
        (if condPot v table a n' B_X mLo comps ((u, true) :: dec) (c + 1) vs'.length ≤
            condPot v table a n' B_X mLo comps ((u, false) :: dec) c vs'.length
          then condPot v table a n' B_X mLo comps ((u, true) :: dec) (c + 1) vs'.length
          else condPot v table a n' B_X mLo comps ((u, false) :: dec) c vs'.length) ≤
        condPot v table a n' B_X mLo comps dec c (vs'.length + 1) := by
      have h1a : 2 ^ a = 1 + (2 ^ a - 1) := by have := Nat.one_le_two_pow (n := a); omega
      split_ifs <;> nlinarith
    have hcomb : ∀ (b : Bool),
        let c1 := c + b.toNat
        condPot v table a n' B_X mLo comps ((u, b) :: dec) c1 vs'.length ≤
          condPot v table a n' B_X mLo comps dec c (vs'.length + 1) →
        let res := vs'.foldl (chooseFreeStep v table a n' B_X mLo comps)
          ⟨(u, b) :: dec, c1, vs'.length⟩
        res.rem = 0 ∧
        res.freeCount = c + ((u :: vs').filter fun w =>
          match res.dec.find? fun p => decide (p.1 = w) with
          | some (_, true) => true | _ => false).length ∧
        (∀ p ∈ res.dec, p ∈ dec ∨ p.1 ∈ u :: vs') ∧
        (∀ w ∈ u :: vs', ∃ b' : Bool, res.dec.find? (fun p => decide (p.1 = w)) = some (w, b')) ∧
        condPot v table a n' B_X mLo comps res.dec res.freeCount 0 ≤
          condPot v table a n' B_X mLo comps dec c (vs'.length + 1) := by
      intro b c1 hle_b
      have hdisj' : ∀ w ∈ vs', ∀ p ∈ (u, b) :: dec, p.1 ≠ w := fun w hw p hp =>
        (List.mem_cons.1 hp).elim
          (fun h heq => hnd.1 ((show w = u from heq.symm.trans (congrArg Prod.fst h)) ▸ hw))
          (hdisj w (List.mem_cons_of_mem _ hw) p)
      obtain ⟨h0, hc1, hmem1, hfind1, hpot1⟩ :=
        ih ⟨(u, b) :: dec, c1, vs'.length⟩ hnd.2 rfl (show vs'.length ≤ n' by omega) hdisj'
      obtain ⟨pref, hpref_eq, hpref_mem⟩ := hprefix vs' ⟨(u, b) :: dec, c1, vs'.length⟩
      have hfu : (vs'.foldl (chooseFreeStep v table a n' B_X mLo comps)
          ⟨(u, b) :: dec, c1, vs'.length⟩).dec.find? (fun p => decide (p.1 = u)) = some (u, b) := by
        rw [hpref_eq, List.find?_append, List.find?_eq_none.2 fun p hp =>
          by simp [show p.1 ≠ u from fun h => hnd.1 (h ▸ hpref_mem p hp)]]
        simp
      refine ⟨h0, ?_, fun p hp => (hmem1 p hp).elim
        (fun h => (List.mem_cons.1 h).elim (fun h' => Or.inr (h' ▸ List.mem_cons_self ..)) Or.inl)
        (fun h => Or.inr (List.mem_cons_of_mem _ h)),
        fun w hw => (List.mem_cons.1 hw).elim (fun h => h.symm ▸ ⟨b, hfu⟩) (hfind1 w),
        hpot1.trans hle_b⟩
      rw [List.filter_cons, hfu]
      cases b <;> simpa [c1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc1
    simp only [List.foldl_cons, chooseFreeStep, hrem_eq, Nat.add_sub_cancel]
    split_ifs with hle
    · exact hcomb true (by simpa [hle] using hstep_le)
    · exact hcomb false (by simpa [hle] using hstep_le)

/-- Partial assignment induced by setting `fixVars[j]` to `z j` (`j : Fin fixVars.length`) and
leaving all other coordinates of `Fin n` free. -/
@[expose]
def partialOfFixList (n : ℕ) (fixVars : List ℕ) (z : BitString fixVars.length) :
    PartialAssignment (Fin n) :=
  fun i =>
    if h : i.val ∈ fixVars then
      some (z ⟨fixVars.idxOf i.val, List.idxOf_lt_length_of_mem h⟩)
    else none

/-- Association list `(fixVars[j], z j)` corresponding to `partialOfFixList`. -/
@[expose]
def assocOfFixList (fixVars : List ℕ) (z : List Bool) : List (ℕ × Bool) :=
  fixVars.zip z

theorem find?_assocOfFixList {n : ℕ} {fixVars : List ℕ}
    (z : BitString fixVars.length) (i : Fin n) :
    ((assocOfFixList fixVars (List.ofFn z)).find? fun p => decide (p.1 = i.val)).map Prod.snd =
      partialOfFixList n fixVars z i := by
  induction fixVars with
  | nil => simp [assocOfFixList, partialOfFixList]
  | cons u us ih =>
    by_cases hiu : u = i.val
    · subst hiu
      simp [assocOfFixList, partialOfFixList]
    · simp only [assocOfFixList, List.ofFn_succ, List.zip_cons_cons, List.find?_cons,
        decide_eq_false hiu, partialOfFixList, List.mem_cons, Ne.symm hiu, false_or]
      have hih := ih (fun j => z j.succ)
      unfold assocOfFixList partialOfFixList at hih
      rw [hih]
      split_ifs with h
      · simp [List.idxOf_cons_ne _ hiu]
      · rfl

private theorem partialOfFixList_update_ne {n : ℕ} {fixVars : List ℕ}
    (z : BitString fixVars.length) (j : Fin fixVars.length) (b : Bool)
    {i : Fin n} (hi : i.val ≠ fixVars[j.val]) :
    partialOfFixList n fixVars (update z j b) i = partialOfFixList n fixVars z i := by
  unfold partialOfFixList
  split_ifs with hm
  · have hne : (⟨fixVars.idxOf i.val, List.idxOf_lt_length_of_mem hm⟩ : Fin fixVars.length) ≠ j :=
      fun heq => hi <| by
        have hval : fixVars.idxOf i.val = j.val := congrArg Fin.val heq
        calc i.val = fixVars[fixVars.idxOf i.val]'(List.idxOf_lt_length_of_mem hm) :=
              (List.getElem_idxOf _).symm
          _ = fixVars[j.val] := by simp only [hval]
    rw [update_of_ne hne]
  · rfl

/-- **McDiarmid bounded-differences tail bound** for `f(z) = ∑ G ∈ M.leaves, formulaSize (G ↾ z)`
on the uniform cube `BitString fixVars.length`: directly specializes
`Cslib.BitString.card_filter_expect_add_le_le` using component size `≤ v` and total variable
multiplicity `≤ 2 * d_max` in `M`. -/
private theorem card_filter_bad_fix_le {n v dMax L : ℕ} (M : MacroTree n)
    (hMsz : ∀ G ∈ M.leaves, G.leafSize ≤ v)
    (fixVars : List ℕ) (hfix_lt : ∀ u ∈ fixVars, u < n)
    (hdeg : ∀ j : Fin fixVars.length,
      (M.leaves.map (DMFormula.occ ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩)).sum ≤
        2 * dMax)
    (hsum_deg : ∑ j : Fin fixVars.length,
      (M.leaves.map (DMFormula.occ ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩)).sum ≤
        2 * L)
    {t : ℝ} (ht : 0 ≤ t) :
    let score : BitString fixVars.length → ℝ := fun z =>
      ((M.leaves.map fun G =>
        Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)).sum : ℝ)
    (#{z : BitString fixVars.length | (𝔼 y, score y) + t ≤ score z} : ℝ) ≤
      2 ^ fixVars.length *
        Real.exp (-(2 * t ^ 2 / ((v : ℝ) ^ 2 * (4 * (dMax : ℝ) * (L : ℝ))))) := by
  intro score
  let cnt (j : Fin fixVars.length) : ℕ :=
    (M.leaves.map (DMFormula.occ ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩)).sum
  let c : Fin fixVars.length → ℝ := fun j => (v : ℝ) * (cnt j : ℝ)
  have hbd :
      Probability.HasBoundedDifferences (α := fun _ : Fin fixVars.length => Bool) score c := by
    intro z j b
    let u : Fin n := ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩
    have hcomp_step (G : DMFormula n) (hGv : G.leafSize ≤ v) :
        |(Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars (update z j b)).fill) : ℝ) -
          (Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill) : ℝ)| ≤
          (v : ℝ) * (G.occ u : ℝ) := by
      by_cases h0 : G.occ u = 0
      · have hfeq : G.eval ∘ (partialOfFixList n fixVars (update z j b)).fill =
            G.eval ∘ (partialOfFixList n fixVars z).fill := funext fun x =>
          dependsOn_nnf_of_occ_zero (S := ({u}ᶜ : Finset (Fin n)))
            (fun i hi => (show i = u by simpa using hi) ▸ h0)
            (fun i hi => by
              simp only [PartialAssignment.fill, partialOfFixList_update_ne z j b
                (fun h => (Finset.mem_compl.1 hi) (Finset.mem_singleton.2 (Fin.ext h)))])
        simp [hfeq, h0]
      · have hle (w : BitString fixVars.length) :
            (Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars w).fill) : ℝ) ≤ v := by
          exact_mod_cast ((formulaSize_comp_fill_le_simplifyRestrict (fun _ => rfl) _).trans
            (leafSize_simplifyRestrict_le _ G)).trans hGv
        have h1 : (1 : ℝ) ≤ G.occ u := by exact_mod_cast Nat.pos_of_ne_zero h0
        rw [abs_le]
        constructor <;> nlinarith [hle (update z j b), hle z, Nat.cast_nonneg (α := ℝ) v,
          Nat.cast_nonneg (α := ℝ)
            (Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)),
          Nat.cast_nonneg (α := ℝ)
            (Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars (update z j b)).fill))]
    have hsum_fin (g : DMFormula n → ℕ) :
        ((M.leaves.map g).sum : ℝ) = ∑ k : Fin M.leaves.length, (g M.leaves[k.val] : ℝ) := by
      rw [Nat.cast_list_sum, List.map_map, ← List.sum_ofFn]
      exact congrArg List.sum <| List.ext_getElem (by simp) fun i h₁ h₂ => by simp
    dsimp only [score, c, cnt]
    rw [hsum_fin, hsum_fin, hsum_fin, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun k _ => hcomp_step M.leaves[k.val] (hMsz _ (List.getElem_mem k.isLt))
  have hsum_c : ∑ j : Fin fixVars.length, c j ^ 2 ≤
      (v : ℝ) ^ 2 * (4 * (dMax : ℝ) * (L : ℝ)) := by
    calc ∑ j : Fin fixVars.length, c j ^ 2
        ≤ ∑ j : Fin fixVars.length, (v : ℝ) ^ 2 * (2 * (dMax : ℝ)) * (cnt j : ℝ) :=
          Finset.sum_le_sum fun j _ => by
            have hd : (cnt j : ℝ) ≤ 2 * (dMax : ℝ) := by exact_mod_cast hdeg j
            dsimp only [c]
            calc ((v : ℝ) * (cnt j : ℝ)) ^ 2 = (v : ℝ) ^ 2 * (cnt j : ℝ) * (cnt j : ℝ) := by ring
              _ ≤ (v : ℝ) ^ 2 * (2 * (dMax : ℝ)) * (cnt j : ℝ) := by gcongr
      _ = (v : ℝ) ^ 2 * (2 * (dMax : ℝ)) * ∑ j : Fin fixVars.length, (cnt j : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (v : ℝ) ^ 2 * (2 * (dMax : ℝ)) * (2 * (L : ℝ)) := by
          gcongr; exact_mod_cast hsum_deg
      _ = (v : ℝ) ^ 2 * (4 * (dMax : ℝ) * (L : ℝ)) := by ring
  by_cases h0 : ∑ j : Fin fixVars.length, c j ^ 2 = 0
  · by_cases ht0 : t = 0
    · rw [ht0]
      simp only [sq, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
        (Nat.cast_le (α := ℝ).2 (Finset.card_le_univ
          (Finset.univ.filter fun z : BitString fixVars.length => (𝔼 y, score y) + 0 ≤ score z)))
    · have hc0 : ∀ j : Fin fixVars.length, c j = 0 := fun j =>
        sq_eq_zero_iff.1 <| (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (c i))).1
          h0 j (Finset.mem_univ j)
      have hempty : Finset.univ.filter (fun z : BitString fixVars.length =>
          (𝔼 y, score y) + t ≤ score z) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun z _ => by
          rw [Finset.expect_congr rfl fun y _ => hbd.eq_of_zero hc0 y z,
            Finset.expect_const Finset.univ_nonempty]
          linarith [lt_of_le_of_ne ht (Ne.symm ht0)]
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  · have hpos : 0 < ∑ j : Fin fixVars.length, c j ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
    have hmc := Cslib.BitString.card_filter_expect_add_le_le hbd hpos ht
    rw [Fintype.card_fin] at hmc
    exact hmc.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (by positivity) hpos hsum_c)))
      (by positivity))

private def partialOfTern (n : ℕ) (us t : List ℕ) : PartialAssignment (Fin n) :=
  fun i =>
    if i.val ∈ us then
      match t.getD (us.idxOf i.val) 0 with
      | 1 => some false
      | 2 => some true
      | _ => none
    else none

private theorem find?_ternToPartial {n : ℕ} {us t : List ℕ} (hnd : us.Nodup)
    (ht : t.length = us.length) (i : Fin n) :
    ((ternToPartial us t).find? fun p => decide (p.1 = i.val)).map Prod.snd =
      partialOfTern n us t i := by
  induction us generalizing t with
  | nil => cases t with | nil => simp [ternToPartial, partialOfTern] | cons _ _ => simp at ht
  | cons u us' ih =>
    cases t with
    | nil => simp at ht
    | cons c t' =>
      rw [List.nodup_cons] at hnd
      have ht' : t'.length = us'.length := by simpa using ht
      by_cases hiu : u = i.val
      · subst hiu
        simp only [ternToPartial, List.zip_cons_cons, List.flatMap_cons, partialOfTern,
          List.mem_cons, true_or, ↓reduceIte, List.idxOf_cons_self, List.getD_cons_zero]
        by_cases hc1 : c = 1
        · subst hc1; simp
        · by_cases hc2 : c = 2
          · subst hc2; simp
          · have hnone : (ternToPartial us' t').find? (fun p => decide (p.1 = i.val)) = none :=
              List.find?_eq_none.2 fun p hp => by
                obtain ⟨q, hq, hqp⟩ := List.mem_flatMap.1 hp
                split_ifs at hqp <;> simp only [List.mem_singleton, List.not_mem_nil] at hqp <;>
                  subst hqp <;>
                  simp [show q.1 ≠ i.val from fun h => hnd.1 (h ▸ (List.of_mem_zip hq).1)]
            unfold ternToPartial at hnone
            rw [ite_eq_right hc1, ite_eq_right hc2, List.nil_append, hnone, Option.map_none]
            rcases c with _ | _ | _ | _ <;> simp_all
      · have hpart : partialOfTern n (u :: us') (c :: t') i = partialOfTern n us' t' i := by
          unfold partialOfTern
          simp only [List.mem_cons, Ne.symm hiu, false_or, List.idxOf_cons_ne _ hiu,
            List.getD_cons_succ]
        rw [hpart, ← ih hnd.2 ht']
        simp only [ternToPartial, List.zip_cons_cons, List.flatMap_cons]
        split_ifs <;> simp [decide_eq_false hiu]

private def optOfTernCode : ℕ → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none

private def codeOfOpt : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

private theorem optOfTernCode_codeOfOpt (o : Option Bool) : optOfTernCode (codeOfOpt o) = o := by
  cases o with | none => rfl | some b => cases b <;> rfl

private theorem codeOfOpt_optOfTernCode {c : ℕ} (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    codeOfOpt (optOfTernCode c) = c := by
  rcases hc with rfl | rfl | rfl <;> rfl

private theorem sum_ternEnum_eq_sum_pi {r : ℕ} (f : List ℕ → ℝ) :
    ∑ t ∈ (ternEnum r).toFinset, f t =
      ∑ q : Fin r → Option Bool, f (List.ofFn (codeOfOpt ∘ q)) := by
  symm
  refine Finset.sum_bij (fun q _ => List.ofFn (codeOfOpt ∘ q)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q _
    rw [List.mem_toFinset, mem_ternEnum_iff]
    refine ⟨by simp, fun c hc => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
    cases hq : q j with
    | none => simp [codeOfOpt, hq]
    | some b => cases b <;> simp [codeOfOpt, hq]
  · intro q₁ _ q₂ _ heq
    funext j
    have hj := congrArg (fun l : List ℕ => l[j.val]?) heq
    simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Function.comp_apply,
      Option.some.injEq] at hj
    rw [← optOfTernCode_codeOfOpt (q₁ j), ← optOfTernCode_codeOfOpt (q₂ j), hj]
  · intro t ht
    obtain ⟨hlen, hc⟩ := mem_ternEnum_iff.1 (List.mem_toFinset.1 ht)
    refine ⟨fun j => optOfTernCode (t[j.val]'(by omega)), Finset.mem_univ _,
      List.ext_getElem (by simp [hlen]) fun j _ hj₂ => by
        simp only [List.getElem_ofFn, Function.comp_apply]
        exact codeOfOpt_optOfTernCode (hc _ (List.getElem_mem hj₂))⟩

private theorem ternWeight_ofFn_div {a : ℕ} (us : List ℕ) (dec : List (ℕ × Bool))
    (q : Fin us.length → Option Bool) :
    (ternWeight a us dec (List.ofFn (codeOfOpt ∘ q)) : ℝ) / (2 ^ ((a + 1) * us.length) : ℝ) =
      ∏ j : Fin us.length, (coordWeight a dec us[j.val] (codeOfOpt (q j)) : ℝ) /
        (2 ^ (a + 1) : ℝ) := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  congr 1; norm_cast; unfold ternWeight
  have hzip : (us.zip (List.ofFn (codeOfOpt ∘ q))).map (fun p => coordWeight a dec p.1 p.2) =
      List.ofFn fun j : Fin us.length => coordWeight a dec us[j.val] (codeOfOpt (q j)) :=
    List.ext_getElem (by simp) fun j _ _ => by simp [List.getElem_zip]
  rw [hzip, List.prod_ofFn]

private theorem partialOfTern_ofFn {n : ℕ} {us : List ℕ}
    (q : Fin us.length → Option Bool) (i : Fin n) :
    partialOfTern n us (List.ofFn (codeOfOpt ∘ q)) i =
      if h : i.val ∈ us then q ⟨us.idxOf i.val, List.idxOf_lt_length_of_mem h⟩ else none := by
  unfold partialOfTern
  split_ifs with h
  · have hidx := List.idxOf_lt_length_of_mem h
    have hget : (List.ofFn (codeOfOpt ∘ q)).getD (us.idxOf i.val) 0 =
        codeOfOpt (q ⟨us.idxOf i.val, hidx⟩) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx]
      rfl
    rw [hget]
    cases q ⟨us.idxOf i.val, hidx⟩ with | none => rfl | some b => cases b <;> rfl
  · rfl

private theorem coordWeight_nil_div {a : ℕ} (u : ℕ) (o : Option Bool) :
    (coordWeight a [] u (codeOfOpt o) : ℝ) / (2 ^ (a + 1) : ℝ) =
      rpCoordWeight (1 / (2 ^ a : ℝ)) o := by
  have h2a_ge1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  cases o with
  | none =>
    simp only [codeOfOpt, coordWeight, List.find?_nil, ↓reduceIte, rpCoordWeight, pow_succ]
    push_cast; field_simp
  | some b =>
    cases b <;>
      simp only [codeOfOpt, coordWeight, List.find?_nil, one_ne_zero, OfNat.ofNat_ne_zero,
        ↓reduceIte, rpCoordWeight, Nat.cast_sub h2a_ge1, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, pow_succ] <;> field_simp

/-- Shared ternary-sum expansion of `compExpScaled`: evaluates every code in `ternEnum us.length`
via `canonWithTable_spec` and lifts the `List.sum` into `Finset.sum` over
`Fin us.length → Option Bool`. -/
private theorem compExpScaled_eq_sum_pi {n v cap a : ℕ}
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap) (dec : List (ℕ × Bool))
    (G : DMFormula n) (hGv : G.leafSize ≤ v) :
    let us := varsOfNnfToks (nnfToTokens G)
    (compExpScaled v (buildMinNnfTable v cap) a dec (nnfToTokens G) : ℝ) =
      (2 ^ ((a + 1) * v) : ℝ) *
        ∑ q : Fin us.length → Option Bool,
          (∏ j : Fin us.length, (coordWeight a dec us[j.val] (codeOfOpt (q j)) : ℝ) /
            (2 ^ (a + 1) : ℝ)) *
          (Boolean.formulaSize
            (G.eval ∘ (partialOfTern n us (List.ofFn (codeOfOpt ∘ q))).fill) : ℝ) := by
  intro us
  have hus_le : us.length ≤ v :=
    ((length_varsOfNnfToks_le (nnfToTokens G)).trans_eq (leafCountToks_nnfToTokens G)).trans hGv
  have hcanon_eq : ∀ t ∈ ternEnum us.length,
      canonLeafSize v (buildMinNnfTable v cap)
        (restrictNnfToks (ternToPartial us t) (nnfToTokens G)) =
        Boolean.formulaSize (G.eval ∘ (partialOfTern n us t).fill) := fun t ht => by
    obtain ⟨htlen, _⟩ := mem_ternEnum_iff.1 ht
    rw [restrictNnfToks_eq (partialOfTern n us t) (ternToPartial us t)
      (find?_ternToPartial (nodup_varsOfNnfToks _) htlen) G]
    let Gr := nnfSimplify (nnfRestrict (partialOfTern n us t) G)
    have hGr_ev : Gr.eval = G.eval ∘ (partialOfTern n us t).fill := funext fun x =>
      (eval_nnfSimplify _ x).trans (eval_nnfRestrict _ G x)
    obtain ⟨_, _, hsz, _, _, _, _⟩ := canonWithTable_spec hcap Gr
      ((leafSize_nnfSimplify_le _).trans ((leafSize_nnfRestrict_le _ G).trans hGv))
    rw [hsz, hGr_ev]
  unfold compExpScaled; dsimp only
  rw [List.take_of_length_le hus_le]
  change ((2 ^ ((a + 1) * (v - us.length)) *
      ((ternEnum us.length).map fun t => ternWeight a us dec t *
        canonLeafSize v (buildMinNnfTable v cap)
          (restrictNnfToks (ternToPartial us t) (nnfToTokens G))).sum : ℕ) : ℝ) = _
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← List.sum_toFinset _ (nodup_ternEnum us.length), Nat.cast_sum,
    Finset.sum_congr rfl fun t ht => by rw [Nat.cast_mul, hcanon_eq t (List.mem_toFinset.1 ht)],
    sum_ternEnum_eq_sum_pi, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← ternWeight_ofFn_div, show (2 ^ ((a + 1) * v) : ℝ) =
    (2 ^ ((a + 1) * (v - us.length)) : ℝ) * (2 ^ ((a + 1) * us.length) : ℝ) by
      rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hus_le]]
  have hne : (2 ^ ((a + 1) * us.length) : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Start-of-scan identity for `compExpScaled`**: at `dec = []`,
`(compExpScaled v table a [] (nnfToTokens G) : ℝ)` equals
`2 ^ ((a + 1) * v) * 𝔼_{R_{2^{-a}}}[L(G ↾ ρ)]`. -/
private theorem compExpScaled_nil_eq_rpWeight {n v cap a : ℕ}
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap) (G : DMFormula n) (hGv : G.leafSize ≤ v) :
    (compExpScaled v (buildMinNnfTable v cap) a [] (nnfToTokens G) : ℝ) =
      (2 ^ ((a + 1) * v) : ℝ) *
        ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) := by
  let us : List ℕ := varsOfNnfToks (nnfToTokens G)
  have hus_nd : us.Nodup := nodup_varsOfNnfToks (nnfToTokens G)
  let emb : Fin us.length ↪ Fin n :=
    ⟨fun j => ⟨us[j.val], mem_varsOfNnfToks_of_nnfToTokens (List.getElem_mem j.isLt)⟩,
      fun _ _ h => List.nodup_iff_injective_getElem.1 hus_nd (congrArg Fin.val h)⟩
  have hS_dep : DependsOn G.eval (Finset.univ.map emb) := dependsOn_nnf_of_occ_zero fun i hi =>
    occ_eq_zero_of_not_mem_vars fun hmem => hi <| Finset.mem_map.2
      ⟨⟨us.idxOf i.val, List.idxOf_lt_length_of_mem hmem⟩, Finset.mem_univ _,
        Fin.ext (List.getElem_idxOf _)⟩
  have hproj (ρ : PartialAssignment (Fin n)) :
      G.eval ∘ ρ.fill = G.eval ∘ (partialOfTern n us (List.ofFn (codeOfOpt ∘ (ρ ∘ emb)))).fill :=
    funext fun x => hS_dep fun i hi => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      have hmem : (emb j).val ∈ us := List.getElem_mem j.isLt
      simp only [PartialAssignment.fill, partialOfTern_ofFn, hmem, ↓reduceDIte,
        Function.comp_apply, show (⟨us.idxOf (emb j).val, _⟩ : Fin us.length) = j from
          Fin.ext (hus_nd.idxOf_getElem j.val j.isLt)]
  rw [compExpScaled_eq_sum_pi (a := a) hcap [] G hGv]
  congr 1
  simp_rw [coordWeight_nil_div]
  rw [← sum_rpWeight_mul_comp_embedding (1 / (2 ^ a : ℝ)) emb fun q =>
    (Boolean.formulaSize (G.eval ∘ (partialOfTern n us (List.ofFn (codeOfOpt ∘ q))).fill) : ℝ)]
  exact Finset.sum_congr rfl fun ρ _ => by rw [hproj ρ]

/-- **End-of-scan identity for `compExpScaled`**: when every variable in `us` is decided in `dec`
(`rawJ = free`, `rawFix = fixed`),
`(compExpScaled v table a dec (nnfToTokens G) : ℝ) = 2 ^ ((a + 1) * v) * 𝔼_{z}[L(G ↾ z)]`. -/
private theorem compExpScaled_final_eq_expect {n v cap a : ℕ}
    (hcap : (2 * v + 5) ^ (2 * v + 1) ≤ cap)
    (dec : List (ℕ × Bool)) (vLight : List ℕ)
    (hdec : ∀ u ∈ vLight, ∃ b : Bool, dec.find? (fun p => decide (p.1 = u)) = some (u, b))
    (G : DMFormula n) (hGv : G.leafSize ≤ v)
    (hG_vars : ∀ u ∈ varsOfNnfToks (nnfToTokens G), u ∈ vLight) :
    let rawFix := vLight.filter fun u =>
      match dec.find? fun p => decide (p.1 = u) with | some (_, false) => true | _ => false
    (compExpScaled v (buildMinNnfTable v cap) a dec (nnfToTokens G) : ℝ) =
      (2 ^ ((a + 1) * v) : ℝ) *
        𝔼 z : BitString rawFix.length,
          (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix z).fill) : ℝ) := by
  classical
  intro rawFix
  let us : List ℕ := varsOfNnfToks (nnfToTokens G)
  have hus_nd : us.Nodup := nodup_varsOfNnfToks (nnfToTokens G)
  let Sfix : Finset (Fin us.length) := Finset.univ.filter fun j => us[j.val] ∈ rawFix
  let lift (y : {j // j ∈ Sfix} → Bool) : Fin us.length → Option Bool := fun j =>
    if h : j ∈ Sfix then some (y ⟨j, h⟩) else none
  have hlift_inj : Function.Injective lift := fun _ _ h => funext fun ⟨j, hj⟩ => by
    simpa [lift, hj] using congrFun h j
  have hdec_wt (j : Fin us.length) (o : Option Bool) :
      (coordWeight a dec us[j.val] (codeOfOpt o) : ℝ) / (2 ^ (a + 1) : ℝ) =
        if j ∈ Sfix then (if o.isSome then 1 / 2 else 0) else (if o = none then 1 else 0) := by
    obtain ⟨b, hb⟩ := hdec us[j.val] (hG_vars _ (List.getElem_mem j.isLt))
    have hj : j ∈ Sfix ↔ b = false := by
      simp only [Sfix, rawFix, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
        hG_vars _ (List.getElem_mem j.isLt), hb]
      cases b <;> simp
    cases b <;> cases o with
    | none => simp [coordWeight, hb, codeOfOpt, hj]
    | some c =>
      cases c <;> simp [coordWeight, hb, codeOfOpt, hj, pow_succ] <;> field_simp
  have hsum_lift (F : (Fin us.length → Option Bool) → ℝ) :
      ∑ q : Fin us.length → Option Bool,
          (∏ j : Fin us.length, (coordWeight a dec us[j.val] (codeOfOpt (q j)) : ℝ) /
            (2 ^ (a + 1) : ℝ)) * F q =
        𝔼 y : ({j // j ∈ Sfix} → Bool), F (lift y) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift)) fun q _ hq => ?_,
      Finset.sum_image fun _ _ _ _ h => hlift_inj h, Finset.expect_eq_sum_div_card, Finset.sum_div]
    · refine Finset.sum_congr rfl fun y _ => ?_
      have hprod : ∏ j : Fin us.length,
          (coordWeight a dec us[j.val] (codeOfOpt (lift y j)) : ℝ) / (2 ^ (a + 1) : ℝ) =
          (1 / 2 : ℝ) ^ #Sfix := by
        simp_rw [hdec_wt]
        calc ∏ j : Fin us.length,
              (if j ∈ Sfix then (if (lift y j).isSome then (1 / 2 : ℝ) else 0)
               else (if lift y j = none then 1 else 0))
            = ∏ j : Fin us.length, if j ∈ Sfix then (1 / 2 : ℝ) else 1 :=
              Finset.prod_congr rfl fun j _ => by by_cases hj : j ∈ Sfix <;> simp [lift, hj]
          _ = (1 / 2 : ℝ) ^ #Sfix := by
              rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
      rw [hprod, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      simp [div_eq_inv_mul]
    · by_contra hne
      have hall : ∀ j : Fin us.length, (j ∈ Sfix → (q j).isSome) ∧ (j ∉ Sfix → q j = none) := by
        intro j
        have hne_j :
            (coordWeight a dec us[j.val] (codeOfOpt (q j)) : ℝ) / (2 ^ (a + 1) : ℝ) ≠ 0 :=
          fun hz => hne (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) hz) _)
        rw [hdec_wt] at hne_j
        by_cases hj : j ∈ Sfix <;> simp_all [Option.isSome_iff_ne_none]
      exact hq <| Finset.mem_image.2 ⟨fun ⟨j, hj⟩ => (q j).get ((hall j).1 hj),
        Finset.mem_univ _,
        funext fun j => by by_cases hj : j ∈ Sfix <;> simp [lift, hj, (hall j).2]⟩
  let emb : {j // j ∈ Sfix} ↪ Fin rawFix.length :=
    ⟨fun ⟨j, hj⟩ =>
        ⟨rawFix.idxOf us[j.val], List.idxOf_lt_length_of_mem (by simpa [Sfix] using hj)⟩,
      fun ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h => Subtype.ext <| List.nodup_iff_injective_getElem.1 hus_nd <| by
        have h1 := List.idxOf_lt_length_of_mem (by simpa [Sfix] using hj₁ : us[j₁.val] ∈ rawFix)
        have h2 := List.idxOf_lt_length_of_mem (by simpa [Sfix] using hj₂ : us[j₂.val] ∈ rawFix)
        have hval : rawFix.idxOf us[j₁.val] = rawFix.idxOf us[j₂.val] := congrArg Fin.val h
        dsimp only
        rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]
        simp only [hval]⟩
  rw [compExpScaled_eq_sum_pi hcap dec G hGv, hsum_lift, ← Fintype.expect_comp_embedding emb]
  refine congrArg _ <| Finset.expect_congr rfl fun z _ =>
    congrArg (Nat.cast ∘ Boolean.formulaSize) <|
    funext fun x => dependsOn_nnf_of_occ_zero
      (S := Finset.univ.filter fun i : Fin n => i.val ∈ us)
      (fun i hi => occ_eq_zero_of_not_mem_vars (by simpa [us] using hi))
      fun i hi => by
        have hmem : i.val ∈ varsOfNnfToks (nnfToTokens G) := by simpa [us] using hi
        simp only [PartialAssignment.fill, partialOfTern_ofFn, hmem, ↓reduceDIte, lift,
          partialOfFixList, Sfix, Finset.mem_filter, Finset.mem_univ, true_and, us,
          List.getElem_idxOf, emb, Function.comp_apply]
        split_ifs
        · congr 3
          apply Fin.ext
          change rawFix.idxOf (us[us.idxOf i.val]'(List.idxOf_lt_length_of_mem hmem)) =
            rawFix.idxOf i.val
          rw [List.getElem_idxOf]
        · rfl

private theorem binomTailScaled_init_le_exp {a n' mLo : ℕ} (hn' : 1 ≤ n')
    (hmLo : mLo ≤ n' / (2 * 2 ^ a)) :
    (binomTailScaled a n' 0 n' mLo : ℝ) ≤
      (2 ^ (a * n') : ℝ) * Real.exp (-((n' : ℝ) / (2 * ((2 ^ a : ℕ) : ℝ) ^ 2))) := by
  classical
  unfold binomTailScaled
  simp only [Nat.sub_self, Nat.mul_zero, pow_zero, one_mul, Nat.sub_zero, sum_take_binomRow_eq]
  set p : ℝ := 1 / (2 ^ a : ℝ)
  have h2a_ge1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast h2a_ge1)
  have h1mp : 1 - p = ((2 ^ a - 1 : ℕ) : ℝ) / (2 ^ a : ℝ) := by
    rw [Nat.cast_sub h2a_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    dsimp only [p]; field_simp
  have hhoef := Cslib.sum_filter_le_mul_sub_choose_mul_pow_le n' (by omega)
    (by positivity : 0 ≤ p) hp1 (by positivity : (0 : ℝ) ≤ (n' : ℝ) * p / 2)
  have hsub : ∑ i ∈ Finset.range mLo, (n'.choose i : ℝ) * p ^ i * (1 - p) ^ (n' - i) ≤
      ∑ i ∈ (Finset.range (n' + 1)).filter
        (fun i : ℕ => (n' : ℝ) * p / 2 ≤ (n' : ℝ) * p - (i : ℝ)),
        (n'.choose i : ℝ) * p ^ i * (1 - p) ^ (n' - i) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
      (fun _ _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
        (pow_nonneg (by linarith) _))
    have him : i < mLo := Finset.mem_range.1 hi
    have hmLo_le : mLo ≤ n' := hmLo.trans (Nat.div_le_self _ _)
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    have hm_r : (mLo : ℝ) ≤ (n' : ℝ) * p / 2 := by
      have : (mLo : ℝ) * (2 * (2 ^ a : ℝ)) ≤ n' := by
        exact_mod_cast (Nat.mul_le_mul_right _ hmLo).trans (Nat.div_mul_le_self n' _)
      dsimp only [p]; field_simp at this ⊢; linarith
    cast_linarith [him.le, hm_r]
  have hscale : ((∑ i ∈ Finset.range mLo, n'.choose i * (2 ^ a - 1) ^ (n' - i) : ℕ) : ℝ) =
      (2 ^ (a * n') : ℝ) * ∑ i ∈ Finset.range mLo,
        (n'.choose i : ℝ) * p ^ i * (1 - p) ^ (n' - i) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n' := (Finset.mem_range.1 hi).le.trans (hmLo.trans (Nat.div_le_self _ _))
    rw [h1mp, show (2 ^ (a * n') : ℝ) = (2 ^ a : ℝ) ^ i * (2 ^ a : ℝ) ^ (n' - i) by
      rw [← pow_add, Nat.add_sub_of_le hi_le, ← pow_mul]]
    dsimp only [p]
    rw [one_div, inv_pow, div_pow, Nat.cast_mul, Nat.cast_pow]
    field_simp
  rw [hscale]
  rw [show -2 * ((n' : ℝ) * p / 2) ^ 2 / (n' : ℝ) = -((n' : ℝ) / (2 * ((2 ^ a : ℕ) : ℝ) ^ 2)) by
    have : (n' : ℝ) ≠ 0 := by positivity
    dsimp only [p]; push_cast; field_simp] at hhoef
  exact mul_le_mul_of_nonneg_left (hsub.trans hhoef) (by positivity)

/-- Trimming `rawJ` down to `J = rawJ.take mLo` only expands the fixed-variable list from
`rawFix` to `fixVars`, which can only decrease the expected `formulaSize` over the fixed
assignment. -/
private theorem expect_formulaSize_mono_fixList {n : ℕ} (G : DMFormula n)
    {rawFix fixVars : List ℕ} (hraw_nd : rawFix.Nodup) (hsub : ∀ u ∈ rawFix, u ∈ fixVars) :
    𝔼 z : BitString fixVars.length,
        (Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill) : ℝ) ≤
      𝔼 w : BitString rawFix.length,
        (Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix w).fill) : ℝ) := by
  let emb : Fin rawFix.length ↪ Fin fixVars.length :=
    ⟨fun r =>
        ⟨fixVars.idxOf rawFix[r.val],
         List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem r.isLt))⟩,
      fun r₁ r₂ h => List.nodup_iff_injective_getElem.1 hraw_nd <| by
        have h1 := hsub _ (List.getElem_mem r₁.isLt)
        have h2 := hsub _ (List.getElem_mem r₂.isLt)
        have hval : fixVars.idxOf rawFix[r₁.val] = fixVars.idxOf rawFix[r₂.val] :=
          congrArg Fin.val h
        calc rawFix[r₁.val] =
              fixVars[fixVars.idxOf rawFix[r₁.val]]'(List.idxOf_lt_length_of_mem h1) :=
              (List.getElem_idxOf _).symm
          _ = fixVars[fixVars.idxOf rawFix[r₂.val]]'(List.idxOf_lt_length_of_mem h2) := by
              simp only [hval]
          _ = rawFix[r₂.val] := List.getElem_idxOf _⟩
  rw [← Fintype.expect_comp_embedding emb]
  refine Finset.expect_le_expect fun z _ => ?_
  exact_mod_cast (by
    have hext : (partialOfFixList n fixVars z).Extends (partialOfFixList n rawFix (z ∘ emb)) := by
      intro i b hi
      unfold partialOfFixList at hi ⊢
      by_cases hraw : i.val ∈ rawFix
      · simp only [hraw, ↓reduceDIte, Option.some.injEq, Function.comp_apply] at hi
        rw [dite_eq_left (hsub i.val hraw), Option.some.injEq, ← hi]
        congr 1
        apply Fin.ext
        change fixVars.idxOf i.val =
          fixVars.idxOf (rawFix[rawFix.idxOf i.val]'(List.idxOf_lt_length_of_mem hraw))
        rw [List.getElem_idxOf]
      · simp only [hraw, ↓reduceDIte, reduceCtorEq] at hi
    rw [show G.eval ∘ (partialOfFixList n fixVars z).fill =
        (G.eval ∘ (partialOfFixList n rawFix (z ∘ emb)).fill) ∘ (partialOfFixList n fixVars z).fill
        from funext fun x => congrArg G.eval
          (PartialAssignment.agrees_iff_fill_eq.1 fun i b hi =>
            PartialAssignment.fill_of_eq_some (hext i b hi) x).symm]
    exact formulaSize_comp_fill_le _ _ :
      Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill) ≤
        Boolean.formulaSize (G.eval ∘ (partialOfFixList n rawFix (z ∘ emb)).fill))

private theorem take_filter_partition {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (p : α → Bool) {m : ℕ} (hm : m ≤ (l.filter p).length) :
    let J := (l.filter p).take m
    let K := l.filter fun u => !J.contains u
    J.length = m ∧ K.length = l.length - m ∧ J.Nodup ∧ K.Nodup ∧
    (∀ u, u ∈ J → u ∉ K) ∧ (∀ u, u ∈ J ∨ u ∈ K ↔ u ∈ l) := by
  intro J K
  have hJ_len : J.length = m := List.length_take.trans (Nat.min_eq_left hm)
  have hJ_nd : J.Nodup := (List.take_sublist m _).nodup (hnd.filter _)
  have hJ_sub : ∀ u ∈ J, u ∈ l := fun u hu => (List.mem_filter.1 (List.mem_of_mem_take hu)).1
  have hK_len : K.length = l.length - m := by
    have := List.length_eq_length_filter_add (fun u => J.contains u) (l := l)
    have hfilt : (l.filter fun u => J.contains u).length = J.length := by
      rw [← List.toFinset_card_of_nodup (hnd.filter _), ← List.toFinset_card_of_nodup hJ_nd]
      exact congrArg Finset.card <| Finset.ext fun u => by
        simpa [List.contains_eq_mem] using and_iff_right_of_imp (hJ_sub u)
    dsimp only [K]
    omega
  refine ⟨hJ_len, hK_len, hJ_nd, hnd.filter _,
    fun u hu hK => absurd hu (by simpa [List.contains_eq_mem] using (List.mem_filter.1 hK).2),
    fun u => ⟨fun h => h.elim (hJ_sub u) (fun hf => (List.mem_filter.1 hf).1), fun hl =>
      if hJ : u ∈ J then Or.inl hJ else Or.inr <|
        List.mem_filter.2 ⟨hl, by simp [List.contains_eq_mem, hJ]⟩⟩⟩

/-- **Master deterministic free-set + McDiarmid round theorem (`chooseFreeSet_spec`)**:
for any `k ≥ 1`, sufficiently large canonicalizer table cap, duplicate-free light-variable list
`vLight`, and formula `H` whose expected post-restriction macro-tree leaf-size sum satisfies
`2 * ∑_{G ∈ M.leaves} 𝔼_{R_{2^{-a}}}[L(G ↾ ρ)] < B_X` and whose binomial lower-tail bound is
at most `1 / 4`, `chooseFreeSet` deterministically partitions `vLight` into `J` (size `mLo`) and
`fixVars` (size `vLight.length - mLo`) with McDiarmid concentration for the post-restriction
leaf-size sum over `BitString fixVars.length`.

Boundary note: if `dMax = 0` or `L_cur = 0`, then `H` has no occurring light variables, so the bad
set is empty and the right-hand side evaluates to `2 ^ fixVars.length * exp 0 = 2 ^ fixVars.length`
via `ℝ` division by `0`. -/
theorem chooseFreeSet_spec {n k cap a dMax L_cur B_X mLo : ℕ}
    (hk : 1 ≤ k) (hcap : (2 * (2 * k) + 5) ^ (2 * (2 * k) + 1) ≤ cap)
    (vLight : List ℕ) (hv_nd : vLight.Nodup) (hv_lt : ∀ u ∈ vLight, u < n)
    (hmLo : mLo ≤ vLight.length / (2 * 2 ^ a))
    (H : DMFormula n) (hHL : H.leafSize ≤ L_cur)
    (hH_vars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vLight)
    (hH_deg : ∀ j : Fin vLight.length,
      H.occ ⟨vLight[j.val], hv_lt _ (List.getElem_mem j.isLt)⟩ ≤ dMax)
    (hexp_lt :
      2 * ((nnfDecomp k H).leaves.map fun G =>
          ∑ ρ : PartialAssignment (Fin n),
            rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ)).sum <
        (B_X : ℝ))
    (hbinom_le : Real.exp (-((vLight.length : ℝ) / (2 * ((2 ^ a : ℕ) : ℝ) ^ 2))) ≤ 1 / 4) :
    let M := nnfDecomp k H
    let table := buildMinNnfTable (2 * k) cap
    let res := chooseFreeSet (2 * k) table a B_X mLo vLight (macroLeafComps (macroTreeToTokens M))
    let J := res.1
    let fixVars := res.2
    J.length = mLo ∧
    fixVars.length = vLight.length - mLo ∧
    J.Nodup ∧ fixVars.Nodup ∧
    (∀ u, u ∈ J → u ∉ fixVars) ∧
    (∀ u, u ∈ J ∨ u ∈ fixVars ↔ u ∈ vLight) ∧
    (∀ L_next : ℕ, B_X ≤ L_next →
      (#{z : BitString fixVars.length |
        L_next < (M.leaves.map fun G =>
          Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)).sum} : ℝ) ≤
      2 ^ fixVars.length *
        Real.exp (-(2 * ((L_next : ℝ) - (B_X : ℝ)) ^ 2 /
          ((2 * k : ℝ) ^ 2 * (4 * (dMax : ℝ) * (L_cur : ℝ)))))) := by
  classical
  intro M table res J fixVars
  have hn'_pos : 1 ≤ vLight.length := Nat.pos_of_ne_zero fun h0 => by norm_num [h0] at hbinom_le
  obtain ⟨hMsz, _, _, hMvar⟩ := nnfDecomp_spec hk H
  have hM_vars (G : DMFormula n) (hG : G ∈ M.leaves) (u : ℕ)
      (hu : u ∈ varsOfNnfToks (nnfToTokens G)) : u ∈ vLight := by
    have hult := mem_varsOfNnfToks_of_nnfToTokens hu
    have := (occ_pos_of_mem_varsOfNnfToks hult G hu).trans_le
      ((List.le_sum_of_mem (List.mem_map.2 ⟨G, hG, rfl⟩)).trans (hMvar ⟨u, hult⟩))
    exact hH_vars ⟨u, hult⟩ (by omega)
  set comps := macroLeafComps (macroTreeToTokens M)
  have htot_eq (dec : List (ℕ × Bool)) (f : DMFormula n → ℝ)
      (hf : ∀ G ∈ M.leaves, (compExpScaled (2 * k) table a dec (nnfToTokens G) : ℝ) =
        (2 ^ ((a + 1) * (2 * k)) : ℝ) * f G) :
      (totalExpScaled (2 * k) table a dec comps : ℝ) =
        (2 ^ ((a + 1) * (2 * k)) : ℝ) * (M.leaves.map f).sum := by
    rw [totalExpScaled, show comps = M.leaves.map nnfToTokens from macroLeafComps_toTokens M,
      List.map_map, Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left hf)
  have hpot_init_lt : condPot (2 * k) table a vLight.length B_X mLo comps [] 0 vLight.length <
      B_X * 2 ^ ((a + 1) * (2 * k)) * 2 ^ (a * vLight.length) := by
    rw [← Nat.cast_lt (α := ℝ)]
    simp only [condPot, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [htot_eq [] _ fun G hG => compExpScaled_nil_eq_rpWeight hcap G (hMsz G hG)]
    have hbin := (binomTailScaled_init_le_exp hn'_pos hmLo).trans
      (mul_le_mul_of_nonneg_left hbinom_le (by positivity))
    nlinarith [show (0 : ℝ) < (2 ^ ((a + 1) * (2 * k)) : ℝ) * 2 ^ (a * vLight.length) by positivity,
      mul_le_mul_of_nonneg_left hbin (by positivity : (0 : ℝ) ≤ 2 * B_X * 2 ^ ((a + 1) * (2 * k)))]
  set foldRes := vLight.foldl (chooseFreeStep (2 * k) table a vLight.length B_X mLo comps)
    ⟨[], 0, vLight.length⟩
  obtain ⟨_, hcnt_eq, _, hdec_all, hpot_le⟩ := chooseFreeStep_pot_le (v := 2 * k)
    (n' := vLight.length) (B_X := B_X) (mLo := mLo) table comps vLight ⟨[], 0, vLight.length⟩
    hv_nd rfl le_rfl (fun _ _ _ h => by simp at h)
  have hpot_final_lt := lt_of_le_of_lt hpot_le hpot_init_lt
  let pFree (u : ℕ) : Bool :=
    match foldRes.dec.find? fun p => decide (p.1 = u) with | some (_, true) => true | _ => false
  set rawFix := vLight.filter fun u =>
    match foldRes.dec.find? fun p => decide (p.1 = u) with | some (_, false) => true | _ => false
  have hrawJ_len : mLo ≤ (vLight.filter pFree).length := by
    by_contra hlt
    have hcnt : foldRes.freeCount = (vLight.filter pFree).length := by simpa [pFree] using hcnt_eq
    have htail : binomTailScaled a vLight.length foldRes.freeCount 0 mLo =
        2 ^ (a * vLight.length) := by
      cases hsub : mLo - foldRes.freeCount with
      | zero => omega
      | succ _ => simp [binomTailScaled, binomRow, hsub]
    unfold condPot at hpot_final_lt
    rw [htail] at hpot_final_lt
    nlinarith
  obtain ⟨hJ_len, hfix_len, hJ_nd, hfix_nd, hJ_disj, hJ_or_fix⟩ :=
    take_filter_partition hv_nd pFree hrawJ_len
  have hrawFix_sub (u : ℕ) (hu : u ∈ rawFix) : u ∈ fixVars := by
    obtain ⟨hv, hdecF⟩ := List.mem_filter.1 hu
    refine ((hJ_or_fix u).2 hv).resolve_left fun hJ => ?_
    obtain ⟨b, hb⟩ := hdec_all u hv
    have hdecT := (List.mem_filter.1 (List.mem_of_mem_take hJ)).2
    cases b <;> simp [pFree, show foldRes.dec.find? _ = _ from hb] at hdecT hdecF
  have hexpect_list (f : DMFormula n → BitString fixVars.length → ℕ) (Gs : List (DMFormula n)) :
      (𝔼 z, ((Gs.map fun G => f G z).sum : ℝ)) = (Gs.map fun G => 𝔼 z, (f G z : ℝ)).sum :=
    Gs.rec (by simp [Finset.expect_const_zero]) fun _ _ ih => by
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Finset.expect_add_distrib, ih]
  have hexp_final_lt : 𝔼 z : BitString fixVars.length, ((M.leaves.map fun G =>
      Boolean.formulaSize (G.eval ∘ (partialOfFixList n fixVars z).fill)).sum : ℝ) < B_X := by
    have hW_lt : (totalExpScaled (2 * k) table a foldRes.dec comps : ℝ) <
        B_X * 2 ^ ((a + 1) * (2 * k)) := by
      exact_mod_cast Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_right_lt hpot_final_lt)
    rw [htot_eq foldRes.dec _ fun G hG => compExpScaled_final_eq_expect hcap foldRes.dec vLight
      hdec_all G (hMsz G hG) (hM_vars G hG)] at hW_lt
    rw [hexpect_list (fun G z => Boolean.formulaSize (G.eval ∘
      (partialOfFixList n fixVars z).fill)) M.leaves]
    have hmono := List.sum_le_sum fun G (_ : G ∈ M.leaves) =>
      expect_formulaSize_mono_fixList G (hv_nd.filter _) hrawFix_sub
    nlinarith [show (0 : ℝ) < 2 ^ ((a + 1) * (2 * k)) by positivity]
  refine ⟨hJ_len, hfix_len, hJ_nd, hfix_nd, hJ_disj, hJ_or_fix, fun L_next hLnext => ?_⟩
  have hfix_sub : ∀ u ∈ fixVars, u ∈ vLight := fun u hu => (List.mem_filter.1 hu).1
  have hfix_lt : ∀ u ∈ fixVars, u < n := fun u hu => hv_lt u (hfix_sub u hu)
  let emb : Fin fixVars.length ↪ Fin n :=
    ⟨fun j => ⟨fixVars[j.val], hfix_lt _ (List.getElem_mem j.isLt)⟩, fun _ _ h =>
      List.nodup_iff_injective_getElem.1 hfix_nd (congrArg Fin.val h)⟩
  have hdeg_fix (j : Fin fixVars.length) :
      (M.leaves.map (DMFormula.occ (emb j))).sum ≤ 2 * dMax := by
    have hidx := List.idxOf_lt_length_of_mem (hfix_sub _ (List.getElem_mem j.isLt))
    refine (hMvar _).trans (Nat.mul_le_mul_left 2 ?_)
    convert hH_deg ⟨vLight.idxOf fixVars[j.val], hidx⟩ using 2
    exact Fin.ext (List.getElem_idxOf hidx).symm
  have hsum_deg_fix : ∑ j : Fin fixVars.length,
      (M.leaves.map (DMFormula.occ (emb j))).sum ≤ 2 * L_cur :=
    calc _ ≤ 2 * ∑ j : Fin fixVars.length, H.occ (emb j) :=
          (Finset.mul_sum Finset.univ (fun j => H.occ (emb j)) 2).symm ▸
            Finset.sum_le_sum fun j _ => hMvar (emb j)
      _ ≤ 2 * ∑ i : Fin n, H.occ i := Nat.mul_le_mul_left 2 <|
          (Finset.sum_map Finset.univ emb H.occ).symm ▸
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ 2 * L_cur := H.sum_occ_eq_leafSize.symm ▸ Nat.mul_le_mul_left 2 hHL
  have hmc := card_filter_bad_fix_le (v := 2 * k) M hMsz fixVars hfix_lt hdeg_fix hsum_deg_fix
    (by cast_linarith [hLnext] : (0 : ℝ) ≤ (L_next : ℝ) - B_X)
  refine (Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_)).trans
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmc)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  linarith [show (L_next : ℝ) < _ from Nat.cast_lt.2 hz]

/-! ### Radix-sort keys and run-length deduplication -/

/-- Self-delimiting bit-vector key `encNnfToks toks ++ [true]` for LSB radix sort. -/
@[expose]
def toksKey (toks : List NnfTok) : List Bool :=
  encNnfToks toks ++ [true]

theorem evalBits_toksKey_inj {b : ℕ} {t₁ t₂ : List NnfTok}
    (h1 : (encNnfToks t₁).length < b) (h2 : (encNnfToks t₂).length < b)
    (heq : evalBits b (toksKey t₁) = evalBits b (toksKey t₂)) : t₁ = t₂ := by
  have hbit : ∀ i < b, (toksKey t₁).getD i false = (toksKey t₂).getD i false := fun i hi => by
    simpa [testBit_evalBits, hi] using congrArg (fun n => n.testBit i) heq
  have hlt_absurd : ∀ {a₁ a₂ : List NnfTok}, (encNnfToks a₂).length < b →
      (encNnfToks a₁).length < (encNnfToks a₂).length →
      (∀ i < b, (toksKey a₁).getD i false = (toksKey a₂).getD i false) → False :=
    fun {a₁ a₂} ha₂ hlt hb => by
      have h := hb (encNnfToks a₂).length ha₂
      have hR : (toksKey a₂).getD (encNnfToks a₂).length false = true := by
        simp [toksKey, List.getD_eq_getElem?_getD]
      have hL : (toksKey a₁).getD (encNnfToks a₂).length false = false := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by
            simp only [toksKey, List.length_append, List.length_singleton]
            omega)]
        rfl
      rw [hL, hR] at h
      cases h
  have hlen : (encNnfToks t₁).length = (encNnfToks t₂).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_absurd h2 hlt hbit
    · exact hlt_absurd h1 hgt fun i hi => (hbit i hi).symm
  apply encNnfToks.injective
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  have hb := hbit i (hi1.trans h1)
  have hget : ∀ {a : List NnfTok} (hi : i < (encNnfToks a).length),
      (toksKey a).getD i false = (encNnfToks a)[i] := fun {a} hi => by
    rw [toksKey, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
      List.getElem?_eq_getElem hi, Option.getD_some]
  rwa [hget hi1, hget hi2] at hb

/-- Keyed formula pair `(toksKey toks, toks)` used for radix sorting. -/
abbrev KeyTok := List Bool × List NnfTok

/-- Run-length deduplication state storing the active key/token and multiplicity. -/
abbrev DedupSt := Option (KeyTok × ℕ)

/-- Streaming state transition for sorted run-length deduplication. -/
@[expose]
def dedupNext (p : DedupSt × Option KeyTok) : DedupSt :=
  match p.2 with
  | none => none
  | some kt =>
    match p.1 with
    | none => some (kt, 1)
    | some (kt0, c) => if kt.1 = kt0.1 then some (kt0, c + 1) else some (kt, 1)

/-- Streaming emission function for sorted run-length deduplication. -/
@[expose]
def dedupEmit (p : DedupSt × Option KeyTok) : List (List NnfTok × ℕ) :=
  match p.2 with
  | none => match p.1 with | none => [] | some (kt0, c) => [(kt0.2, c)]
  | some kt =>
    match p.1 with
    | none => []
    | some (kt0, c) => if kt.1 = kt0.1 then [] else [(kt0.2, c)]

/-- Execute the run-length deduplication transducer over an option-terminated stream. -/
@[expose]
def dedupRun (st : DedupSt) : List (Option KeyTok) → List (List NnfTok × ℕ)
  | [] => []
  | a :: xs => dedupEmit (st, a) ++ dedupRun (dedupNext (st, a)) xs

/-- Deduplicate adjacent equal keys in a radix-sorted `KeyTok` list with counts. -/
@[expose]
def dedupSorted (L : List KeyTok) : List (List NnfTok × ℕ) :=
  dedupRun none (L.map some ++ [none])

theorem encList_dedupRun (st : DedupSt) (xs : List (Option KeyTok)) :
    encList (encProd encNnfToks encNat) (dedupRun st xs) =
      streamEmit dedupNext (fun p => encList (encProd encNnfToks encNat) (dedupEmit p)) st xs := by
  induction xs generalizing st with
  | nil => rfl
  | cons _ _ ih => simp only [dedupRun, encList_append, streamEmit, ih]

private theorem dedupRun_weighted_sum (f : List NnfTok → ℕ)
    (st : DedupSt) (L : List KeyTok)
    (hkey : ∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a.2 = b.2)
    (hst : ∀ kt0 c, st = some (kt0, c) → ∀ a ∈ L, a.1 = kt0.1 → a.2 = kt0.2) :
    ((dedupRun st (L.map some ++ [none])).map fun p => p.2 * f p.1).sum =
      (match st with | none => 0 | some (kt0, c) => c * f kt0.2) +
        (L.map fun p => f p.2).sum := by
  induction L generalizing st with
  | nil => cases st with | none => simp [dedupRun, dedupEmit] | some q => simp [dedupRun, dedupEmit]
  | cons a xs ih =>
    have hkey' : ∀ x ∈ xs, ∀ y ∈ xs, x.1 = y.1 → x.2 = y.2 := fun x hx y hy =>
      hkey x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.cons_append, dedupRun, List.map_append, List.sum_append]
    cases st with
    | none =>
      simp only [dedupEmit, dedupNext, List.map_nil, List.sum_nil, Nat.zero_add]
      rw [ih (some (a, 1)) hkey' (fun _ _ h => by
        cases h; exact fun b hb => hkey b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..))]
      simp only [Nat.one_mul, List.sum_cons]
    | some q =>
      rcases q with ⟨kt0, c⟩; simp only [dedupEmit, dedupNext]
      by_cases hk : a.1 = kt0.1
      · simp only [hk, ↓reduceIte, List.map_nil, List.sum_nil, Nat.zero_add]
        have ha2 : a.2 = kt0.2 := hst kt0 c rfl a (List.mem_cons_self ..) hk
        rw [ih (some (kt0, c + 1)) hkey' (fun _ _ h => by
          cases h; exact fun b hb => hst kt0 c rfl b (List.mem_cons_of_mem _ hb))]
        simp only [ha2, List.sum_cons]; ring
      · simp only [hk, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero]
        rw [ih (some (a, 1)) hkey' (fun _ _ h => by
          cases h; exact fun b hb => hkey b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..))]
        simp only [Nat.one_mul]

theorem dedupSorted_weighted_sum (f : List NnfTok → ℕ) (L : List KeyTok)
    (hkey : ∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a.2 = b.2) :
    ((dedupSorted L).map fun p => p.2 * f p.1).sum = (L.map fun p => f p.2).sum := by
  simpa [dedupSorted] using dedupRun_weighted_sum f none L hkey (fun _ _ h => by cases h)

private theorem dedupRun_mem_and_cnt (st : DedupSt) (L : List KeyTok) :
    ∀ p ∈ dedupRun st (L.map some ++ [none]),
      (p.1 ∈ L.map Prod.snd ∨ ∃ kt0 c, st = some (kt0, c) ∧ p.1 = kt0.2) ∧
      p.2 ≤ (match st with | none => 0 | some (_, c) => c) + L.length := by
  induction L generalizing st with
  | nil =>
    cases st with
    | none => simp [dedupRun, dedupEmit]
    | some q =>
      rcases q with ⟨kt0, c⟩
      intro p hp
      simp only [List.map_nil, List.nil_append, dedupRun, dedupEmit, List.append_nil,
        List.mem_singleton] at hp
      subst hp
      exact ⟨Or.inr ⟨kt0, c, rfl, rfl⟩, by simp⟩
  | cons a xs ih =>
    intro p hp
    simp only [List.map_cons, List.cons_append, dedupRun, List.mem_append] at hp
    cases st with
    | none =>
      simp only [dedupEmit, List.not_mem_nil, false_or, dedupNext] at hp
      obtain ⟨hm, hc⟩ := ih (some (a, 1)) p hp
      refine ⟨hm.elim (fun h => Or.inl (List.mem_cons_of_mem _ h))
        (by
          rintro ⟨_, _, hEq, h2⟩
          cases hEq
          exact Or.inl (h2 ▸ List.mem_cons_self ..)), ?_⟩
      simp only [List.length_cons] at hc ⊢
      omega
    | some q =>
      rcases q with ⟨kt0, c⟩
      by_cases hk : a.1 = kt0.1
      · simp only [dedupEmit, dedupNext, hk, ↓reduceIte, List.not_mem_nil, false_or] at hp
        obtain ⟨hm, hc⟩ := ih (some (kt0, c + 1)) p hp
        refine ⟨hm.elim (fun h => Or.inl (List.mem_cons_of_mem _ h))
          (by
            rintro ⟨_, _, hEq, h2⟩
            cases hEq
            exact Or.inr ⟨kt0, c, rfl, h2⟩), ?_⟩
        simp only [List.length_cons] at hc ⊢
        omega
      · simp only [dedupEmit, dedupNext, hk, ↓reduceIte, List.mem_singleton] at hp
        rcases hp with rfl | hp'
        · exact ⟨Or.inr ⟨kt0, c, rfl, rfl⟩, by simp⟩
        · obtain ⟨hm, hc⟩ := ih (some (a, 1)) p hp'
          refine ⟨hm.elim (fun h => Or.inl (List.mem_cons_of_mem _ h))
            (by
              rintro ⟨_, _, hEq, h2⟩
              cases hEq
              exact Or.inl (h2 ▸ List.mem_cons_self ..)), ?_⟩
          simp only [List.length_cons] at hc ⊢
          omega

theorem dedupSorted_mem_and_cnt (L : List KeyTok) :
    ∀ p ∈ dedupSorted L, p.1 ∈ L.map Prod.snd ∧ p.2 ≤ L.length := fun p hp => by
  obtain ⟨hm, hc⟩ := dedupRun_mem_and_cnt none L p hp
  exact ⟨hm.resolve_right (by rintro ⟨_, _, h, _⟩; cases h), by simpa using hc⟩

theorem length_dedupSorted_le (L : List KeyTok) : (dedupSorted L).length ≤ L.length := by
  have hrun : ∀ (l : List KeyTok) (st : DedupSt),
      (dedupRun st (l.map some ++ [none])).length ≤ (if st.isSome then 1 else 0) + l.length := by
    intro l; induction l with
    | nil => intro st; cases st <;> simp [dedupRun, dedupEmit]
    | cons a xs ih =>
      intro st
      simp only [List.map_cons, List.cons_append, dedupRun, List.length_append, List.length_cons]
      cases st with
      | none =>
        have h1 := ih (some (a, 1))
        simp only [dedupEmit, dedupNext, List.length_nil, Nat.zero_add, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, Option.isSome_some] at h1 ⊢; omega
      | some q =>
        rcases q with ⟨kt0, c⟩
        by_cases hk : a.1 = kt0.1
        · have h1 := ih (some (kt0, c + 1))
          simp only [dedupEmit, dedupNext, hk, ↓reduceIte, List.length_nil, Nat.zero_add,
            Option.isSome_some] at h1 ⊢; omega
        · have h1 := ih (some (a, 1))
          simp only [dedupEmit, dedupNext, hk, ↓reduceIte, List.length_singleton,
            Option.isSome_some] at h1 ⊢; omega
  simpa [dedupSorted] using hrun L none

private theorem dedupRun_sameKey (kt0 : KeyTok) (c : ℕ) (blk : List KeyTok)
    (hblk : ∀ x ∈ blk, x.1 = kt0.1) (rest : List (Option KeyTok)) :
    dedupRun (some (kt0, c)) (blk.map some ++ rest) =
      dedupRun (some (kt0, c + blk.length)) rest := by
  induction blk generalizing c with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.cons_append, dedupRun, dedupEmit, dedupNext,
      hblk a (List.mem_cons_self ..), ↓reduceIte, List.nil_append, List.length_cons]
    rw [ih (c + 1) (fun x hx => hblk x (List.mem_cons_of_mem _ hx)), Nat.add_right_comm,
      Nat.add_assoc]

/-- Deduplicating a bucket-grouped `KeyTok` list whose keys agree within each bucket and whose
payloads differ across distinct buckets yields duplicate-free output formulas. -/
theorem dedupSorted_map_fst_nodup_of_flatMap {α : Type*} (ks : List α) (B : α → List KeyTok)
    (hnd : ks.Nodup)
    (heq : ∀ k ∈ ks, ∀ x ∈ B k, ∀ y ∈ B k, x.1 = y.1)
    (hdisj : ∀ k₁ ∈ ks, ∀ k₂ ∈ ks, k₁ ≠ k₂ → ∀ x ∈ B k₁, ∀ y ∈ B k₂, x.2 ≠ y.2) :
    ((dedupSorted (ks.flatMap B)).map Prod.fst).Nodup := by
  have hrun : ∀ (l : List α) (st : DedupSt), l.Nodup →
      (∀ k ∈ l, ∀ x ∈ B k, ∀ y ∈ B k, x.1 = y.1) →
      (∀ k₁ ∈ l, ∀ k₂ ∈ l, k₁ ≠ k₂ → ∀ x ∈ B k₁, ∀ y ∈ B k₂, x.2 ≠ y.2) →
      (∀ kt0 c, st = some (kt0, c) → ∀ k ∈ l, ∀ x ∈ B k, x.2 ≠ kt0.2) →
      ((dedupRun st ((l.flatMap B).map some ++ [none])).map Prod.fst).Nodup := by
    intro l
    induction l with
    | nil => intro st _ _ _ _; cases st <;> simp [dedupRun, dedupEmit]
    | cons k rest ih =>
      intro st hnd' heq' hdisj' hst
      rw [List.nodup_cons] at hnd'
      have heq_r := fun k' hk' => heq' k' (List.mem_cons_of_mem _ hk')
      have hdisj_r := fun k₁ hk₁ k₂ hk₂ =>
        hdisj' k₁ (List.mem_cons_of_mem _ hk₁) k₂ (List.mem_cons_of_mem _ hk₂)
      simp only [List.flatMap_cons, List.map_append, List.append_assoc]
      cases hBk : B k with
      | nil =>
        simpa only [List.map_nil, List.nil_append] using ih st hnd'.2 heq_r hdisj_r
          fun kt0 c hs k' hk' => hst kt0 c hs k' (List.mem_cons_of_mem _ hk')
      | cons a blk =>
        have ha_mem : a ∈ B k := hBk ▸ List.mem_cons_self ..
        have hblk : ∀ x ∈ blk, x.1 = a.1 := fun x hx =>
          heq' k (List.mem_cons_self ..) x (hBk ▸ List.mem_cons_of_mem _ hx) a ha_mem
        have ha_rest : ∀ k' ∈ rest, ∀ x ∈ B k', x.2 ≠ a.2 := fun k' hk' x hx =>
          hdisj' k' (List.mem_cons_of_mem _ hk') k (List.mem_cons_self ..)
            (fun h => hnd'.1 (h ▸ hk')) x hx a ha_mem
        have hih := ih (some (a, 1 + blk.length)) hnd'.2 heq_r hdisj_r fun kt0 c hEq => by
          cases Option.some.inj hEq; exact ha_rest
        simp only [List.map_cons, List.cons_append, dedupRun]
        cases st with
        | none =>
          simp only [dedupEmit, dedupNext, List.nil_append]
          rwa [dedupRun_sameKey a 1 blk hblk]
        | some q =>
          rcases q with ⟨kt0, c⟩
          by_cases hka : a.1 = kt0.1
          · simp only [dedupEmit, dedupNext, hka, ↓reduceIte, List.nil_append]
            rw [dedupRun_sameKey kt0 (c + 1) blk fun x hx => (hblk x hx).trans hka]
            exact ih (some (kt0, c + 1 + blk.length)) hnd'.2 heq_r hdisj_r fun _ _ hEq k' hk' => by
              cases Option.some.inj hEq
              exact hst kt0 c rfl k' (List.mem_cons_of_mem _ hk')
          · have hne_a : a.2 ≠ kt0.2 := hst kt0 c rfl k (List.mem_cons_self ..) a ha_mem
            simp only [dedupEmit, dedupNext, hka, ↓reduceIte, List.singleton_append]
            rw [dedupRun_sameKey a 1 blk hblk, List.map_cons, List.nodup_cons]
            refine ⟨fun hmem => ?_, hih⟩
            obtain ⟨p, hp, hpeq⟩ := List.mem_map.1 hmem
            rcases (dedupRun_mem_and_cnt _ _ p hp).1 with h1 | ⟨_, _, hEq, h2⟩
            · obtain ⟨x, hx, hp1⟩ := List.mem_map.1 h1
              obtain ⟨k', hk', hxk'⟩ := List.mem_flatMap.1 hx
              exact hst kt0 c rfl k' (List.mem_cons_of_mem _ hk') x hxk' (hp1.trans hpeq)
            · cases Option.some.inj hEq; exact hne_a (h2.symm.trans hpeq)
  exact hrun ks none hnd heq hdisj fun _ _ h => by cases h

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
