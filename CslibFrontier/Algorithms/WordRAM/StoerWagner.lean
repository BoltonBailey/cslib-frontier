/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.StoerWagner.Basic
public import CslibFrontier.Algorithms.WordRAM.Karger.Contract
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.Realization.ArrayOps
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Tactic.Realize

/-!
# Deterministic Stoer–Wagner global minimum cut on the Word-RAM (`O(n³)`)

This module implements the dense `O(n³)` array version of the Stoer–Wagner deterministic global
minimum cut algorithm [StoerWagner1997] on the deterministic width-blind standard-basis Word-RAM
(`Cslib.WordRAM.Basis.standard`, `¬prog.ReadsWidth`), proving a uniform `C * (I.n + 1) ^ 3`
instruction-count bound (`Program.ComputesListInTime`) at any word width `w` satisfying
`Fits w I.wordBound` (i.e., `I.wordBound < 2 ^ w`, where `I.wordBound` is a polynomial bound on
word values and addresses, so a bit width `w` of order
`log (I.n + 2) + log (totalDoubledWeight I.W + 2)` suffices).

On input `I.encode = I.n :: Karger.flattenMatrix I.W` for any weighted multigraph
`I : StoerWagnerInput` (`I.isMultigraph : Cslib.WeightedCut.IsMultigraph I.W`), the algorithm
maintains the active `m × m` contracted weight matrix in-place with stride `n`, the supervertex
assignment array `part : Fin n → Fin m`, maximum-adjacency-search key/visited arrays, and the best
cut buffer directly in the output list layout
`[n + 1, bestWeight, bestSide[0], …, bestSide[n - 1]]`.
Across all `n - 1` contraction phases, `totalDoubledWeight` is nonincreasing
(`Cslib.WeightedCut.totalDoubledWeight_contractMatrix`), so every intermediate matrix entry,
merged edge sum `W s j + W t j`, attachment key, and cut weight stays at most
`totalDoubledWeight I.W`. Any word width `w` with `Fits w I.wordBound`, where
`I.wordBound = max (workspaceBound I.n) (totalDoubledWeight I.W)` bounds all word values and
addresses (`I.wordBound < 2 ^ w`), therefore executes without overflow.

The dense `O(n³)` array Word-RAM program and word-value/address bound are original over
[StoerWagner1997] (which states the algorithm at the high level using a priority queue in
`O(n m + n² log n)` time).

## Main definitions

* `Cslib.Algorithms.WordRAM.StoerWagner.workspaceBound`: word-address bound covering all `O(n²)`
  input, workspace, and output addresses.
* `Cslib.Algorithms.WordRAM.StoerWagner.StoerWagnerInput`: documented weighted-multigraph input
  record carrying `n`, `W`, and `isMultigraph`.
* `Cslib.Algorithms.WordRAM.StoerWagner.StoerWagnerInput.encode`: flat Word-RAM input word list
  `I.n :: Karger.flattenMatrix I.W`.
* `Cslib.Algorithms.WordRAM.StoerWagner.StoerWagnerInput.wordBound`: polynomial word-value and
  address bound `max (workspaceBound I.n) (totalDoubledWeight I.W)` (required to satisfy
  `Fits w I.wordBound`, i.e., `I.wordBound < 2 ^ w`).
* `Cslib.Algorithms.WordRAM.StoerWagner.StoerWagnerInput.expectedOutput`: expected output word list
  consisting of `(stoerWagner I.W).weight` followed by the `0`/`1` indicator of
  `(stoerWagner I.W).side`.

## Main results

* `Cslib.Algorithms.WordRAM.StoerWagner.StoerWagnerInput.inputFits_encode`: every word width
  fitting `I.wordBound` satisfies `InputFits w I.encode`.
* `Cslib.Algorithms.WordRAM.StoerWagner.StoerWagnerInput.expectedOutput_spec`: for `2 ≤ I.n`,
  decoding `I.expectedOutput` yields length `I.n + 1`, head word `minCut I.W`, and a non-trivial
  global minimum cut of `I.W` achieving `minCut I.W`.
* `Cslib.Algorithms.WordRAM.StoerWagner.exists_stoerWagner_program`: uniform `O(n³)` width-blind
  standard-basis Word-RAM program (`Program.ComputesListInTime`) computing `I.expectedOutput` in
  `C * (I.n + 1) ^ 3` instructions at every word width `w` with `Fits w I.wordBound`.

## References

* [M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*][StoerWagner1997]
-/

namespace Cslib.Algorithms.WordRAM.StoerWagner

open Cslib.Algorithms.Lean.StoerWagner
open Cslib.DataStructure
open Cslib.WeightedCut
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Public input, output, and word-value bound interface -/

public section

/-- Word-address bound covering the input list, mutable `n × n` matrix workspace, `part`/`key`/
`used` arrays, and the `(n + 2)`-word output buffer. -/
@[expose] def workspaceBound (n : ℕ) : ℕ :=
  2 * n * n + 8 * n + 16

/-- Weighted multigraph input on `Fin n` for Word-RAM Stoer–Wagner global minimum cut. -/
structure StoerWagnerInput where
  /-- Number of vertices. -/
  n : ℕ
  /-- Nonnegative symmetric zero-diagonal edge-weight matrix. -/
  W : Fin n → Fin n → ℕ
  /-- Symmetry and zero-diagonal witness (`IsMultigraph W`). -/
  isMultigraph : IsMultigraph W

/-- Flat Word-RAM input encoding `I.n :: Karger.flattenMatrix I.W`. -/
@[expose] def StoerWagnerInput.encode (I : StoerWagnerInput) : List ℕ :=
  I.n :: Karger.flattenMatrix I.W

/-- Polynomial word-value and address bound `max (workspaceBound I.n) (totalDoubledWeight I.W)`
(requiring `Fits w I.wordBound`, i.e., `I.wordBound < 2 ^ w`). -/
@[expose] def StoerWagnerInput.wordBound (I : StoerWagnerInput) : ℕ :=
  max (workspaceBound I.n) (totalDoubledWeight I.W)

/-- Every word width fitting `I.wordBound` satisfies `InputFits w I.encode`. -/
theorem StoerWagnerInput.inputFits_encode {w : ℕ} (I : StoerWagnerInput)
    (hwb : Fits w I.wordBound) : InputFits w I.encode :=
  Karger.inputFits_cons_flattenMatrix (hwb.of_le (le_max_left _ _))
    (by dsimp only [workspaceBound]; nlinarith)
    (by dsimp only [workspaceBound]; omega)
    (hwb.of_le (le_max_right _ _))

/-- Expected list output `[weight, bit₀, …, bitₙ₋₁]` of `stoerWagner I.W`, where `bitᵥ = 1` iff
`v ∈ (stoerWagner I.W).side`. -/
@[expose] def StoerWagnerInput.expectedOutput (I : StoerWagnerInput) : List ℕ :=
  (stoerWagner I.W).weight ::
    (List.finRange I.n).map fun v => if v ∈ (stoerWagner I.W).side then 1 else 0

/-- For every multigraph with `2 ≤ I.n`, the output word list `I.expectedOutput` has length
`I.n + 1`, its head word is `minCut I.W`, and decoding the `1`-bits at positions `1, …, I.n`
recovers a non-trivial global minimum cut of `I.W` achieving weight `minCut I.W`. -/
theorem StoerWagnerInput.expectedOutput_spec (I : StoerWagnerInput) (hn : 2 ≤ I.n) :
    let out := I.expectedOutput
    let side : Finset (Fin I.n) := Finset.univ.filter fun v : Fin I.n => out[v.val + 1]? = some 1
    out.length = I.n + 1 ∧
      out.head? = some (cutWeight I.W side) ∧
      IsNonTrivialCut side ∧
      ↑(cutWeight I.W side) = minCut I.W := by
  obtain ⟨hnt, hcw, hw⟩ := stoerWagner_spec hn I.isMultigraph
  have hside :
      (Finset.univ.filter fun v : Fin I.n => I.expectedOutput[v.val + 1]? = some 1) =
        (stoerWagner I.W).side := by
    ext v
    simp [StoerWagnerInput.expectedOutput]
  refine ⟨by simp [StoerWagnerInput.expectedOutput], ?_, hside ▸ hnt, hside ▸ hcw⟩
  rw [hside]
  simp only [StoerWagnerInput.expectedOutput, List.head?_cons]
  exact congrArg some (ENat.natCast_inj.mp (hw.trans hcw.symm))

end

/-! ### Pure combinatorics and `maSearch` / `run` bridges -/

private theorem cell_lt_mul {m str x y : ℕ} (hstr : m ≤ str) (hx : x < m) (hy : y < m) :
    x * str + y < m * str := by
  nlinarith

private theorem add_entry_le_totalDoubledWeight {m : ℕ} {W : Fin m → Fin m → ℕ}
    {s t : Fin m} (hst : s ≠ t) (j : Fin m) :
    W s j + W t j ≤ totalDoubledWeight W := by
  have hs := entry_le_rowDeg W s j
  have ht := entry_le_rowDeg W t j
  rw [totalDoubledWeight, ← Finset.add_sum_erase _ (rowDeg W) (Finset.mem_univ s),
    ← Finset.add_sum_erase _ (rowDeg W) (Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩)]
  omega

private theorem attachWeight_le_totalDoubledWeight {m : ℕ} {W : Fin m → Fin m → ℕ}
    (hW : IsMultigraph W) (A : Finset (Fin m)) (y : Fin m) :
    attachWeight W A y ≤ totalDoubledWeight W := by
  have h2 : attachWeight W Finset.univ y = rowDeg W y := by
    rw [attachWeight_def, rowDeg]
    exact Finset.sum_congr rfl fun a _ => hW.1 a y
  exact ((attachWeight_mono W (Finset.subset_univ A) y).trans_eq h2).trans
    (rowDeg_le_totalDoubledWeight W y)

private theorem attachWeight_erase_self {m : ℕ} {W : Fin m → Fin m → ℕ}
    (hW : IsMultigraph W) (t : Fin m) :
    attachWeight W (Finset.univ.erase t) t = rowDeg W t := by
  have := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (fun a => W a t) (Finset.mem_univ t)
  have : ∑ a : Fin m, W a t = rowDeg W t := Finset.sum_congr rfl fun a _ => hW.1 a t
  have := hW.2 t
  rw [attachWeight_def]
  omega

private theorem erase_filter_finRange {m : ℕ} (p : Fin m → Bool) (v : Fin m) :
    ((List.finRange m).filter p).erase v =
      (List.finRange m).filter (fun x => p x && decide (x ≠ v)) := by
  rw [((List.nodup_finRange m).filter p).erase_eq_filter, List.filter_filter]
  exact List.filter_congr fun x _ => by by_cases h : x = v <;> simp [h]

private theorem argmax_filter_finRange_eq {m : ℕ} (used : Fin m → Bool) (key : Fin m → ℕ)
    (v : Fin m) (hv : used v = false)
    (hmax : ∀ x : Fin m, used x = false → key x ≤ key v)
    (hfirst : ∀ x : Fin m, used x = false → x.val < v.val → key x < key v) :
    ((List.finRange m).filter fun x => !used x).argmax key = some v := by
  set l := (List.finRange m).filter fun x => !used x
  have hmem (x : Fin m) : x ∈ l ↔ used x = false := by simp [l]
  rw [List.argmax_eq_some_iff]
  refine ⟨(hmem v).mpr hv, fun a ha => hmax a ((hmem a).mp ha), fun a ha hle => ?_⟩
  have hvle : v ≤ a := Fin.le_iff_val_le_val.mpr
    (Nat.le_of_not_lt fun h => not_lt_of_ge hle (hfirst a ((hmem a).mp ha) h))
  refine le_of_not_gt fun hgt => ?_
  have hlt := List.pairwise_iff_getElem.mp ((List.pairwise_lt_finRange m).filter _) _ _
    (List.idxOf_lt_length_iff.mpr ha) (List.idxOf_lt_length_iff.mpr ((hmem v).mpr hv)) hgt
  rw [List.getElem_idxOf, List.getElem_idxOf] at hlt
  exact hlt.not_ge hvle

@[local grind =]
private def chooseCut {n : ℕ} (a b : CutResult n) : CutResult n :=
  if b.weight ≤ a.weight then b else a

private theorem maOrder_fin_two (W : Fin 2 → Fin 2 → ℕ) : maOrder W = [0, 1] := by
  have h0 : (List.finRange 2).argmax (fun _ : Fin 2 => (0 : ℕ)) = some 0 := by decide
  have h1 : ((List.finRange 2).erase 0).argmax (fun y : Fin 2 => W 0 y) = some 1 := by
    rw [show (List.finRange 2).erase 0 = [1] by decide]
    rfl
  simp [maOrder, maSearch, h0, h1]

/-! ### Workspace address layout and history-unpacking helpers -/

private abbrev matBase (ws : ℕ) : ℕ := ws
private abbrev partBase (ws n : ℕ) : ℕ := ws + n * n
private abbrev keyBase (ws n : ℕ) : ℕ := ws + n * n + n
private abbrev usedBase (ws n : ℕ) : ℕ := ws + n * n + 2 * n
private abbrev outBase (ws n : ℕ) : ℕ := ws + n * n + 3 * n
private abbrev wsSize (n : ℕ) : ℕ := n * n + 4 * n + 2

attribute [local wram_arith] matBase partBase keyBase usedBase outBase wsSize

local macro "unpack_hv" : tactic => `(tactic|
  simp_all only [ite_true, ite_false, and_self, true_and, and_false, false_and,
    ne_eq, not_false_eq_true, not_true_eq_false, true_implies,
    StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift_bind',
    StateTransitionSpec.runClient_lift, StateTransitionSpec.validHistory_cons,
    StateTransitionSpec.stepFn, Memory.read, Memory.write, Memory.step_read,
    Memory.step_write, Memory.valid])

local macro "realize_hv" b:ident : tactic => `(tactic| (
  unfold $b
  realize with hv
  all_goals
    try unfold $b at *
    unpack_hv
    try (have := ‹Memory.WellFormed _ _›.frontier_fits; grind [Fits])))

/-! ### Primitive array loops (`initPartBody`, `writeSideBody`) -/

private def initPartBody (q : ℕ × ℕ) : Memory.Prog Unit :=
  Memory.write (q.1 + q.2) q.2

private theorem realizes_initPartLoop :
    Realizes .exact (fun (base, n) => forRangeProg initPartBody base n)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun _ _ _ => True)
    (by realize_hv initPartBody) (fun _ _ => le_rfl) fun _ _ _ _ _ _ _ _ _ => trivial

private theorem initPartProg_spec {w : ℕ} (base n : ℕ) (s₀ : Memory.State)
    (hf : base + n ≤ s₀.frontier) (hfit : Fits w (base + n)) :
    Memory.FramedTriple w s₀ (forRangeProg initPartBody base n) (1 * n) (Set.Ico base (base + n))
      fun _ t => ∀ v : Fin n, t.mem (base + v.val) = v.val := by
  refine forRangeProg_framed_triple (fun k t => ∀ v < k, t.mem (base + v) = v)
    (by simp) (fun k hk t hdone ⟨hfr, _⟩ => ?_) fun _ h _ v => h v.val v.isLt
  unfold initPartBody
  framed_triple
  intro j hj
  grind [Function.update_apply]

private def writeSideBody (q : (ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((pb, dst, target), v) := q
  let pv ← Memory.read (pb + v)
  Memory.write (dst + v) (if pv = target then 1 else 0)

private theorem realizes_writeSideLoop :
    Realizes .exact (fun (env, n) => forRangeProg writeSideBody env n)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun w _ _ => Fits w 4)
    (by realize_hv writeSideBody)
    (fun ⟨⟨_, _, _⟩, _⟩ _ => by rw [writeSideBody, memoryCost_bind']; exact Nat.le_add_right 1 _)
    fun _ _ _ _ _ h4 _ _ _ => h4

private theorem writeSideProg_spec {w : ℕ} (pb dst target n : ℕ) (s₀ : Memory.State)
    (hp_f : pb + n ≤ s₀.frontier) (hd_f : dst + n ≤ s₀.frontier)
    (hdisj : pb + n ≤ dst) (hfit1 : Fits w 1) :
    Memory.FramedTriple w s₀ (forRangeProg writeSideBody (pb, dst, target) n) (2 * n)
      (Set.Ico dst (dst + n)) fun _ t =>
        ∀ v < n, t.mem (dst + v) = if s₀.mem (pb + v) = target then 1 else 0 := by
  refine forRangeProg_framed_triple
    (fun k t => ∀ v < k, t.mem (dst + v) = if s₀.mem (pb + v) = target then 1 else 0)
    (by simp) (fun k hk t hdone ⟨hfr, hframe⟩ => ?_) fun _ h _ => h
  have hp := hframe (pb + k) (by omega) (by region_omega)
  unfold writeSideBody
  framed_triple
  · split_ifs <;> [exact hfit1; exact fits_zero w]
  · intro j hj
    grind [Function.update_apply]

/-! ### Maximum adjacency search (`maPickBody`, `maUpdateBody`, `maOrderBody`) -/

private def maPickBody (q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let (((kb, ub), i), (has, bestIdx, bestKey)) := q
  let u ← Memory.read (ub + i)
  if u = 0 then do
    let k ← Memory.read (kb + i)
    if has = 0 ∨ bestKey < k then pure (1, i, k) else pure (has, bestIdx, bestKey)
  else pure (has, bestIdx, bestKey)

private theorem realizes_maPickLoop :
    Realizes .exact (fun ((env, m), init) => forRangeFoldProg maPickBody env m init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg (bodySafe := fun w _ _ => Fits w 4) (by realize_hv maPickBody)
    fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _, _⟩⟩ _ =>
      (memoryCost_bind' _ _ _).symm ▸ Nat.le_add_right 1 _).consequence
    (fun _ _ _ _ _ h4 => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h4, trivial⟩) fun _ _ => le_rfl

/-- Loop invariant for maximum-key selection across prefix `0, …, k - 1`. -/
private def MAPickInv {m : ℕ} (used : Fin m → Bool) (key : Fin m → ℕ) (s₀ : Memory.State)
    (k : ℕ) (st : ℕ × ℕ × ℕ) (t : Memory.State) : Prop :=
  t = s₀ ∧
    ((st.1 = 0 ∧ ∀ x : Fin m, x.val < k → used x = true) ∨
     (st.1 = 1 ∧ ∃ b : Fin m, b.val < k ∧ st.2.1 = b.val ∧ st.2.2 = key b ∧
       used b = false ∧
       (∀ x : Fin m, x.val < k → used x = false → key x ≤ key b) ∧
       (∀ x : Fin m, x.val < b.val → used x = false → key x < key b)))

private theorem maPickMaxProg_spec {w : ℕ} (kb ub m : ℕ)
    (used : Fin m → Bool) (key : Fin m → ℕ) (s₀ : Memory.State)
    (hk_f : kb + m ≤ s₀.frontier) (hu_f : ub + m ≤ s₀.frontier)
    (hkey : ∀ x : Fin m, used x = false → s₀.mem (kb + x.val) = key x)
    (hused : ∀ x : Fin m, s₀.mem (ub + x.val) = if used x then 1 else 0)
    (hex : ∃ x : Fin m, used x = false) :
    Memory.FramedTriple w s₀ (forRangeFoldProg maPickBody (kb, ub) m (0, 0, 0)) (2 * m) ∅
      fun res t => t = s₀ ∧ ∃ v : Fin m, res.2.1 = v.val ∧ res.2.2 = key v ∧
        ((List.finRange m).filter fun x => !used x).argmax key = some v := by
  refine forRangeFoldProg_framed_triple (MAPickInv used key s₀)
    ⟨rfl, Or.inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
    (fun k hk ⟨has, bestIdx, bestKey⟩ s ⟨hs, hinv⟩ _ => ?_)
    fun ⟨_, _, _⟩ _ ⟨ht, hinv⟩ _ => ⟨ht, ?_⟩
  · subst s
    let kFin : Fin m := ⟨k, hk⟩
    have hu_k : s₀.mem (ub + k) = if used kFin then 1 else 0 := hused kFin
    have hk_k (h : used kFin = false) : s₀.mem (kb + k) = key kFin := hkey kFin h
    unfold maPickBody
    framed_triple
    · rename_i hu0 hcond
      have huk : used kFin = false := by grind
      have hlt_prev : ∀ x : Fin m, x.val < k → used x = false → key x < key kFin := by
        intro x hx hux
        rcases hinv with ⟨_, hall⟩ | ⟨_, b, _, _, hbk, _, hmax, _⟩
        · have := hall x hx
          grind
        · have := hk_k huk
          have := hmax x hx hux
          grind
      refine ⟨rfl, Or.inr ⟨rfl, kFin, Nat.lt_succ_self k, rfl, hk_k huk, huk, fun x hx hux => ?_,
        hlt_prev⟩⟩
      by_cases hxk : x = kFin
      · exact hxk ▸ le_rfl
      · exact (hlt_prev x (by grind [Fin.ext_iff]) hux).le
    · rename_i hu0 hcond
      have huk : used kFin = false := by grind
      rcases hinv with ⟨h0, _⟩ | ⟨hhas, b, hbk, hbi, hbk_eq, hub, hmax, hfirst⟩
      · exact absurd (Or.inl h0) hcond
      · have hle : key kFin ≤ key b := by
          have := hk_k huk
          grind
        refine ⟨rfl, Or.inr ⟨hhas, b, Nat.lt_succ_of_lt hbk, hbi, hbk_eq, hub, fun x hx hux => ?_,
          hfirst⟩⟩
        by_cases hxk : x = kFin
        · exact hxk ▸ hle
        · exact hmax x (by grind [Fin.ext_iff]) hux
    · rename_i hu
      have huk : used kFin = true := by grind
      refine ⟨rfl, ?_⟩
      rcases hinv with ⟨hhas, hall⟩ | ⟨hhas, b, hbk, hbi, hbk_eq, hub, hmax, hfirst⟩
      · exact Or.inl ⟨hhas, fun x hx => by
          have := fun h => hall x h
          grind [Fin.ext_iff]⟩
      · exact Or.inr ⟨hhas, b, Nat.lt_succ_of_lt hbk, hbi, hbk_eq, hub, fun x hx hux => by
          have := fun h => hmax x h hux
          grind [Fin.ext_iff], hfirst⟩
  · rcases hinv with ⟨_, hall⟩ | ⟨_, b, _, hbi, hbk, hub, hmax, hfirst⟩
    · obtain ⟨x, hx⟩ := hex
      exact absurd (hall x x.isLt) (by simp [hx])
    · exact ⟨b, hbi, hbk, argmax_filter_finRange_eq used key b hub
        (fun x hux => hmax x x.isLt hux) (fun x hux hlt => hfirst x hlt hux)⟩

private def maUpdateBody (q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((mb, kb, ub, stride, v), y) := q
  let u ← Memory.read (ub + y)
  if u = 0 then do
    let ky ← Memory.read (kb + y)
    let w ← Memory.read (mb + v * stride + y)
    Memory.write (kb + y) (ky + w)
  else pure ()

private theorem realizes_maUpdateLoop :
    Realizes .exact (fun (env, m) => forRangeProg maUpdateBody env m)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun _ _ _ => True)
    (by realize_hv maUpdateBody)
    (fun ⟨⟨_, _, _, _, _⟩, _⟩ _ => (memoryCost_bind' _ _ _).symm ▸ Nat.le_add_right 1 _)
    fun _ _ _ _ _ _ _ _ _ => trivial

private theorem maUpdateKeysProg_spec {w : ℕ} (mb kb ub stride m : ℕ)
    {W : Fin m → Fin m → ℕ} (hW : IsMultigraph W)
    (v : Fin m) (hm_str : m ≤ stride) (A : Finset (Fin m)) (hvA : v ∉ A)
    (used : Fin m → Bool) (s₀ : Memory.State)
    (hm_f : mb + m * stride ≤ s₀.frontier) (hk_f : kb + m ≤ s₀.frontier)
    (hu_f : ub + m ≤ s₀.frontier) (hdisj_mk : mb + m * stride ≤ kb) (hdisj_ku : kb + m ≤ ub)
    (hfit_tot : Fits w (totalDoubledWeight W))
    (hmat : ∀ i j : Fin m, s₀.mem (mb + i.val * stride + j.val) = W i j)
    (hkey : ∀ y : Fin m, used y = false → s₀.mem (kb + y.val) = attachWeight W A y)
    (hused : ∀ y : Fin m, s₀.mem (ub + y.val) = if used y then 1 else 0) :
    Memory.FramedTriple w s₀ (forRangeProg maUpdateBody (mb, kb, ub, stride, v.val) m) (4 * m)
      (Set.Ico kb (kb + m)) fun _ t => ∀ y : Fin m, used y = false →
        t.mem (kb + y.val) = attachWeight W (insert v A) y := by
  refine forRangeProg_framed_triple (fun k s => ∀ y : Fin m, used y = false →
      s.mem (kb + y.val) =
        if y.val < k then attachWeight W (insert v A) y else attachWeight W A y)
    (fun y hy => by simp [hkey y hy]) (fun k hk s hkeys ⟨hfr, hframe⟩ => ?_)
    fun _ h _ y hy => by simpa [y.isLt] using h y hy
  let yFin : Fin m := ⟨k, hk⟩
  have hcell : v.val * stride + k < m * stride := cell_lt_mul hm_str v.isLt hk
  have hu_k : s.mem (ub + k) = if used yFin then 1 else 0 :=
    (hframe (ub + k) (by omega) (by region_omega)).trans (hused yFin)
  have hm_k : s.mem (mb + v.val * stride + k) = W v yFin :=
    (hframe (mb + v.val * stride + k) (by omega) (by region_omega)).trans (hmat v yFin)
  have hmb : mb + v.val * stride + k < s.frontier := by omega
  have hins (hu0 : s.mem (ub + k) = 0) :
      s.mem (kb + k) + s.mem (mb + v.val * stride + k) = attachWeight W (insert v A) yFin := by
    have huy : used yFin = false := by cases hy : used yFin <;> simp_all
    have hky : s.mem (kb + k) = attachWeight W A yFin := by simpa [yFin] using hkeys yFin huy
    rw [hky, hm_k, add_comm, ← attachWeight_insert W hvA]
  unfold maUpdateBody
  framed_triple
  · exact hfit_tot.of_le (hins ‹_› ▸ attachWeight_le_totalDoubledWeight hW (insert v A) yFin)
  · intro y hy
    by_cases heq : y = yFin
    · subst heq
      simp [yFin, hins ‹_›]
    · have := hkeys y hy
      grind [Function.update_apply, Fin.ext_iff]
  · rename_i hu
    intro y hy
    have hne : y ≠ yFin := by
      rintro rfl
      simp [hu_k, hy] at hu
    have := hkeys y hy
    grind [Fin.ext_iff]

private def maOrderBody (q : ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ × ℕ) := do
  let (((mb, kb, ub, stride, m), _), (_, last, _)) := q
  let (_, bestIdx, bestKey) ← forRangeFoldProg maPickBody (kb, ub) m (0, 0, 0)
  Memory.write (ub + bestIdx) 1
  forRangeProg maUpdateBody (mb, kb, ub, stride, bestIdx) m
  pure (last, bestIdx, bestKey)

private theorem realizes_maOrderLoop :
    Realizes .exact (fun ((env, m), init) => forRangeFoldProg maOrderBody env m init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg (bodySafe := fun w _ _ => Fits w 4)
    (by
      unfold maOrderBody
      realize [realizes_maPickLoop, realizes_maUpdateLoop] with hv
      all_goals
        first
        | exact h
        | fits
        | (rcases d with ⟨⟨⟨_, _, _, _, _⟩, _⟩, ⟨_, _, _⟩⟩
           dsimp only [maOrderBody] at hv
           rw [validHistory_bind'] at hv
           exact (wellFormed_clientState hmem hv.1).frontier_fits.of_le (Nat.le_of_lt hv.2.1.1)))
    fun ⟨⟨⟨_, _, _, _, _⟩, _⟩, ⟨_, _, _⟩⟩ _ => by
      dsimp only [maOrderBody]
      rw [memoryCost_bind', memoryCost_bind', memoryCost_write]
      omega).consequence
    (fun _ _ _ _ _ h4 => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h4, trivial⟩) fun _ _ => le_rfl

/-- Loop invariant for building the maximum adjacency ordering step by step. -/
private def MAOrderInv {m : ℕ} (kb ub : ℕ) (W : Fin m → Fin m → ℕ)
    (k : ℕ) (st : ℕ × ℕ × ℕ) (s : Memory.State) : Prop :=
  ∃ (pref : List (Fin m)) (A : Finset (Fin m)) (used : Fin m → Bool),
    pref.length = k ∧ pref.Nodup ∧ (∀ x, x ∈ pref ↔ x ∈ A) ∧ A.card = k ∧
    (∀ x : Fin m, used x = true ↔ x ∈ A) ∧
    (∀ y : Fin m, used y = false → s.mem (kb + y.val) = attachWeight W A y) ∧
    (∀ y : Fin m, s.mem (ub + y.val) = if used y then 1 else 0) ∧
    maOrder W = pref ++ maSearch W (m - k) (attachWeight W A)
      ((List.finRange m).filter fun x => !used x) ∧
    (∀ u : Fin m, pref.getLast? = some u → st.2.1 = u.val) ∧
    (∀ u : Fin m, pref.dropLast.getLast? = some u → st.1 = u.val) ∧
    (k = m → ∀ u : Fin m, pref.getLast? = some u → st.2.2 = rowDeg W u)

private theorem maOrderProg_spec {w : ℕ} (mb kb ub stride m : ℕ)
    {W : Fin m → Fin m → ℕ} (hm2 : 2 ≤ m) (hW : IsMultigraph W) (hm_str : m ≤ stride)
    (s₀ : Memory.State)
    (hm_f : mb + m * stride ≤ s₀.frontier) (hk_f : kb + m ≤ s₀.frontier)
    (hu_f : ub + m ≤ s₀.frontier) (hdisj_mk : mb + m * stride ≤ kb) (hdisj_ku : kb + m ≤ ub)
    (hfit1 : Fits w 1) (hfit_tot : Fits w (totalDoubledWeight W))
    (hmat : ∀ i j : Fin m, s₀.mem (mb + i.val * stride + j.val) = W i j)
    (hinit : ∀ i < m, s₀.mem (kb + i) = 0 ∧ s₀.mem (ub + i) = 0) :
    Memory.FramedTriple w s₀ (forRangeFoldProg maOrderBody (mb, kb, ub, stride, m) m (0, 0, 0))
      ((6 * m + 1) * m) (Set.Ico kb (kb + m) ∪ Set.Ico ub (ub + m)) fun res _ =>
        ∃ (p : List (Fin m)) (s t : Fin m),
          maOrder W = p ++ [s, t] ∧ s ≠ t ∧
          res.1 = s.val ∧ res.2.1 = t.val ∧ res.2.2 = rowDeg W t := by
  refine forRangeFoldProg_framed_triple (MAOrderInv kb ub W)
    ⟨[], ∅, fun _ => false, rfl, List.nodup_nil, by simp, rfl, by simp,
      fun y _ => by simpa [attachWeight_empty] using (hinit y.val y.isLt).1,
      fun y => by simpa using (hinit y.val y.isLt).2,
      by simp [maOrder, funext (attachWeight_empty W)], by simp, by simp, fun h0 => by omega⟩
    (fun k hk ⟨prev, last, lastKey⟩ s ⟨pref, A, used, hlen, hnd, hmemA, hcard, husedA,
        hkeys, hused_mem, hord_eq, hlast_eq, _, _⟩ ⟨hfr, hframe⟩ => ?_)
    fun ⟨prev, last, lastKey⟩ _ ⟨pref, A, used, hlen, hnd, _, _, _, _, _, hord_eq, hlast_eq,
        hprev_eq, hlastKey_eq⟩ _ => ?_
  · have hex : ∃ x : Fin m, used x = false := by_contra fun h => by
      have hA : A = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => (husedA x).mp (by grind)
      rw [hA, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨⟨r0, r1, r2⟩, s1, -, -, hpick_eq, -, hs1, v, hv_idx, hv_key, harg_att⟩ :=
      (maPickMaxProg_spec (w := w) kb ub m used (attachWeight W A) s
        (by region_omega) (by region_omega) hkeys hused_mem hex).exists_eq
    rw [hs1] at hpick_eq
    dsimp only at hv_idx hv_key
    subst hv_idx hv_key
    have hv_unused : used v = false := by
      simpa [Bool.not_eq_true'] using (List.mem_filter.mp (List.argmax_mem harg_att)).2
    have hvA : v ∉ A := by grind
    let used' : Fin m → Bool := fun x => if x = v then true else used x
    let s2 : Memory.State := ⟨Function.update s.mem (ub + v.val) 1, s.frontier⟩
    have hs2_fr : s2.frontier = s.frontier := rfl
    have hs2_used (y : Fin m) : s2.mem (ub + y.val) = if used' y then 1 else 0 := by
      have := hused_mem y
      grind [Function.update_apply, Fin.ext_iff]
    obtain ⟨_, t, -, -, hupd_eq, hmod, hpost⟩ :=
      (maUpdateKeysProg_spec (w := w) mb kb ub stride m hW v hm_str A hvA used' s2
        (by omega) (by omega) (by omega) hdisj_mk hdisj_ku hfit_tot
        (fun i j => by
          have := cell_lt_mul hm_str i.isLt j.isLt
          exact (Function.update_of_ne (by omega) 1 s.mem).trans
            ((hframe _ (by omega) (by region_omega)).trans (hmat i j)))
        (fun y hy => (Function.update_of_ne (by omega) 1 s.mem).trans
          (hkeys y (by simp only [used', show y ≠ v by grind, ↓reduceIte] at hy; exact hy)))
        hs2_used).exists_eq
    unfold maOrderBody
    framed_triple
    refine ⟨pref ++ [v], insert v A, used', by simp [hlen],
      List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, fun x hx y hy => by grind⟩,
      fun x => by simp [hmemA, or_comm],
      (Finset.card_insert_of_notMem hvA).trans (congrArg Nat.succ hcard),
      fun x => by by_cases hxv : x = v <;> simp [used', hxv, husedA x], hpost,
      fun y => (hmod.2 (ub + y.val) (by omega) (by region_omega)).trans (hs2_used y),
      ?_, fun u hu => congrArg Fin.val (by simpa using hu : v = u),
      fun u hu => hlast_eq u (by simpa using hu), ?_⟩
    · rw [hord_eq, show m - k = (m - (k + 1)) + 1 from by omega, maSearch, harg_att]
      simp only [List.append_assoc, List.singleton_append]
      congr 2
      rw [show (fun y => attachWeight W A y + W v y) = attachWeight W (insert v A) from
        funext fun y => by rw [attachWeight_insert W hvA, add_comm], erase_filter_finRange]
      exact congrArg _ (List.filter_congr fun x _ => by by_cases hxv : x = v <;> simp [used', hxv])
    · rintro rfl u hu
      obtain rfl : v = u := by simpa using hu
      have hA_eq : A = Finset.univ.erase v := Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_erase.mpr ⟨fun h => hvA (h ▸ hx), Finset.mem_univ _⟩)
        (by simp [hcard])
      rw [hA_eq, attachWeight_erase_self hW v]
  · obtain ⟨r, t, rfl⟩ := (List.eq_nil_or_concat pref).resolve_left (by grind)
    obtain ⟨p, s, rfl⟩ := (List.eq_nil_or_concat r).resolve_left (by grind)
    simp only [List.concat_eq_append] at hnd hord_eq hprev_eq hlast_eq hlastKey_eq
    have hst : s ≠ t := by
      simp only [List.nodup_append, List.mem_singleton] at hnd
      exact fun h => hnd.2.2 s (by simp) t rfl h
    exact ⟨p, s, t, by simpa [Nat.sub_self, maSearch, List.append_assoc] using hord_eq, hst,
      hprev_eq s (by simp), hlast_eq t (by simp), hlastKey_eq trivial t (by simp)⟩

/-! ### In-place matrix contraction (`mergeBody`, `compactBody`, `contractPartBody`) -/

private def mergeBody (q : (ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((mb, stride, s, t), i) := q
  let x ← Memory.read (mb + s * stride + i)
  let y ← Memory.read (mb + t * stride + i)
  let sum := if i = s ∨ i = t then 0 else x + y
  Memory.write (mb + s * stride + i) sum
  Memory.write (mb + i * stride + s) sum
  Memory.write (mb + t * stride + i) 0
  Memory.write (mb + i * stride + t) 0

private theorem realizes_mergeLoop :
    Realizes .exact (fun (env, m) => forRangeProg mergeBody env m)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun _ _ _ => True)
    (by realize_hv mergeBody)
    (fun ⟨⟨_, _, _, _⟩, _⟩ _ => by rw [mergeBody, memoryCost_bind']; exact Nat.le_add_right 1 _)
    fun _ _ _ _ _ _ _ _ _ => trivial

private theorem mergeRowColProg_spec {w : ℕ} (mb stride m : ℕ)
    {W : Fin m → Fin m → ℕ} (hW : IsMultigraph W) {sv tv : Fin m} (hst : sv ≠ tv)
    (hm_str : m ≤ stride) (s₀ : Memory.State) (hm_f : mb + m * stride ≤ s₀.frontier)
    (hfit_tot : Fits w (totalDoubledWeight W))
    (hmat : ∀ i j : Fin m, s₀.mem (mb + i.val * stride + j.val) = W i j) :
    Memory.FramedTriple w s₀ (forRangeProg mergeBody (mb, stride, sv.val, tv.val) m) (6 * m)
      (Set.Ico mb (mb + m * stride)) fun _ t => ∀ i j : Fin m,
        t.mem (mb + i.val * stride + j.val) = mergePair W sv tv i j := by
  refine forRangeProg_framed_triple (fun k s => ∀ i j : Fin m,
      s.mem (mb + i.val * stride + j.val) =
        if (i = sv ∨ i = tv) ∧ j.val < k then mergePair W sv tv i j
        else if (j = sv ∨ j = tv) ∧ i.val < k then mergePair W sv tv i j
        else W i j)
    (fun i j => by simp [hmat]) (fun k hk s hcur ⟨hfr, _⟩ => ?_) fun _ h _ i j => ?_
  · let kFin : Fin m := ⟨k, hk⟩
    have := cell_lt_mul hm_str sv.isLt hk
    have := cell_lt_mul hm_str tv.isLt hk
    have := cell_lt_mul hm_str hk sv.isLt
    have := cell_lt_mul hm_str hk tv.isLt
    have hread (x : Fin m) (h1 : k ≠ sv.val) (h2 : k ≠ tv.val) :
        s.mem (mb + x.val * stride + k) = W x kFin := by
      have := hcur x kFin
      grind [Fin.ext_iff]
    have hval_fit : Fits w (if k = sv.val ∨ k = tv.val then 0 else
        s.mem (mb + sv.val * stride + k) + s.mem (mb + tv.val * stride + k)) := by
      split_ifs with h
      · exact fits_zero w
      · push Not at h
        rw [hread sv h.1 h.2, hread tv h.1 h.2]
        exact hfit_tot.of_le (add_entry_le_totalDoubledWeight hst kFin)
    unfold mergeBody
    framed_triple
    intro i j
    dsimp only
    rw [Karger.update_matAddr_eq hm_str _ kFin tv i j,
      Karger.update_matAddr_eq hm_str _ tv kFin i j,
      Karger.update_matAddr_eq hm_str _ kFin sv i j,
      Karger.update_matAddr_eq hm_str _ sv kFin i j]
    have hval_sv :
        (if k = sv.val ∨ k = tv.val then 0 else
          s.mem (mb + sv.val * stride + k) + s.mem (mb + tv.val * stride + k)) =
        mergePair W sv tv sv kFin := by
      split_ifs with h
      · rcases h with h | h <;> grind [mergePair, Fin.ext_iff]
      · push Not at h
        have := hread sv h.1 h.2
        have := hread tv h.1 h.2
        grind [mergePair, Fin.ext_iff]
    have hsym := (isMultigraph_mergePair hW sv tv).1 sv kFin
    have hcur_ij := hcur i j
    grind [mergePair, Fin.ext_iff]
  · rw [h i j]
    have hdiag := hW.2 i
    grind [mergePair, i.isLt, j.isLt]

private def compactBody (q : (ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((mb, stride, lastIdx, t), i) := q
  let v ← Memory.read (mb + lastIdx * stride + i)
  let val := if i = t then 0 else v
  Memory.write (mb + t * stride + i) val
  Memory.write (mb + i * stride + t) val

private def compactIfProg (mb stride lastIdx t : ℕ) : Memory.Prog Unit :=
  if t < lastIdx then forRangeProg compactBody (mb, stride, lastIdx, t) lastIdx else pure ()

private theorem realizes_compactLoop :
    Realizes .exact (fun (env, n) => forRangeProg compactBody env n)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun _ _ _ => True)
    (by realize_hv compactBody)
    (fun ⟨⟨_, _, _, _⟩, _⟩ _ => by rw [compactBody, memoryCost_bind']; exact Nat.le_add_right 1 _)
    fun _ _ _ _ _ _ _ _ _ => trivial

private theorem compactIfProg_spec {w : ℕ} (mb stride lastIdx : ℕ)
    {M : Fin (lastIdx + 1) → Fin (lastIdx + 1) → ℕ} (hM : IsMultigraph M)
    (tv : Fin (lastIdx + 1)) (hm_str : lastIdx + 1 ≤ stride) (s₀ : Memory.State)
    (hm_f : mb + (lastIdx + 1) * stride ≤ s₀.frontier)
    (hfit_vals : ∀ i j : Fin (lastIdx + 1), Fits w (M i j))
    (hmat : ∀ i j : Fin (lastIdx + 1), s₀.mem (mb + i.val * stride + j.val) = M i j) :
    Memory.FramedTriple w s₀ (compactIfProg mb stride lastIdx tv.val)
      (3 * lastIdx) (Set.Ico mb (mb + (lastIdx + 1) * stride)) fun _ t =>
        ∀ i j : Fin lastIdx,
          t.mem (mb + i.val * stride + j.val) = M (embedCompact tv i) (embedCompact tv j) := by
  unfold compactIfProg
  refine .ite (fun ht_lt => ?_) (fun hge => .pure fun i j => ?_)
  · have hsub : lastIdx * stride ≤ (lastIdx + 1) * stride :=
      Nat.mul_le_mul_right stride (Nat.le_succ _)
    refine (forRangeProg_framed_triple (S := Set.Ico mb (mb + lastIdx * stride))
      (fun k s => ∀ i j : Fin lastIdx, s.mem (mb + i.val * stride + j.val) =
        if (i.val = tv.val ∧ j.val < k) ∨ (j.val = tv.val ∧ i.val < k) then
          M (embedCompact tv i) (embedCompact tv j)
        else M i.castSucc j.castSucc)
      (fun i j => by simpa using hmat i.castSucc j.castSucc)
      (fun k hk s hcur ⟨hfr, hframe⟩ => ?_)
      fun _ h _ i j => by
        rw [h i j]
        grind [embedCompact, i.isLt, j.isLt]).frame_mono
      (Set.Ico_subset_Ico_right (by omega))
    let kFin : Fin lastIdx := ⟨k, hk⟩
    let tvFin : Fin lastIdx := ⟨tv.val, ht_lt⟩
    have := cell_lt_mul hm_str (Nat.lt_succ_self lastIdx) (Nat.lt_succ_of_lt hk)
    have := cell_lt_mul (by omega : lastIdx ≤ stride) ht_lt hk
    have := cell_lt_mul (by omega : lastIdx ≤ stride) hk ht_lt
    have hlast_k : s.mem (mb + lastIdx * stride + k) = M (Fin.last lastIdx) kFin.castSucc :=
      (hframe _ (by omega) (by region_omega)).trans (hmat (Fin.last lastIdx) kFin.castSucc)
    have hval_fit : Fits w (if k = tv.val then 0 else s.mem (mb + lastIdx * stride + k)) := by
      split_ifs
      · exact fits_zero w
      · rw [hlast_k]
        exact hfit_vals _ _
    unfold compactBody
    framed_triple
    intro i j
    dsimp only
    rw [hlast_k,
      Karger.update_matAddr_eq (by omega : lastIdx ≤ stride) _ kFin tvFin i j,
      Karger.update_matAddr_eq (by omega : lastIdx ≤ stride) _ tvFin kFin i j]
    have hcur_ij := hcur i j
    have hdiag := hM.2 (Fin.last lastIdx)
    have hsym := hM.1 (Fin.last lastIdx) kFin.castSucc
    grind [embedCompact, Fin.ext_iff]
  · have he (k : Fin lastIdx) : embedCompact tv k = k.castSucc := by
      simp [embedCompact, show k.val ≠ tv.val by omega]
    simpa [he] using hmat i.castSucc j.castSucc

private def contractPartBody (q : (ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((pb, lastIdx, s, t), v) := q
  let p ← Memory.read (pb + v)
  let p1 := if p = t then s else p
  Memory.write (pb + v) (if p1 = lastIdx then t else p1)

private theorem realizes_contractPartLoop :
    Realizes .exact (fun (env, n) => forRangeProg contractPartBody env n)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun _ _ _ => True)
    (by realize_hv contractPartBody)
    (fun ⟨⟨_, _, _, _⟩, _⟩ _ => (memoryCost_bind' _ _ _).symm ▸ Nat.le_add_right 1 _)
    fun _ _ _ _ _ _ _ _ _ => trivial

private theorem contractPartProg_spec {w : ℕ} (pb n lastIdx : ℕ)
    (part : Fin n → Fin (lastIdx + 1)) {sv tv : Fin (lastIdx + 1)} (hst : sv ≠ tv)
    (s₀ : Memory.State) (hp_f : pb + n ≤ s₀.frontier) (hfit_m : Fits w lastIdx)
    (hpart : ∀ v : Fin n, s₀.mem (pb + v.val) = (part v).val) :
    Memory.FramedTriple w s₀ (forRangeProg contractPartBody (pb, lastIdx, sv.val, tv.val) n)
      (2 * n) (Set.Ico pb (pb + n)) fun _ t =>
        ∀ v : Fin n, t.mem (pb + v.val) = (contractPart part sv tv hst v).val := by
  refine forRangeProg_framed_triple (fun k s => ∀ v : Fin n, s.mem (pb + v.val) =
      if v.val < k then (contractPart part sv tv hst v).val else (part v).val)
    (fun v => by simp [hpart v]) (fun k hk s hcur ⟨hfr, _⟩ => ?_)
    fun _ h _ v => by simpa [v.isLt] using h v
  let vFin : Fin n := ⟨k, hk⟩
  have hv_cur : s.mem (pb + k) = (part vFin).val := by simpa [vFin] using hcur vFin
  have hval_eq :
      (if (if (part vFin).val = tv.val then sv.val else (part vFin).val) = lastIdx then tv.val
        else if (part vFin).val = tv.val then sv.val else (part vFin).val) =
        (contractPart part sv tv hst vFin).val := by
    unfold contractPart compactIdx
    split_ifs <;> grind [Fin.ext_iff]
  unfold contractPartBody
  framed_triple
  · rw [hv_cur, hval_eq]
    fits [(contractPart part sv tv hst vFin).isLt]
  · intro v
    have hcv := hcur v
    rw [hv_cur, hval_eq]
    by_cases heq : v = vFin
    · subst heq
      simp [vFin]
    · grind [Function.update_apply, Fin.ext_iff]

/-! ### Phase loop (`phaseBody`) and main program (`stoerWagnerProg`) -/

private def updateBestProg (pb ob n last lastKey hasBest bestWeight : ℕ) : Memory.Prog ℕ :=
  if hasBest = 0 ∨ lastKey ≤ bestWeight then do
    Memory.write (ob + 1) lastKey
    forRangeProg writeSideBody (pb, ob + 2, last) n
    pure lastKey
  else pure bestWeight

private def phaseBody (q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (((n, ws), p), (hasBest, bestWeight)) := q
  let _ ← Memory.read 0
  let m := n - p
  let mb := matBase ws
  let pb := partBase ws n
  let kb := keyBase ws n
  let ub := usedBase ws n
  let ob := outBase ws n
  fillConstProg kb 0 (2 * n)
  let (prev, last, lastKey) ← forRangeFoldProg maOrderBody (mb, kb, ub, n, m) m (0, 0, 0)
  let newBestW ← updateBestProg pb ob n last lastKey hasBest bestWeight
  if 2 < m then do
    forRangeProg mergeBody (mb, n, prev, last) m
    let lastIdx := m - 1
    compactIfProg mb n lastIdx last
    forRangeProg contractPartBody (pb, lastIdx, prev, last) n
    pure (1, newBestW)
  else pure (1, newBestW)

private theorem realizes_phasesLoop :
    Realizes .exact (fun ((env, steps), init) => forRangeFoldProg phaseBody env steps init)
      WordEncoding.encode WordEncoding.encode
      (fun w (((n, ws), steps), _) _ => steps + 1 ≤ n ∧ Fits w (ws + wsSize n) ∧ Fits w 4)
      (fun _ _ => 0) :=
  (realizes_forRangeFoldProg
    (bodySafe := fun w (((n, ws), p), _) _ => p + 2 ≤ n ∧ Fits w (ws + wsSize n) ∧ Fits w 4)
    (by
      unfold phaseBody updateBestProg compactIfProg
      realize [realizes_fillConstProg_of_fits, realizes_maOrderLoop, realizes_writeSideLoop,
        realizes_mergeLoop, realizes_compactLoop, realizes_contractPartLoop]
      all_goals
        rcases d with ⟨⟨⟨n, ws⟩, p⟩, ⟨_, _⟩⟩
        obtain ⟨hp, hfit, h4⟩ := h
        first
        | exact h4
        | fits
        | omega
        | exact hfit.of_le (by wram_omega))
    fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ _ =>
      (memoryCost_bind' _ _ _).symm ▸ Nat.le_add_right 1 _).consequence
    (fun _ ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ _ _ _ ⟨hs, hfit, h4⟩ =>
      forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
        fun _ hk _ _ _ => ⟨⟨by omega, hfit, h4⟩, trivial⟩) fun _ _ => le_rfl

private def stoerWagnerProg (n : ℕ) : Memory.Prog ℕ := do
  let ws ← Memory.allocDirty (wsSize n)
  let ob := outBase ws n
  Memory.write ob (n + 1)
  if n < 2 then do
    Memory.write (ob + 1) 0
    if n = 1 then do
      Memory.write (ob + 2) 0
      pure ob
    else pure ob
  else do
    Memory.copy 2 (matBase ws) (n * n)
    forRangeProg initPartBody (partBase ws n) n
    let _ ← forRangeFoldProg phaseBody (n, ws) (n - 1) (0, 0)
    pure ob

private abbrev StoerWagnerProgSafe (w n : ℕ) (s₀ : Memory.State) : Prop :=
  Fits w (s₀.frontier + wsSize n) ∧ Fits w 4 ∧ 2 + n * n ≤ s₀.frontier

private theorem stoerWagnerProg_realizes :
    Realizes .exact stoerWagnerProg wordWords wordWords StoerWagnerProgSafe (fun _ _ => 0) := by
  unfold stoerWagnerProg
  realize [realizes_copy, realizes_initPartLoop, realizes_phasesLoop]
  all_goals
    obtain ⟨hfit, hfit4, hfr⟩ := h
    first
    | exact hfit4
    | trivial
    | fits
    | (dsimp only [wsSize, matBase] at hfit ⊢; omega)

/-! ### Phase invariant and end-to-end correctness -/

private theorem totalDoubledWeight_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (W : Fin m₁ → Fin m₁ → ℕ) :
    totalDoubledWeight (fun i j : Fin m₂ => W (i.cast h.symm) (j.cast h.symm)) =
      totalDoubledWeight W := by
  subst h
  rfl

private theorem isContractionOf_cast {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    {W₀ : Fin n → Fin n → ℕ} {part : Fin n → Fin m₁} {W : Fin m₁ → Fin m₁ → ℕ}
    (hC : IsContractionOf W₀ part W) :
    IsContractionOf W₀ (fun v => (part v).cast h)
      (fun i j : Fin m₂ => W (i.cast h.symm) (j.cast h.symm)) := by
  subst h
  exact hC

private theorem phase_run_step {n m q l : ℕ}
    (W : Fin m → Fin m → ℕ) (part : Fin n → Fin m)
    {pref : List (Fin m)} {sv tv : Fin m}
    (hma : maOrder W = pref ++ [sv, tv]) (hst : sv ≠ tv)
    (hm_succ : l + 1 = m) (hk : m = (q + 1) + 2) (hl_q : l = q + 2) :
    let tv' : Fin (l + 1) := tv.cast hm_succ.symm
    let sv' : Fin (l + 1) := sv.cast hm_succ.symm
    let hst' : sv' ≠ tv' := fun h => hst (by simpa [sv', tv', Fin.ext_iff] using h)
    let W' : Fin l → Fin l → ℕ :=
      contractMatrix (fun i j => W (i.cast hm_succ) (j.cast hm_succ)) sv' tv'
    let part' : Fin n → Fin l :=
      contractPart (fun v => (part v).cast hm_succ.symm) sv' tv' hst'
    run (q + 1) (fun i j => W (i.cast hk.symm) (j.cast hk.symm)) (fun v => (part v).cast hk) =
      chooseCut ⟨pullbackCut part {tv}, rowDeg W tv⟩
        (run q (fun i j => W' (i.cast hl_q.symm) (j.cast hl_q.symm))
          (fun v => (part' v).cast hl_q)) := by
  subst hl_q hm_succ
  dsimp only [Fin.cast_refl]
  exact run_succ W part hma hst

private theorem run_congr_step {n k₁ k₂ m : ℕ} (hk : k₁ = k₂) (hm1 : m = k₁ + 2)
    (hm2 : m = k₂ + 2) (W : Fin m → Fin m → ℕ) (part : Fin n → Fin m) :
    run k₁ (fun i j => W (i.cast hm1.symm) (j.cast hm1.symm)) (fun v => (part v).cast hm1) =
      run k₂ (fun i j => W (i.cast hm2.symm) (j.cast hm2.symm)) (fun v => (part v).cast hm2) := by
  subst hk
  rfl

private theorem phase_run_zero {n m : ℕ}
    (W : Fin m → Fin m → ℕ) (part : Fin n → Fin m)
    {pref : List (Fin m)} {sv tv : Fin m}
    (hma : maOrder W = pref ++ [sv, tv]) (hm2 : m = 2) :
    run 0 (fun i j : Fin 2 => W (i.cast hm2.symm) (j.cast hm2.symm))
      (fun v => (part v).cast hm2) = ⟨pullbackCut part {tv}, rowDeg W tv⟩ := by
  subst hm2
  rw [maOrder_fin_two W] at hma
  have hlen : 2 = pref.length + 2 := by simpa using congrArg List.length hma
  obtain rfl : pref = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp only [List.nil_append, List.cons.injEq, and_true] at hma
  obtain ⟨-, htv⟩ := hma
  subst htv
  rw [run_zero]
  rfl

/-- The output buffer holds the cut `b`: its weight at `outBase + 1`, then its side indicator. -/
private def BestHeld {n : ℕ} (ws : ℕ) (s : Memory.State) (b : CutResult n) : Prop :=
  s.mem (outBase ws n + 1) = b.weight ∧
    ∀ v : Fin n, s.mem (outBase ws n + 2 + v.val) = if v ∈ b.side then 1 else 0

/-- The better of an optional earlier cut and a new cut `c`, as the phase loop keeps it. -/
@[local grind =]
private def chooseOpt {n : ℕ} (o : Option (CutResult n)) (c : CutResult n) : CutResult n :=
  o.elim c (chooseCut · c)

private theorem chooseOpt_chooseCut {n : ℕ} (o : Option (CutResult n)) (a b : CutResult n) :
    chooseOpt o (chooseCut a b) = chooseCut (chooseOpt o a) b := by
  cases o <;> grind

/-- The phase registers and the output buffer record the optional best cut so far. -/
private def BestInv {n : ℕ} (ws : ℕ) (st : ℕ × ℕ) (s : Memory.State) :
    Option (CutResult n) → Prop
  | none => st.1 = 0
  | some b => st.1 = 1 ∧ st.2 = b.weight ∧ BestHeld ws s b

private theorem chooseOpt_ite {n : ℕ} {o : Option (CutResult n)} (c : CutResult n) {ws : ℕ}
    {st : ℕ × ℕ} {s : Memory.State} (h : BestInv ws st s o) :
    (st.1 = 0 ∨ c.weight ≤ st.2 → chooseOpt o c = c) ∧
      (¬(st.1 = 0 ∨ c.weight ≤ st.2) → ∃ b, o = some b ∧ st.2 = b.weight ∧
        BestHeld ws s b ∧ chooseOpt o c = b) := by
  rcases o with _ | b <;> grind [BestInv]

/-- Invariant before phase `p`: memory is well-formed and holds a contraction `W` of `W₀` with its
supervertex map, the registers and output buffer hold the optional best cut so far, and that cut
combined with the remaining `run` is `stoerWagner W₀`; after the last phase the output buffer holds
`stoerWagner W₀`. -/
private def PhaseInv {w n : ℕ} (ws fr₀ : ℕ) (W₀ : Fin n → Fin n → ℕ)
    (p : ℕ) (st : ℕ × ℕ) (s : Memory.State) : Prop :=
  Memory.WellFormed w s ∧ s.frontier = fr₀ ∧ s.mem (outBase ws n) = n + 1 ∧
    ((p < n - 1 ∧
        ∃ (best : Option (CutResult n)) (W : Fin (n - p) → Fin (n - p) → ℕ)
          (part : Fin n → Fin (n - p)) (hk : n - p = (n - 2 - p) + 2),
          IsContractionOf W₀ part W ∧
          totalDoubledWeight W ≤ totalDoubledWeight W₀ ∧
          (∀ i j : Fin (n - p), s.mem (matBase ws + i.val * n + j.val) = W i j) ∧
          (∀ v : Fin n, s.mem (partBase ws n + v.val) = (part v).val) ∧
          BestInv ws st s best ∧
          chooseOpt best (run (n - 2 - p) (fun i j => W (i.cast hk.symm) (j.cast hk.symm))
            (fun v => (part v).cast hk)) = stoerWagner W₀) ∨
     (p = n - 1 ∧ BestHeld ws s (stoerWagner W₀)))

private theorem phaseContract_spec {w n ws p m newBestW : ℕ}
    {W₀ : Fin n → Fin n → ℕ} {W : Fin m → Fin m → ℕ} {part : Fin n → Fin m}
    {pref : List (Fin m)} {sv tv : Fin m} {best : Option (CutResult n)}
    (hgt2 : 2 < m) (hm_eq : m = n - p) (hk : m = (n - 2 - p) + 2) (hmn : m ≤ n)
    (hC : IsContractionOf W₀ part W) (htotW : totalDoubledWeight W ≤ totalDoubledWeight W₀)
    (hma_eq : maOrder W = pref ++ [sv, tv]) (hst_ne : sv ≠ tv)
    (hfit_top : Fits w (ws + wsSize n)) (hfit_tot : Fits w (totalDoubledWeight W₀))
    (s3 : Memory.State) (hwf3 : Memory.WellFormed w s3) (hf : ws + wsSize n ≤ s3.frontier)
    (hs3_outl : s3.mem (outBase ws n) = n + 1)
    (hnbW : newBestW = (chooseOpt best ⟨pullbackCut part {tv}, rowDeg W tv⟩).weight)
    (hs3_best : BestHeld ws s3 (chooseOpt best ⟨pullbackCut part {tv}, rowDeg W tv⟩))
    (hs3_mat : ∀ i j : Fin m, s3.mem (matBase ws + i.val * n + j.val) = W i j)
    (hs3_part : ∀ v : Fin n, s3.mem (partBase ws n + v.val) = (part v).val)
    (hrun : chooseOpt best (run (n - 2 - p) (fun i j => W (i.cast hk.symm) (j.cast hk.symm))
      (fun v => (part v).cast hk)) = stoerWagner W₀) :
    let mb := matBase ws
    let pb := partBase ws n
    let lastIdx := m - 1
    let prog : Memory.Prog (ℕ × ℕ) := do
      forRangeProg mergeBody (mb, n, sv.val, tv.val) m
      compactIfProg mb n lastIdx tv.val
      forRangeProg contractPartBody (pb, lastIdx, sv.val, tv.val) n
      pure (1, newBestW)
    Memory.FramedTriple w s3 prog (6 * m + 3 * lastIdx + 2 * n)
      (Set.Ico mb (outBase ws n + n + 2))
      fun st t => PhaseInv (w := w) ws t.frontier W₀ (p + 1) st t := by
  have hmn_sq : m * n ≤ n * n := Nat.mul_le_mul_right n hmn
  have hW : IsMultigraph W := hC.multigraph
  have hfit_W : Fits w (totalDoubledWeight W) := hfit_tot.of_le htotW
  let lastIdx := m - 1
  have hm_succ : lastIdx + 1 = m := by omega
  obtain ⟨_, s4, -, -, hmerge_eq, hmod4, hs4_mat, hwf4⟩ :=
    ((mergeRowColProg_spec (matBase ws) n m hW hst_ne hmn s3
      (by region_omega) hfit_W hs3_mat).wellFormed hwf3).exists_eq
  let M : Fin (lastIdx + 1) → Fin (lastIdx + 1) → ℕ :=
    fun i j => mergePair W sv tv (i.cast hm_succ) (j.cast hm_succ)
  have hM_fit (i j : Fin (lastIdx + 1)) : Fits w (M i j) := by
    dsimp only [M, mergePair]
    split_ifs
    · exact fits_zero w
    · exact hfit_W.of_le (add_entry_le_totalDoubledWeight hst_ne _)
    · exact hW.1 _ sv ▸ hW.1 _ tv ▸ hfit_W.of_le (add_entry_le_totalDoubledWeight hst_ne _)
    · exact hfit_W.of_le (entry_le_totalDoubledWeight W _ _)
  let tv' : Fin (lastIdx + 1) := tv.cast hm_succ.symm
  let sv' : Fin (lastIdx + 1) := sv.cast hm_succ.symm
  have hst' : sv' ≠ tv' := fun h => hst_ne (by simpa [sv', tv', Fin.ext_iff] using h)
  let W' : Fin lastIdx → Fin lastIdx → ℕ :=
    contractMatrix (fun i j => W (i.cast hm_succ) (j.cast hm_succ)) sv' tv'
  let part' : Fin n → Fin lastIdx := contractPart (fun v => (part v).cast hm_succ.symm) sv' tv' hst'
  obtain ⟨_, s5, -, -, hcomp_eq, hmod5, hs5_mat, hwf5⟩ :=
    ((((compactIfProg_spec (matBase ws) n lastIdx
        ⟨fun _ _ => (isMultigraph_mergePair hW sv tv).1 _ _,
          fun _ => (isMultigraph_mergePair hW sv tv).2 _⟩
        tv' (by omega) s4 (by rw [hm_succ]; have := hmod4.1; region_omega) hM_fit
        fun i j => by simpa [M] using hs4_mat (i.cast hm_succ) (j.cast hm_succ)).frame_mono
      (Set.Ico_subset_Ico_right (by rw [hm_succ]))).mono
      (Q' := fun _ t => ∀ i j : Fin lastIdx, t.mem (matBase ws + i.val * n + j.val) = W' i j)
      le_rfl fun _ _ h i j => by
        simpa [W', contractMatrix, M, mergePair, sv', tv', Fin.ext_iff] using h i j).wellFormed
      hwf4).exists_eq
  have hmod35 := hmod4.union hmod5
  have hs5_fr := hmod35.1
  obtain ⟨_, s6, -, -, hcp_eq, hmod6, hs6_part, hwf6⟩ :=
    ((contractPartProg_spec (partBase ws n) n lastIdx (fun v => (part v).cast hm_succ.symm) hst' s5
      (by region_omega) (by region_omega)
      fun v => (hmod35.2 _ (by region_omega) (by region_omega)).trans (hs3_part v)).wellFormed
      hwf5).exists_eq
  have hmod36 := hmod35.union hmod6
  have hC_cast := isContractionOf_cast hm_succ.symm hC
  have htotW' : totalDoubledWeight W' ≤ totalDoubledWeight W₀ := by
    have hdec := totalDoubledWeight_contractMatrix hC_cast.multigraph hst'
    rw [totalDoubledWeight_cast hm_succ.symm W] at hdec
    dsimp only [W'] at hdec ⊢
    omega
  framed_walk
  have hlast_eq : lastIdx = n - (p + 1) := by omega
  have hk' : n - (p + 1) = (n - 2 - (p + 1)) + 2 := by omega
  refine ⟨hwf6, rfl, (hmod36.2 _ (by region_omega) (by region_omega)).trans hs3_outl,
    Or.inl ⟨by omega, some _, fun i j => W' (i.cast hlast_eq.symm) (j.cast hlast_eq.symm),
      fun v => (part' v).cast hlast_eq, hk',
      isContractionOf_cast hlast_eq (isContractionOf_contract hC_cast hst'),
      by rw [totalDoubledWeight_cast hlast_eq W']; exact htotW',
      fun i j => by
        have := cell_lt_mul (m := n) le_rfl (by omega : i.val < n) (by omega : j.val < n)
        exact (hmod6.2 _ (by region_omega) (by region_omega)).trans
          (hs5_mat (i.cast hlast_eq.symm) (j.cast hlast_eq.symm)),
      fun v => by simpa using hs6_part v,
      ⟨rfl, hnbW, (hmod36.2 _ (by region_omega) (by region_omega)).trans hs3_best.1,
        fun v => (hmod36.2 _ (by region_omega) (by region_omega)).trans (hs3_best.2 v)⟩, ?_⟩⟩
  rw [← hrun, run_congr_step (by omega) hk (by omega : m = ((n - 2 - (p + 1)) + 1) + 2) W part,
    phase_run_step W part hma_eq hst_ne hm_succ (by omega) (by omega), chooseOpt_chooseCut]
  rfl

private theorem phaseStep_spec {w n ws : ℕ} (hn : 2 ≤ n) {W₀ : Fin n → Fin n → ℕ}
    (hfit_top : Fits w (ws + wsSize n)) (hfit4 : Fits w 4)
    (hfit_tot : Fits w (totalDoubledWeight W₀))
    (p : ℕ) (hp : p < n - 1) (st : ℕ × ℕ) (s : Memory.State)
    (hf : ws + wsSize n ≤ s.frontier) (hinv : PhaseInv (w := w) ws s.frontier W₀ p st s) :
    Memory.FramedTriple w s (phaseBody (((n, ws), p), st)) (23 * n ^ 2)
      (Set.Ico (matBase ws) (outBase ws n + n + 2))
      fun st' t => PhaseInv (w := w) ws t.frontier W₀ (p + 1) st' t := by
  rcases st with ⟨hasBest, bestWeight⟩
  obtain ⟨hwf, -, hout_l, hbranch⟩ := hinv
  obtain ⟨-, best, W, part, hk, hC, htotW, hmat, hpart, hbest, hrun⟩ :=
    hbranch.resolve_right fun h => absurd h.1 (by omega)
  have hfit_W := hfit_tot.of_le htotW
  have hmn : n - p ≤ n := Nat.sub_le n p
  have hmn_sq : (n - p) * n ≤ n * n := Nat.mul_le_mul_right n hmn
  obtain ⟨_, s1, -, -, hfk_eq, hmod1, hs1_fr, hwf1, hs1_ku⟩ :=
    (fillConstProg_spec hwf (fits_zero w) (by region_omega)
      (by region_omega : keyBase ws n + 2 * n ≤ s.frontier)).exists_eq
  obtain ⟨⟨prev, last, lastKey⟩, s2, -, -, hord_eq, hmod2, ⟨pref, sv, tv, hma_eq, hst_ne,
      hord_prev, hord_last, hord_key⟩, hwf2⟩ :=
    ((maOrderProg_spec (matBase ws) (keyBase ws n) (usedBase ws n) n (n - p) (by omega)
        hC.multigraph hmn s1 (by region_omega) (by region_omega) (by region_omega)
        (by region_omega) (by region_omega) (by fits) hfit_W
        (fun i j => by
          have := cell_lt_mul hmn i.isLt j.isLt
          exact (hmod1.2 _ (by region_omega) (by region_omega)).trans (hmat i j))
        fun i hi => ⟨hs1_ku i (by omega), by
          rw [show usedBase ws n + i = keyBase ws n + (n + i) by wram_omega]
          exact hs1_ku (n + i) (by omega)⟩).wellFormed hwf1).exists_eq
  dsimp only at hord_prev hord_last hord_key
  subst hord_prev hord_last hord_key
  have hmod12 := hmod1.union hmod2
  have hs2_fr := hmod12.1
  let phase : CutResult n := ⟨pullbackCut part {tv}, rowDeg W tv⟩
  obtain ⟨newBestW, s3, -, -, hupd_eq, hmod3, ⟨hres3, hs3_best⟩, hwf3⟩ :=
    ((show Memory.FramedTriple w s2
        (updateBestProg (partBase ws n) (outBase ws n) n tv.val (rowDeg W tv) hasBest bestWeight)
        (2 * n + 1) (Set.Ico (outBase ws n + 1) (outBase ws n + 2 + n)) fun r t =>
          r = (chooseOpt best phase).weight ∧ BestHeld ws t (chooseOpt best phase) from by
      unfold updateBestProg
      refine Memory.FramedTriple.ite (fun hcond => ?_) (fun hcond => ?_)
      · have hkey_fit : Fits w (rowDeg W tv) := hfit_W.of_le (rowDeg_le_totalDoubledWeight W tv)
        obtain ⟨_, _, -, -, hws_eq, hmodw, hside⟩ :=
          (writeSideProg_spec (w := w) (partBase ws n) (outBase ws n + 2) tv.val n
            ⟨Function.update s2.mem (outBase ws n + 1) (rowDeg W tv), s2.frontier⟩
            (by region_omega) (by region_omega) (by region_omega) (by fits)).exists_eq
        rw [(chooseOpt_ite phase hbest).1 hcond]
        framed_walk
        refine ⟨rfl,
          (hmodw.2 _ (by region_omega) (by region_omega)).trans (Function.update_self _ _ _),
          fun v => ?_⟩
        rw [hside v.val v.isLt]
        have hne : partBase ws n + v.val ≠ outBase ws n + 1 := by region_omega
        simp only [Function.update_of_ne hne,
          (hmod12.2 _ (by region_omega) (by region_omega)).trans (hpart v),
          phase, mem_pullbackCut, Finset.mem_singleton, Fin.ext_iff]
      · obtain ⟨b, rfl, hbw, hheld, hch⟩ := (chooseOpt_ite phase hbest).2 hcond
        rw [hch]
        exact Memory.FramedTriple.pure ⟨hbw,
          (hmod12.2 _ (by region_omega) (by region_omega)).trans hheld.1,
          fun v => (hmod12.2 _ (by region_omega) (by region_omega)).trans (hheld.2 v)⟩).wellFormed
      hwf2).exists_eq
  have hmod123 := hmod12.union hmod3
  have hs3_outl : s3.mem (outBase ws n) = n + 1 :=
    (hmod123.2 _ (by region_omega) (by region_omega)).trans hout_l
  unfold phaseBody
  dsimp only
  refine (Memory.FramedTriple.read_bind (by region_omega)
    (Memory.FramedTriple.call_eq hfk_eq (by region_omega)
      (Memory.FramedTriple.call_eq hord_eq (by region_omega)
        (Memory.FramedTriple.call_eq hupd_eq (by region_omega)
          (Memory.FramedTriple.ite
            (fun hgt2 => phaseContract_spec hgt2 rfl hk hmn hC htotW hma_eq hst_ne
              hfit_top hfit_tot s3 hwf3 (hf.trans hmod123.1) hs3_outl hres3 hs3_best
              (fun i j => by
                have := cell_lt_mul hmn i.isLt j.isLt
                exact (hmod123.2 _ (by region_omega) (by region_omega)).trans (hmat i j))
              (fun v => (hmod123.2 _ (by region_omega) (by region_omega)).trans (hpart v)) hrun)
            fun hgt2 => ?_))))).mono
    (by nlinarith only [hn, hmn, show n - p - 1 ≤ n by omega]) fun _ _ => id
  have hm2 : n - p = 2 := by region_omega
  refine Memory.FramedTriple.pure ⟨hwf3, rfl, hs3_outl, Or.inr ⟨by region_omega, ?_⟩⟩
  rw [← hrun, run_congr_step (by region_omega : n - 2 - p = 0) hk hm2 W part,
    phase_run_zero W part hma_eq hm2]
  exact hs3_best

private theorem phasesLoop_spec {w n ws : ℕ} (hn : 2 ≤ n) {W₀ : Fin n → Fin n → ℕ}
    (hW₀ : IsMultigraph W₀) (s₀ : Memory.State) (hwf₀ : Memory.WellFormed w s₀)
    (hf : ws + wsSize n ≤ s₀.frontier) (hfit_top : Fits w (ws + wsSize n)) (hfit4 : Fits w 4)
    (hfit_tot : Fits w (totalDoubledWeight W₀))
    (hout_len : s₀.mem (outBase ws n) = n + 1)
    (hmat₀ : ∀ i j : Fin n, s₀.mem (matBase ws + i.val * n + j.val) = W₀ i j)
    (hpart₀ : ∀ v : Fin n, s₀.mem (partBase ws n + v.val) = v.val) :
    Memory.FramedTriple w s₀ (forRangeFoldProg phaseBody (n, ws) (n - 1) (0, 0))
      ((23 * n ^ 2) * (n - 1)) (Set.Ico (matBase ws) (outBase ws n + n + 2)) fun _ t =>
        t.mem (outBase ws n) = n + 1 ∧
        t.mem (outBase ws n + 1) = (stoerWagner W₀).weight ∧
        ∀ v : Fin n, t.mem (outBase ws n + 2 + v.val) =
          if v ∈ (stoerWagner W₀).side then 1 else 0 := by
  have hk : n - 0 = (n - 2 - 0) + 2 := by omega
  have hrun : run (n - 2 - 0) (fun i j => W₀ (i.cast hk.symm) (j.cast hk.symm))
      (fun v => v.cast hk) = stoerWagner W₀ := by
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
    rfl
  exact forRangeFoldProg_framed_triple (fun p st t => PhaseInv (w := w) ws t.frontier W₀ p st t)
    ⟨hwf₀, rfl, hout_len, Or.inl ⟨by omega, none, W₀, id, hk, isContractionOf_id hW₀, le_rfl,
      hmat₀, hpart₀, rfl, hrun⟩⟩
    (fun p hp st t hinv hm =>
      phaseStep_spec hn hfit_top hfit4 hfit_tot p hp st t (hf.trans hm.1) hinv)
    fun _ _ ⟨_, _, hout_e, hbranch_e⟩ _ => by
      obtain ⟨-, hheld⟩ := hbranch_e.resolve_left fun h => absurd h.1 (by omega)
      exact ⟨hout_e, hheld⟩

private theorem stoerWagnerProg_spec {w : ℕ} (I : StoerWagnerInput)
    (hwb : Fits w I.wordBound) (hin : InputFits w I.encode) :
    StoerWagnerProgSafe w I.n (Memory.State.init I.encode) ∧
      Memory.FramedTriple w (Memory.State.init I.encode) (stoerWagnerProg I.n)
        (26 * (I.n + 1) ^ 3) Set.univ fun r t =>
          outputList t.mem r = I.expectedOutput ∧ Fits w (r + I.expectedOutput.length) := by
  rcases I with ⟨n, W, hW⟩
  let I : StoerWagnerInput := ⟨n, W, hW⟩
  have hwsb : Fits w (workspaceBound n) := hwb.of_le (le_max_left _ _)
  have htot : Fits w (totalDoubledWeight W) := hwb.of_le (le_max_right _ _)
  set s₀ := Memory.State.init I.encode
  have hws_eq : s₀.frontier = 2 + n * n := by
    change I.encode.length + 1 = _
    simp only [I, StoerWagnerInput.encode, List.length_cons, Karger.length_flattenMatrix]
    omega
  have hfit_top : Fits w (s₀.frontier + wsSize n) :=
    hws_eq ▸ hwsb.of_le (by dsimp only [wsSize, workspaceBound]; nlinarith)
  have hfit4 : Fits w 4 := hwsb.of_le (by dsimp only [workspaceBound]; omega)
  have hwf₀ : Memory.WellFormed w s₀ :=
    Memory.wellFormed_init hin (by change Fits w s₀.frontier; region_omega)
  have hfit_ob_len : Fits w (outBase s₀.frontier n + I.expectedOutput.length) := by
    simp only [I, StoerWagnerInput.expectedOutput, List.length_cons, List.length_map,
      List.length_finRange]
    region_omega
  have hpos : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) (Nat.succ_pos _)
  refine ⟨⟨hfit_top, hfit4, by dsimp only [I]; omega⟩, ?_⟩
  by_cases hn2 : n < 2
  · unfold stoerWagnerProg
    simp only [hn2, ↓reduceIte]
    framed_triple
    · rename_i hn1
      subst hn1
      refine ⟨?_, hfit_ob_len⟩
      simp only [StoerWagnerInput.expectedOutput, stoerWagner, List.finRange_succ,
        List.finRange_zero, List.map_cons, List.map_nil, Finset.notMem_empty, ↓reduceIte]
      refine outputList_eq_iff.mpr ⟨by grind [Function.update_apply], fun ⟨i, hi⟩ => ?_⟩
      rcases i with _ | _ | i <;> grind [Block.read, Function.update_apply]
    · rename_i hn1
      obtain rfl : n = 0 := by omega
      refine ⟨?_, hfit_ob_len⟩
      simp only [StoerWagnerInput.expectedOutput, stoerWagner, List.finRange_zero, List.map_nil]
      refine outputList_eq_iff.mpr ⟨by grind [Function.update_apply], fun ⟨i, hi⟩ => ?_⟩
      rcases i with _ | i <;> grind [Block.read, Function.update_apply]
  · have hge2 : 2 ≤ n := Nat.le_of_not_lt hn2
    let s1 : Memory.State :=
      ⟨Function.update s₀.mem (outBase s₀.frontier n) (n + 1), s₀.frontier + wsSize n⟩
    have hwf1 : Memory.WellFormed w s1 :=
      (hwf₀.step (o := .allocDirty (wsSize n)) hfit_top).step
        (o := .write (outBase s₀.frontier n) (n + 1))
        ⟨by
          change outBase s₀.frontier n < s₀.frontier + wsSize n
          wram_omega,
          hfit_top.of_le (by wram_omega)⟩
    have hs1_mat (i j : Fin n) : s1.mem (2 + (i.val * n + j.val)) = W i j := by
      have := cell_lt_mul (m := n) le_rfl i.isLt j.isLt
      rw [show s1.mem _ = s₀.mem _ from Function.update_of_ne (by region_omega) _ _]
      change (Data.init (r := 0) (n :: Karger.flattenMatrix W)).mem _ = W i j
      simpa [add_assoc] using Karger.holdsMatrix_init_single (r := 0) W i j
    obtain ⟨_, s2, -, -, hcp_eq, hmod2, hs2_mat, hwf2⟩ :=
      ((Memory.FramedTriple.copy (w := w) (s := s1) (src := 2) (dst := matBase s₀.frontier)
        (n := n * n) (Or.inl (by region_omega)) (by region_omega) (by region_omega)
        (fun i hi => by
          have hidx : (i / n) * n + i % n = i := by simpa [Nat.mul_comm] using Nat.div_add_mod i n
          exact (hidx ▸ hs1_mat ⟨i / n, Nat.div_lt_of_lt_mul hi⟩ ⟨i % n, Nat.mod_lt _ (by omega)⟩) ▸
            htot.of_le (entry_le_totalDoubledWeight W _ _))
        (Q := fun _ t => ∀ i < n * n, t.mem (matBase s₀.frontier + i) = s1.mem (2 + i))
        fun i hi => ArrayCopy.copyPrefix_read hi).wellFormed hwf1).exists_eq
    have hs2_fr := hmod2.1
    obtain ⟨_, s3, -, -, hip_eq, hmod3, hs3_part, hwf3⟩ :=
      ((initPartProg_spec (w := w) (partBase s₀.frontier n) n s2
        (by region_omega) (by region_omega)).wellFormed hwf2).exists_eq
    have hmod23 := hmod2.union hmod3
    obtain ⟨_, s4, -, -, hph_eq, -, hob_len, hob_w, hob_side⟩ :=
      (phasesLoop_spec hge2 hW s3 hwf3 hmod23.1 hfit_top hfit4 htot
        ((hmod23.2 _ (by region_omega) (by region_omega)).trans (Function.update_self _ _ _))
        (fun i j => by
          have := cell_lt_mul (m := n) le_rfl i.isLt j.isLt
          rw [hmod3.2 _ (by region_omega) (by region_omega), add_assoc, hs2_mat _ this, hs1_mat])
        hs3_part).exists_eq
    have hcube : 23 * n ^ 2 * (n - 1) ≤ 23 * n ^ 3 :=
      (Nat.mul_le_mul_left (23 * n ^ 2) (Nat.sub_le n 1)).trans (by rw [mul_assoc, ← pow_succ])
    unfold stoerWagnerProg
    simp only [hn2, ↓reduceIte]
    framed_triple
    · refine ⟨outputList_eq_iff.mpr ⟨by simpa [I, StoerWagnerInput.expectedOutput] using hob_len,
          fun ⟨i, hlt⟩ => ?_⟩, hfit_ob_len⟩
      rcases i with _ | v
      · simpa [Block.read, I, StoerWagnerInput.expectedOutput] using hob_w
      · simp only [StoerWagnerInput.expectedOutput, List.length_cons, List.length_map,
          List.length_finRange] at hlt
        change s4.mem (outBase s₀.frontier n + 1 + (v + 1)) = _
        rw [show outBase s₀.frontier n + 1 + (v + 1) = outBase s₀.frontier n + 2 + v by wram_omega]
        simpa [StoerWagnerInput.expectedOutput] using hob_side ⟨v, by omega⟩
    · nlinarith only [hpos, hcube]

/-! ### Main `O(n³)` Word-RAM running-time theorem -/

public section

/-- **Stoer–Wagner global minimum cut on the Word-RAM (`O(n³)`):**
There is a single uniform deterministic width-blind standard-basis Word-RAM program
(`Program .standard r`, `¬prog.ReadsWidth`) that, on input
`I.encode = I.n :: Karger.flattenMatrix I.W`
for any weighted multigraph `I : StoerWagnerInput` at any word width `w` satisfying
`Fits w I.wordBound` (i.e., `I.wordBound < 2 ^ w`, where
`I.wordBound = max (workspaceBound I.n) (totalDoubledWeight I.W)` bounds all word values and
addresses, so a bit width `w` of order `log (I.n + 2) + log (totalDoubledWeight I.W + 2)` suffices),
outputs `I.expectedOutput` within `C * (I.n + 1) ^ 3` instructions (`Program.ComputesListInTime`).
For all `2 ≤ I.n`, `StoerWagnerInput.expectedOutput_spec` identifies this output with a non-trivial
global minimum cut and its weight `minCut I.W`. -/
theorem exists_stoerWagner_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      prog.ComputesListInTime (fun _ I => I.encode) (fun I _ => C * (I.n + 1) ^ 3)
        (fun I w => Fits w I.wordBound) StoerWagnerInput.expectedOutput := by
  obtain ⟨r, C, pc, prog, hnw, frontier, _, run⟩ :=
    stoerWagnerProg_realizes.exists_standard_basis_init_program_state_from_words 0
  refine ⟨r, 27 * C + 1, prog, hnw, fun I w hwb hin_fits => ?_⟩
  have hwsb : Fits w (workspaceBound I.n) := hwb.of_le (le_max_left _ _)
  have hfit_len : Fits w (I.encode.length + 1) := by
    simp only [StoerWagnerInput.encode, List.length_cons, Karger.length_flattenMatrix]
    exact hwsb.of_le (by dsimp only [workspaceBound]; nlinarith)
  have hspec := stoerWagnerProg_spec I hwb hin_fits
  have hlayout : ∀ j : Fin 1, I.encode.getD j.val 0 = wordWords I.n j := by
    rintro ⟨_ | _, h⟩
    · rfl
    · omega
  have hk : 1 ≤ I.encode.length := by simp [StoerWagnerInput.encode]
  obtain ⟨y, t, hr, hhalt, hm, _, hcost⟩ :=
    run w I.n I.encode hlayout hk hfit_len hin_fits hspec.1 hspec.2.validHistory
  have hymem : y.mem = ((Memory.spec w).clientState (Memory.State.init I.encode)
      (stoerWagnerProg I.n)).mem := congrArg Memory.State.mem hm
  refine ⟨t + 1, ⟨⟨pc, y⟩, t, _, hr, hhalt, hymem ▸ hspec.2.post.1, hspec.2.post.2, rfl⟩, ?_⟩
  have hmc := (framedTriple_iff_realization.mp hspec.2).2.1
  have hpos : 1 ≤ (I.n + 1) ^ 3 := Nat.one_le_pow 3 (I.n + 1) (Nat.succ_pos _)
  have hpoly : memoryCost (stoerWagnerProg I.n) (Memory.State.init I.encode) + 0 + 1 ≤
      27 * (I.n + 1) ^ 3 := by omega
  have hmul := Nat.mul_le_mul_left C hpoly
  nlinarith only [hcost, hmul, hpos]

end

end Cslib.Algorithms.WordRAM.StoerWagner
