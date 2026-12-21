/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.GomoryHu.Gusfield
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
public import CslibFrontier.Algorithms.WordRAM.Karger.Contract
public import CslibFrontier.Computability.WordRAM.Time
public import CslibFrontier.Foundations.Combinatorics.WeightedCut.MinCutBetween
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Spec
import CslibFrontier.Computability.WordRAM.Realization.ArrayFill
import CslibFrontier.Computability.WordRAM.Realization.ArrayScan
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Gomory–Hu trees on the Word-RAM

Gusfield's algorithm ([Gusfield1990]) as one uniform flat program over
`Cslib.WordRAM.Basis.exact`, with the dense Edmonds–Karp solver
`Cslib.Algorithms.WordRAM.EdmondsKarp.ekProg` ([EdmondsKarp1972]) as its maximum flow subroutine.
`Basis.exact` supplies the unit-cost multiplication used for the row-major addresses
`3 + u * n + v` of the `n × n` weight matrix and of the flow matrix of the subroutine.

## Overview

The input `encodeInput W r = n :: r :: flattenMatrix W` places `n` at address `1`, the root `r` at
address `2` and `W u v` at `3 + u * n + v`. The program allocates the workspace up to
`ghWorkspace n = 3 + 2 * n ^ 2 + 4 * n`: the parent array at `parAddr n u = 3 + n * n + u`, the
weight array at `wtAddr n u = 3 + n * n + n + u`, and the scratch area of `ekProg` after them. It
then

1. scans the matrix for its maximum entry `M`, the capacity bound given to `ekProg`;
2. starts from the star centred at `r`, with weight `0` everywhere;
3. for `s = 0, …, n - 1` other than `r`, with `t` the current parent of `s`: runs `ekProg` on
   `(s, t)`, whose final breadth-first search marks the `s`-side `X` of a minimum `s`–`t` cut;
   re-hangs below `s` every other vertex with parent `t` in `X`; and if the parent of `t` lies in
   `X`, lets `s` take the place of `t`. The tree-edge weights are updated from the flow value as
   in `Cslib.Algorithms.Lean.GomoryHu.gusfieldStepWeight`.

Each step costs `ekCost n + O(n)` memory operations, `O(n ^ 5)`, so the program halts within
`C * (n + 1) ^ 6` instructions. This is the `O(n ^ 6)` bound of Gusfield's algorithm with dense
Edmonds–Karp, formerly stated with `TimeM` annotations, now proved for a machine.

Correctness is transferred from `Cslib.Algorithms.Lean.GomoryHu.gusfieldWithWeights_spec`, which
accepts any oracle returning minimum cuts: after `k` steps the arrays hold
`gusfieldWeightLoop C val r` run on the first `k` vertices, for oracles `C` and `val` that agree
with the machine at every pair it queried. The machine and `Cslib.Algorithms.Lean.GomoryHu.gomoryHu`
may return different minimum cuts, and hence different trees.

## Main definitions

* `Cslib.Algorithms.WordRAM.GomoryHu.encodeInput`: the input word list `n :: r :: flattenMatrix W`.
* `Cslib.Algorithms.WordRAM.GomoryHu.parAddr`, `Cslib.Algorithms.WordRAM.GomoryHu.wtAddr`,
  `Cslib.Algorithms.WordRAM.GomoryHu.ghWorkspace`: the output addresses and the memory frontier.

## Main results

* `Cslib.Algorithms.WordRAM.GomoryHu.exists_gomoryHu_program`: one program over `Basis.exact`
  halts within `C * (n + 1) ^ 6` instructions on every weighted multigraph `W` on `Fin n` with
  entries at most `B` and every root `r`, at every word width fitting `ghWorkspace n` and
  `ekBound n B`, leaving in memory a parent function rooted at `r` whose parent graph is a
  Gomory–Hu tree of `W`, together with the minimum cut weight `minCutBetween W u (p u)` of every
  tree edge.

## Limitations

The weights are natural numbers, and the word width must hold `ekBound n B`, a bound on the cut
sums and flow updates of the subroutine.

## References

* [Gusfield1990]
* [EdmondsKarp1972]
-/

public section

namespace Cslib.Algorithms.WordRAM.GomoryHu

open Cslib.Algorithms.Lean.GomoryHu Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut SimpleGraph
open Cslib.Algorithms.WordRAM.EdmondsKarp Cslib.Algorithms.WordRAM.Karger
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ### Input encoding and layout -/

/-- Word-RAM input `n :: r :: flattenMatrix W`: the number of vertices, the root, and the weight
matrix in row-major order, so that `W u v` is the input word at memory address `3 + u * n + v`. -/
@[expose] def encodeInput {n : ℕ} (W : Fin n → Fin n → ℕ) (r : Fin n) : List ℕ :=
  n :: r.val :: flattenMatrix W

/-- Address of the parent of `u` in the output tree (`3 + n * n + u`). -/
@[expose] def parAddr (n u : ℕ) : ℕ := 3 + n * n + u

/-- Address of the weight of the tree edge from `u` to its parent (`3 + n * n + n + u`). -/
@[expose] def wtAddr (n u : ℕ) : ℕ := 3 + n * n + n + u

/-- Memory frontier `3 + 2 * (n * n) + 4 * n` of the program: the input, the parent and weight
arrays, and the scratch area of the Edmonds–Karp subroutine. -/
@[expose] def ghWorkspace (n : ℕ) : ℕ := 3 + 2 * (n * n) + 4 * n

private abbrev parBase (n : ℕ) : ℕ := 3 + n * n
private abbrev wtBase (n : ℕ) : ℕ := 3 + n * n + n
private abbrev scrBase (n : ℕ) : ℕ := 3 + n * n + 2 * n
private abbrev distBase (n : ℕ) : ℕ := 3 + n * n + 2 * n + n * n

/-- Words allocated past the input. -/
private abbrev ghScratch (n : ℕ) : ℕ := 2 * n + ekScratch n

/-- Edmonds–Karp context: matrix at `3`, scratch area at `scrBase n`, capacity bound `B`. -/
private abbrev ghCtx (n B : ℕ) : Ctx := ⟨n, 3, scrBase n, B⟩

attribute [local wram_arith] ghWorkspace parBase wtBase scrBase distBase ghScratch ekScratch ekBound

/-! ### Programs -/

/-- One step of the re-hanging scan (`d = (((n, s), t), z)`): re-hang `z` below `s` when
`z ∉ {s, t}`, the parent of `z` is `t`, and `z` was reached by the final search of the
Edmonds–Karp run, that is, lies on the `s`-side of the computed cut. -/
private def rehangStep (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit := do
  let (((n, s), t), z) := d
  let pz ← Memory.read (parBase n + z)
  let dz ← Memory.read (distBase n + z)
  if z ≠ s ∧ z ≠ t ∧ pz = t ∧ dz < n then
    Memory.write (parBase n + z) s
  else
    pure ()

/-- One step of Gusfield's algorithm (`d = ((n, r, B), s)`), skipping the root `r`: with
`t = p s`, compute a minimum `s`–`t` cut `X` with Edmonds–Karp, re-hang the vertices on the
`s`-side with parent `t` below `s`, and if `p t ∈ X`, swap `s` and `t`. The writes at `t` precede
those at `s`, matching `gusfieldStep` and `gusfieldStepWeight`, which give `s` priority. -/
private def ghStep (d : (ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((n, r, B), s) := d
  let _ ← Memory.read 0
  if s = r then pure ()
  else
    let t ← Memory.read (parBase n + s)
    if t < n then
      let v ← ekProg (ghCtx n B, (s, t))
      forRangeProg rehangStep ((n, s), t) n
      let pt ← Memory.read (parBase n + t)
      if pt < n then
        let dpt ← Memory.read (distBase n + pt)
        if dpt < n then
          let wt ← Memory.read (wtBase n + t)
          Memory.write (parBase n + t) s
          Memory.write (parBase n + s) pt
          Memory.write (wtBase n + t) v
          Memory.write (wtBase n + s) wt
        else
          Memory.write (wtBase n + s) v
      else pure ()
    else pure ()

/-- Gusfield's algorithm on `n` vertices with root `r` (`d = (n, r)`): allocate the workspace,
scan the matrix for its maximum entry, start from the star centred at `r` with zero weights, and
process `s = 0, …, n - 1`. -/
private def ghMain (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let (n, r) := d
  let _ ← Memory.alloc (ghScratch n)
  let m ← arrayMaxProg 3 (n * n)
  fillConstProg (parBase n) r n
  fillConstProg (wtBase n) 0 n
  forRangeProg ghStep (n, r, m) n
  pure 0

/-- Gusfield's algorithm on the Word-RAM input `n :: r :: W`. -/
private def ghProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let r ← Memory.read 2
  ghMain (n, r)

/-! ### Realization -/

private theorem rehangStep_realizes :
    Realizes .exact rehangStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (((n, s), _), z) _ => Fits w (ghWorkspace n) ∧ s < n ∧ z < n)
      (fun _ _ => 0) := by
  unfold rehangStep
  realize <;> (obtain ⟨hw, hs, hz⟩ := h; wram_omega)

private theorem ghStep_realizes :
    Realizes .exact ghStep (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((n, _, B), s) _ => Fits w (ghWorkspace n) ∧ Fits w (ekBound n B) ∧ s < n)
      (fun _ _ => 0) := by
  have hRehang := realizes_forRangeProg_stateless
    (pre := fun w (((n, s), _), cnt) _ => cnt = n ∧ Fits w (ghWorkspace n) ∧ s < n)
    rehangStep_realizes
    (fun _ _ => by rw [rehangStep, memoryCost_bind', memoryCost_read]; exact Nat.le_add_right 1 _)
    fun _ ⟨⟨_, _⟩, _⟩ _ _ _ ⟨hcnt, hw, hs⟩ _ hz _ => ⟨hw, hs, hcnt ▸ hz⟩
  unfold ghStep
  realize [ekProg_realizes, hRehang] <;> (
    obtain ⟨hw, hB, hs⟩ := h
    first | omega | wram_omega | exact ⟨by wram_omega, by wram_omega, hB⟩)

private theorem ghMain_realizes :
    Realizes .exact ghMain (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => s.frontier = 3 + d.1 * d.1 ∧ Fits w (ghWorkspace d.1) ∧
        ∃ B, (∀ i < d.1 * d.1, s.mem (3 + i) ≤ B) ∧ Fits w (ekBound d.1 B))
      (fun _ _ => 0) := by
  have hGh := realizes_forRangeProg_stateless
    (pre := fun w ((n, _, B), cnt) _ => cnt = n ∧ Fits w (ghWorkspace n) ∧ Fits w (ekBound n B))
    ghStep_realizes
    (fun _ _ => by rw [ghStep, memoryCost_bind', memoryCost_read]; exact Nat.le_add_right 1 _)
    fun _ ⟨_, _, _⟩ _ _ _ ⟨hcnt, hw, hB⟩ _ hk _ => ⟨hw, hB, hcnt ▸ hk⟩
  unfold ghMain
  realize [realizes_arrayMaxProg, realizes_fillConstProg_of_fits, hGh] <;>
    (obtain ⟨hfr, hw, B, hB, hwB⟩ := h; try wram_omega)
  have hclr : ∀ i < d.1 * d.1, clear s.mem s.frontier (ghScratch d.1) (3 + i) ≤ B := fun i hi => by
    rw [clear_of_not_owns fun h => absurd h.1 (by dsimp only; omega)]
    exact hB i hi
  have hM := (arrayMaxProg_spec (s := ⟨clear s.mem s.frontier (ghScratch d.1),
    s.frontier + ghScratch d.1⟩) hclr).1
  exact hwB.of_le (by unfold ekBound; gcongr)

private theorem ghProg_realizes :
    Realizes .exact ghProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s => s.frontier = 3 + s.mem 1 * s.mem 1 ∧ Fits w (ghWorkspace (s.mem 1)) ∧
        ∃ B, (∀ i < s.mem 1 * s.mem 1, s.mem (3 + i) ≤ B) ∧ Fits w (ekBound (s.mem 1) B))
      (fun _ _ => 0) := by
  unfold ghProg
  realize [ghMain_realizes] <;> (
    obtain ⟨hfr, hw, B, hB, hwB⟩ := h
    first | exact hfr | exact hw | exact ⟨B, hB, hwB⟩ | wram_omega)

/-! ### Gusfield's algorithm on prefixes of the vertex order -/

private theorem gusfieldWeightLoop_append {V β : Type*} [DecidableEq V] (C : V → V → Finset V)
    (val : V → V → β) (r : V) (l : List V) (s : V) (p : V → V) (w : V → β) :
    gusfieldWeightLoop C val r (l ++ [s]) p w =
      if s = r then gusfieldWeightLoop C val r l p w
      else
        ((gusfieldStep (gusfieldWeightLoop C val r l p w).1 s
            (C s ((gusfieldWeightLoop C val r l p w).1 s))),
          gusfieldStepWeight (gusfieldWeightLoop C val r l p w).1
            (gusfieldWeightLoop C val r l p w).2 s
            (C s ((gusfieldWeightLoop C val r l p w).1 s))
            (val s ((gusfieldWeightLoop C val r l p w).1 s))) := by
  induction l generalizing p w with
  | nil => by_cases hs : s = r <;> simp only [List.nil_append, gusfieldWeightLoop, hs, ↓reduceIte]
  | cons x l ih =>
    by_cases hx : x = r <;> simp only [List.cons_append, gusfieldWeightLoop, hx, ↓reduceIte, ih]

private theorem gusfieldWeightLoop_congr {V β : Type*} [DecidableEq V] {C C' : V → V → Finset V}
    {val val' : V → V → β} (r : V) :
    ∀ {l : List V}, (∀ a ∈ l, C a = C' a ∧ val a = val' a) → ∀ p w,
      gusfieldWeightLoop C val r l p w = gusfieldWeightLoop C' val' r l p w
  | [], _, _, _ => rfl
  | x :: l, h, p, w => by
    obtain ⟨hC, hv⟩ := h x (List.mem_cons_self ..)
    have ih := gusfieldWeightLoop_congr r (l := l) fun a ha => h a (List.mem_cons_of_mem x ha)
    by_cases hx : x = r <;> simp only [gusfieldWeightLoop, hx, ↓reduceIte, hC, hv, ih]

/-- The matrix `W` is stored row-major from address `3`. -/
private def MatrixLoaded {n : ℕ} (W : Fin n → Fin n → ℕ) (s : Memory.State) : Prop :=
  ∀ u v : Fin n, s.mem (3 + u.val * n + v.val) = W u v

/-- After processing the first `k` vertices, the parent and weight arrays hold the result of
Gusfield's algorithm on them for some valid cut and value oracles, and every parent lies in the
processed prefix or equals `r`. -/
private def GusfieldAt {n : ℕ} (W : Fin n → Fin n → ℕ) (r : Fin n) (k : ℕ) (s : Memory.State) :
    Prop :=
  ∃ (C : Fin n → Fin n → Finset (Fin n)) (val : Fin n → Fin n → ℕ),
    (∀ a b, a ≠ b → IsMinCutBetween (cutWeight W) a b (C a b)) ∧
    (∀ a b, a ≠ b → val a b = cutWeight W (C a b)) ∧
    let res := gusfieldWeightLoop C val r ((List.finRange n).take k) (fun _ => r) (fun _ => 0)
    (∀ z : Fin n, (res.1 z).val < k ∨ res.1 z = r) ∧
    ∀ z : Fin n, s.mem (parBase n + z.val) = (res.1 z).val ∧ s.mem (wtBase n + z.val) = res.2 z

/-! ### Framed triples for the re-hanging scan, Gusfield step, and main program -/

private theorem rehang_framed {w n s t : ℕ} {st : Memory.State}
    (hfr : ghWorkspace n ≤ st.frontier) (hw : Fits w (ghWorkspace n)) (hs : s < n) :
    Memory.FramedTriple w st (forRangeProg rehangStep ((n, s), t) n) (3 * n)
      (Set.Ico (parBase n) (wtBase n))
      fun () st' => st'.frontier = st.frontier ∧
        ∀ z < n, st'.mem (parBase n + z) =
          if z ≠ s ∧ z ≠ t ∧ st.mem (parBase n + z) = t ∧ st.mem (distBase n + z) < n then s
          else st.mem (parBase n + z) :=
  forRangeProg_framed_triple
    (fun k u => u.frontier = st.frontier ∧ ∀ y < n, u.mem (parBase n + y) =
      if y < k ∧ y ≠ s ∧ y ≠ t ∧ st.mem (parBase n + y) = t ∧ st.mem (distBase n + y) < n
      then s else st.mem (parBase n + y))
    ⟨rfl, fun _ _ => by simp⟩
    (fun k hk u ⟨huf, hup⟩ hmod => by
      have hpk : u.mem (parBase n + k) = st.mem (parBase n + k) := by simpa using hup k hk
      have hdk : u.mem (distBase n + k) = st.mem (distBase n + k) :=
        hmod.2 _ (by wram_omega) (by region_omega)
      rw [rehangStep]
      framed_triple [hpk, hdk]
      all_goals exact ⟨huf, fun y hy => by grind [Function.update_apply]⟩)
    fun _ ⟨huf, hup⟩ _ => ⟨huf, fun z hz => by simpa [hz] using hup z hz⟩

private theorem gusfieldAt_ghStep {w n M k : ℕ} {W : Fin n → Fin n → ℕ} {r : Fin n}
    {st : Memory.State} (hk : k < n) (hWM : ∀ u v, W u v ≤ M) (hwf : Memory.WellFormed w st)
    (hfr : ghWorkspace n ≤ st.frontier) (hw : Fits w (ghWorkspace n)) (hB : Fits w (ekBound n M))
    (hW : MatrixLoaded W st) (hG : GusfieldAt W r k st) :
    Memory.FramedTriple w st (ghStep ((n, r.val, M), k)) (ekCost n + 3 * n + 9)
      (Set.Ico (parBase n) (ghWorkspace n))
      fun () st' => GusfieldAt W r (k + 1) st' := by
  obtain ⟨C, val, hC, hval, hbound, hmem⟩ := hG
  generalize hres : gusfieldWeightLoop C val r ((List.finRange n).take k) (fun _ => r)
    (fun _ => 0) = res at hbound hmem
  let s : Fin n := ⟨k, hk⟩
  by_cases hkr : k = r.val
  · rw [ghStep]
    framed_triple [hkr]
    refine ⟨C, val, hC, hval, ?_⟩
    rw [List.take_succ_finRange hk, gusfieldWeightLoop_append, hres, ite_eq_left (Fin.ext hkr)]
    exact ⟨fun z => (hbound z).imp (by omega) id, hmem⟩
  have hsr : s ≠ r := fun h => hkr (congrArg Fin.val h)
  let t : Fin n := res.1 s
  let pt : Fin n := res.1 t
  have hst : s ≠ t := fun h => (hbound s).elim
    (fun hlt => absurd (congrArg Fin.val h) (Nat.ne_of_gt hlt)) fun hr => hsr (h.trans hr)
  obtain ⟨v, st1, hv_def, -, hEk_eq, hmod1, _, _, _, _, hmin, _, _, hv_eq⟩ :=
    (ekProg_framedTriple (w := w) (mb := 3) (sb := scrBase n) (B := M) (Network.mk W s t)
      hst hWM ⟨by wram_omega, by wram_omega, hB⟩ hwf (by wram_omega) hW).exists_eq
  change Memory.FramedTriple w st (ekProg (ghCtx n M, (k, t.val))) _ _ _ at hEk_eq
  have hfr1 : ghWorkspace n ≤ st1.frontier := hfr.trans hmod1.1
  have hv_fit : Fits w v := hB.of_le (hv_def ▸ (ekProg_result_le ..).trans (by wram_omega))
  have hpar1 (z : Fin n) : st1.mem (parBase n + z.val) = (res.1 z).val :=
    (hmod1.2 _ (by wram_omega [z.isLt]) fun h => by wram_omega [h.1, z.isLt]).trans (hmem z).1
  obtain ⟨_, st2, -, -, hReh, hmod2, -, hpar2⟩ := (rehang_framed (t := t.val) hfr1 hw hk).exists_eq
  have hfr2 : ghWorkspace n ≤ st2.frontier := hfr1.trans hmod2.1
  have hpt2 : st2.mem (parBase n + t.val) = pt.val := by
    rw [hpar2 t.val t.isLt, ite_eq_right (by simp), hpar1 t]
  have hwt2 (z : Fin n) : st2.mem (wtBase n + z.val) = res.2 z :=
    (hmod2.2 _ (by wram_omega [z.isLt]) (by region_omega)).trans
      ((hmod1.2 _ (by wram_omega [z.isLt]) fun h => by wram_omega [h.1, z.isLt]).trans (hmem z).2)
  have hwt_fit : Fits w (st2.mem (wtBase n + t.val)) := (hwt2 t).symm ▸ (hmem t).2 ▸ hwf.mem_fits _
  set X : Finset (Fin n) := Finset.univ.filter fun x => st1.mem (distBase n + x.val) < n
  let C' a b := if a = s ∧ b = t then X else C a b
  let val' a b := if a = s ∧ b = t then v else val a b
  have hnew : gusfieldWeightLoop C' val' r ((List.finRange n).take (k + 1)) (fun _ => r)
      (fun _ => 0) = (gusfieldStep res.1 s X, gusfieldStepWeight res.1 res.2 s X v) := by
    rw [List.take_succ_finRange hk, gusfieldWeightLoop_append, gusfieldWeightLoop_congr r
      (C' := C) (val' := val) (fun a ha => by
        obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp ha
        have hne : (List.finRange n)[j] ≠ s := Fin.ne_of_val_ne (by simp [s]; omega)
        simp only [C', val', hne, false_and, ↓reduceIte, and_self]), hres, ite_eq_right hsr]
    simp only [C', val', s, t, and_self, ↓reduceIte]
  rw [ghStep]
  framed_triple [hkr, show st.mem (parBase n + k) = t.val from (hmem s).1, ite_eq_left t.isLt, hpt2,
    ite_eq_left pt.isLt, hmod2.2 (distBase n + pt.val) (by wram_omega [pt.isLt]) (by region_omega)]
  all_goals
    refine ⟨C', val',
      fun a b hab => if h : a = s ∧ b = t then by simp [C', h.1, h.2, hmin.isMinCutBetween]
        else by simpa [C', h] using hC a b hab,
      fun a b hab => if h : a = s ∧ b = t then
          (ite_eq_left h).trans (hv_eq.trans (congrArg (cutWeight W) (ite_eq_left h).symm))
        else by simpa [val', C', h] using hval a b hab,
      hnew ▸ fun z => by
        dsimp only [gusfieldStep]
        split_ifs <;> first | exact .inl (Nat.lt_succ_self k) | exact (hbound _).imp (by omega) id,
      hnew ▸ fun z => by
        have h : _ ∧ _ ∧ _ ∧ _ := ⟨hpar2 z.val z.isLt, hpar1 z, hwt2 z, hwt2 t⟩
        simp only [gusfieldStep, gusfieldStepWeight, Function.update_apply, t, pt, X,
          Finset.mem_filter_univ, Fin.ext_iff, parBase, wtBase, s] at h ⊢
        grind (ematch := 0) [z.isLt, t.isLt, Fin.val_ne_of_ne hst]⟩

/-! ### The input -/

private theorem init_mem_matrix {n : ℕ} (W : Fin n → Fin n → ℕ) (r : Fin n) {i : ℕ}
    (hi : i < n * n) :
    (Memory.State.init (encodeInput W r)).mem (3 + i) =
      (flattenMatrix W)[i]'(by rw [length_flattenMatrix]; exact hi) := by
  have hget : (encodeInput W r).getD (3 + i - 1) 0 = (flattenMatrix W).getD i 0 :=
    congrArg ((encodeInput W r).getD · 0) (show 3 + i - 1 = i + 2 by omega)
  change (if 3 + i = 0 then _ else _) = _
  rw [ite_eq_right (by omega), hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem,
    Option.getD_some]

private theorem matrixLoaded_init {n : ℕ} (W : Fin n → Fin n → ℕ) (r : Fin n) :
    MatrixLoaded W (Memory.State.init (encodeInput W r)) := fun u v => by
  have hlt : u.val * n + v.val < n * n := by nlinarith [u.isLt, v.isLt]
  rw [Nat.add_assoc, init_mem_matrix W r hlt, getElem_flattenMatrix]

private theorem init_le {n : ℕ} {W : Fin n → Fin n → ℕ} (r : Fin n) {B : ℕ}
    (hB : ∀ u v, W u v ≤ B) {i : ℕ} (hi : i < n * n) :
    (Memory.State.init (encodeInput W r)).mem (3 + i) ≤ B := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  have h := matrixLoaded_init W r ⟨i / n, Nat.div_lt_of_lt_mul hi⟩ ⟨i % n, Nat.mod_lt i hn⟩
  rw [Nat.add_assoc, Nat.div_add_mod'] at h
  exact h ▸ hB _ _

private theorem inputFits_encodeInput {n : ℕ} {W : Fin n → Fin n → ℕ} (r : Fin n) {B w : ℕ}
    (hB : ∀ u v, W u v ≤ B) (hw : Fits w (ghWorkspace n)) (hwB : Fits w (ekBound n B)) :
    InputFits w (encodeInput W r) := by
  refine ⟨by simp only [encodeInput, List.length_cons, length_flattenMatrix]; wram_omega,
    fun x hx => ?_⟩
  simp only [encodeInput, List.mem_cons] at hx
  rcases hx with rfl | rfl | hx
  · wram_omega
  · wram_omega [r.isLt]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [length_flattenMatrix] at hi
    exact (show Fits w B by wram_omega).of_le (init_mem_matrix W r hi ▸ init_le r hB hi)

private theorem gusfieldAt_ghProg {w n B : ℕ} {W : Fin n → Fin n → ℕ} (r : Fin n)
    {st : Memory.State} (hB : ∀ u v, W u v ≤ B) (hwf : Memory.WellFormed w st)
    (hfr : st.frontier = 3 + n * n) (hw : Fits w (ghWorkspace n)) (hwB : Fits w (ekBound n B))
    (hW : MatrixLoaded W st) :
    Memory.FramedTriple w st (ghMain (n, r.val)) (38 * (n + 1) ^ 6) Set.univ
      fun _ st' => GusfieldAt W r n st' := by
  have hcost : (n * n + (n + (n + ((ekCost n + 3 * n + 9) * n + 0)))) + (ghScratch n + 1) ≤
      38 * (n + 1) ^ 6 := by
    dsimp only [ekCost, ghScratch, ekScratch]
    nlinarith [pow_succ (n + 1) 5, Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 2 ≤ 5),
      Nat.one_le_pow 5 (n + 1) (Nat.succ_pos n)]
  rw [ghMain]
  refine (Memory.FramedTriple.alloc_bind (by wram_omega) ?_).mono hcost fun _ _ => id
  set s1 : Memory.State := ⟨clear st.mem st.frontier (ghScratch n), st.frontier + ghScratch n⟩
  have hwf1 : Memory.WellFormed w s1 :=
    hwf.step (o := .alloc (ghScratch n)) (show Fits w (st.frontier + ghScratch n) by wram_omega)
  have hfr1 : ghWorkspace n ≤ s1.frontier := by dsimp only [s1]; wram_omega
  have hW1 : MatrixLoaded W s1 := fun u v =>
    (clear_of_not_owns fun h => (Nat.add_assoc 3 _ _ ▸
      Nat.add_lt_add_left (List.mul_add_lt_sq u.isLt v.isLt) 3).not_ge (hfr ▸ h.1)).trans (hW u v)
  have hent1 (i : ℕ) (hi : i < n * n) : s1.mem (3 + i) ≤ B :=
    (Nat.div_add_mod' i n ▸ Nat.add_assoc 3 _ _ ▸
      hW1 ⟨i / n, Nat.div_lt_of_lt_mul hi⟩ ⟨i % n, Nat.mod_lt i r.pos⟩) ▸ hB _ _
  obtain ⟨M, s1', hM_def, -, hmx_eq, -, -, hs1'⟩ :=
    (arrayMaxProg_framed (w := w) (base := 3) (len := n * n) (s := s1) (by wram_omega)).exists_eq
  subst hs1'
  obtain ⟨hM_le, hM_all⟩ := hM_def ▸ arrayMaxProg_spec (base := 3) (len := n * n) (s := s1) hent1
  have hWM (u v : Fin n) : W u v ≤ M :=
    (Nat.add_assoc 3 _ _ ▸ hW1 u v) ▸ hM_all _ (List.mul_add_lt_sq u.isLt v.isLt)
  have hwM : Fits w (ekBound n M) := hwB.of_le (by
    dsimp only [ekBound]
    gcongr)
  obtain ⟨_, s2, -, -, hf1_eq, hm2, hfr2, hwf2, hp2⟩ :=
    (fillConstProg_spec (base := parBase n) (val := r.val) (count := n) hwf1
      (by wram_omega [r.isLt]) (by wram_omega) (by wram_omega)).exists_eq
  obtain ⟨_, s3, -, -, hf2_eq, hm3, hfr3, hwf3, hw3⟩ :=
    (fillConstProg_spec (base := wtBase n) (val := 0) (count := n) hwf2
      (fits_zero w) (by wram_omega) (by wram_omega)).exists_eq
  have hW3 : MatrixLoaded W s3 := fun u v => by
    have := List.mul_add_lt_sq u.isLt v.isLt
    rw [hm3.2 _ (by wram_omega) (by region_omega), hm2.2 _ (by wram_omega) (by region_omega), hW1]
  have hG0 : GusfieldAt W r 0 s3 := by
    choose! C₀ hC₀ using fun a b : Fin n =>
      fun hab : a ≠ b => exists_isMinCutBetween (cutWeight W) hab
    exact ⟨C₀, fun a b => cutWeight W (C₀ a b), hC₀, fun _ _ _ => rfl, fun _ => .inr rfl, fun z =>
      ⟨(hm3.2 _ (by wram_omega [z.isLt]) fun h => by wram_omega [h.1, z.isLt]).trans
        (hp2 z.val z.isLt), hw3 z.val z.isLt⟩⟩
  obtain ⟨_, st', -, -, hloop_eq, -, hGn⟩ := (forRangeProg_framed_triple
    (body := ghStep) (env := (n, r.val, M)) (n := n)
    (fun k u => Memory.WellFormed w u ∧ GusfieldAt W r k u) ⟨hwf3, hG0⟩
    (fun k hk u ⟨hwfu, hGu⟩ hmod =>
      let h := gusfieldAt_ghStep hk hWM hwfu
        (hfr1.trans (hm2.1.trans (hm3.1.trans hmod.1))) hw hwM
        (fun a b => (hmod.2 _ (by wram_omega [List.mul_add_lt_sq a.isLt b.isLt])
          fun h => by wram_omega [h.1, List.mul_add_lt_sq a.isLt b.isLt]).trans (hW3 a b)) hGu
      (framedTriple_with_realization h).mono le_rfl fun _ _ ⟨_, ht, hq⟩ =>
        ⟨ht ▸ wellFormed_clientState hwfu h.validHistory, hq⟩)
    fun _ h _ => h.2).exists_eq
  framed_triple

/-! ### The uniform program -/

/-- **Gusfield's Gomory–Hu tree algorithm on the Word-RAM** ([Gusfield1990], with
[EdmondsKarp1972] as the maximum flow subroutine): one flat program over `Basis.exact` that, on
the input `encodeInput W r` of a weighted multigraph `W` on `Fin n` with entries at most `B` and a
root `r`, halts within `C * (n + 1) ^ 6` instructions at every word width `w` that fits the
workspace `ghWorkspace n` and the subroutine's word bound `ekBound n B`. The final memory holds a
parent function `p` rooted at `r` whose parent graph is a Gomory–Hu tree of `W` (at `parAddr n u`)
and the minimum cut weight `minCutBetween W u (p u)` of every tree edge (at `wtAddr n u`, `0` at
the root). -/
theorem exists_gomoryHu_program :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n : ℕ} (W : Fin n → Fin n → ℕ) (r : Fin n) (B w : ℕ), IsMultigraph W →
        (∀ u v, W u v ≤ B) → Fits w (ghWorkspace n) → Fits w (ekBound n B) →
        ∃ (y : Data R) (steps res : ℕ) (p : Fin n → Fin n),
          Runs w prog (State.init (encodeInput W r)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n + 1) ^ 6 ∧
          (∀ u, y.mem (parAddr n u.val) = (p u).val) ∧ p r = r ∧
          IsGomoryHuTree (cutWeight W) (parentGraph p) ∧
          y.mem (wtAddr n r.val) = 0 ∧
          ∀ u, u ≠ r → (y.mem (wtAddr n u.val) : ℕ∞) = minCutBetween W u (p u) := by
  obtain ⟨R, C₀, pc, prog, _, _, hprog⟩ :=
    ghProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨R, 41 * C₀ + 2, pc, by omega, prog, fun {n} W r B w hW hB hw hwB => ?_⟩
  have hfr : (Memory.State.init (encodeInput W r)).frontier = 3 + n * n := by
    simp only [Memory.State.init, encodeInput, List.length_cons, length_flattenMatrix]; omega
  have hlen : Fits w ((encodeInput W r).length + 1) := by
    simp only [encodeInput, List.length_cons, length_flattenMatrix]; wram_omega
  have hin := inputFits_encodeInput r hB hw hwB
  obtain ⟨hvh_m, hmc_m, -, C, val, hC, hval, _, hcells⟩ := framedTriple_iff_realization.mp
    (gusfieldAt_ghProg r hB (Memory.wellFormed_init hin hlen) hfr hw hwB (matrixLoaded_init W r))
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hbound⟩ :=
    hprog w () (encodeInput W r) (fun j => Fin.elim0 j) (Nat.zero_le _) hlen hin
      ⟨hfr, hw, B, fun i hi => init_le r hB hi, hwB⟩
      (validHistory_read_bind (by omega) (validHistory_read_bind (by omega) hvh_m))
  rw [clientState_width w, ghProg, clientState_bind_read, clientState_bind_read] at hmem
  rw [ghProg, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read] at hbound
  have hymem : y.mem = ((Memory.spec 0).clientState (Memory.State.init (encodeInput W r))
      (ghMain (n, r.val))).mem := congrArg Memory.State.mem hmem
  rw [List.take_of_length_le (by rw [List.length_finRange])] at hcells
  obtain ⟨htree, hroot, hwroot, hside⟩ :=
    gusfieldWithWeights_spec (cutWeight_compl' hW) (isSubmodular_cutWeight W) hC hval r 0
      (List.nodup_finRange n) (fun x _ => List.mem_finRange x)
  refine ⟨y, steps, _, (gusfieldWithWeights C val r 0 (List.finRange n)).1, hruns, hhalt, ?_,
    fun u => hymem ▸ (hcells u).1, hroot, htree, hymem ▸ (hcells r).2.trans hwroot, fun u hur => ?_⟩
  · have := Nat.one_le_pow 6 (n + 1) (Nat.succ_pos n)
    change steps + 1 ≤ C₀ * (1 + (1 + memoryCost (ghMain (n, r.val)) _) + 0 + 1) + 1 at hbound
    nlinarith
  · obtain ⟨hcut, hwt⟩ := hside u hur
    exact hymem ▸ (congrArg Nat.cast (hcells u).2).trans
      ((congrArg Nat.cast hwt).trans ((isMinCutBetween_cutWeight_iff W).mp hcut).2.2)

end Cslib.Algorithms.WordRAM.GomoryHu
