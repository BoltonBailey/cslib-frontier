/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.DisjointSet.WordRAM.Program
public import CslibFrontier.DataStructure.WordRAM.StateTransition
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.DataStructure.WordRAM.SubroutineHelpers
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases

/-!
# Execution semantics and step-cost transfer for Word-RAM Disjoint-Set

This module proves functional correctness, memory framing, and exact instruction-count bounds for
the `Basis.exact` Word-RAM disjoint-set programs of
`CslibFrontier.DataStructure.DisjointSet.WordRAM.Program`, coupling every machine operation
directly to `UnionFind.step`:

* `allocSpanCode_exec`: reserves `[b, b + 2 * n + 1)` in `5` instructions.
* `initSetupCode_exec`: initializes `numComponents := n` and `parent[i] := i` in `5 * n + 6`
  instructions (yielding `initTime = 5 * n + 11`, and dirty-memory `initClear` in `13 * n + 21`).
* `findCode_exec`: two-pass path compression runs in `15 * UnionFind.findSteps uf x + 4`
  instructions and produces the exact compressed forest `(UnionFind.compressWithSteps uf x).forest`.
* `linkCode_exec`: union-by-rank linking and component-count update run in at most `18`
  instructions and match `Batteries.UnionFind.link` cell-for-cell.
* `opCode_exec`: every `DisjointSet.Op n` executes in at most `15 * abstractTrace + 21`
  instructions (`4` for `Op.numComponents`, `15 * trace + 20` for `Op.same`, `15 * trace + 21` for
  `Op.union`), updating `stateOfMem b n mem` to `(UnionFind.step s o).state` exactly.
* `implOfAmortized`: lifts any state-only abstract potential/charge certificate over
  `UnionFind.step` to a `WordRAM.StateTransitionImpl subroutineCode (spec n)` by scaling the
  potential by `15`.

## Main definitions

* `Cslib.DataStructure.DisjointSet.WordRAM.opCost`: exact per-operation Word-RAM instruction bound
  expressed in terms of `(UnionFind.step s o).trace`.
* `Cslib.DataStructure.DisjointSet.WordRAM.scaledCharge`: per-operation Word-RAM amortized charge
  obtained by scaling an abstract `UnionFind` charge by `15` and adding constant dispatch overhead.
* `Cslib.DataStructure.DisjointSet.WordRAM.implOfAmortized`: parametric builder constructing a
  `WordRAM.StateTransitionImpl` over `Basis.exact` from any abstract `UnionFind.step` potential
  inequality.

## Main results

* `allocSpanCode_exec`, `initSetupCode_exec_of_zero`, `initSetupCode_exec`: `O(n)` Word-RAM
  initialization specifications (with and without global `Data.Bounded w`).
* `findCode_exec`, `linkCode_exec`, `opCode_exec_of_matches`, `opCode_exec`: exact simulation of
  `UnionFind.step` with instruction bound `opCost`.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms* (3rd
  ed.), MIT Press, 2009, Chapters 17 and 21][CLRS2009].
* [R. E. Tarjan, *Efficiency of a Good But Not Linear Set Union Algorithm*, JACM 22(2),
  pp. 215–225, 1975][Tarjan1975].
-/

public section

namespace Cslib.DataStructure.DisjointSet.WordRAM

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.DisjointSet Reg

/-! ## Initialization execution -/

/-- `allocSpanCode` sets `rBase := b` and advances `rFrontier` to `b + (2 * n + 1)` in 5
instructions without writing memory. -/
theorem allocSpanCode_exec {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) {x : Data 17}
    (hfr : x.regs rFrontier = b) (hn : x.regs rLen = n) :
    ∃ x₁, ExecWithin w allocSpanCode x x₁ 5 ∧
      x₁.mem = x.mem ∧
      x₁.regs rBase = b ∧
      x₁.regs rFrontier = b + (2 * n + 1) ∧
      x₁.regs rLen = n := by
  wram_exec * [allocSpanCode]
  refine ⟨rfl, by wram_simp, by wram_simp; omega, by wram_simp [hn]⟩

/-- `initSetupCode` initializes `mem[b] := n` and `mem[b + 1 + i] := i` on memory whose rank slice
`[b + 1 + n, b + 2 * n + 1)` is zeroed in `5 * n + 6` instructions, establishing
`MatchesState b n (UnionFind.init n)` without requiring global `Data.Bounded w`. -/
theorem initSetupCode_exec_of_zero {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) {x₁ : Data 17}
    (hb : x₁.regs rBase = b) (hn : x₁.regs rLen = n)
    (hzero : ∀ i < n, x₁.mem (b + 1 + n + i) = 0) :
    ∃ y, ExecWithin w initSetupCode x₁ y (5 * n + 6) ∧
      y.regs rBase = b ∧
      y.regs rLen = n ∧
      MatchesState b n (UnionFind.init n) y.mem ∧
      Modifies (Block.mk b (2 * n + 1)).footprint x₁.mem y.mem := by
  wram_exec * [initSetupCode]
  let P (j : ℕ) (z : Data 17) : Prop :=
    z.regs rPar = b + 1 + j ∧
    (∀ i < j, z.mem (b + 1 + i) = i) ∧
    (∀ a, ¬(b + 1 ≤ a ∧ a < b + 1 + j) → z.mem a = Function.update x₁.mem b n a)
  wram_loop_count P limit n cost 3 [hn, Data.write_mem, Nat.zero_le]
  · intro j hj v m hidx ⟨hparz, hpref, hout⟩
    wram_exec * [initLoopBody, hidx, hparz]
    have hstep := prefix_write_step hpref hout rfl
    wram_simp [P, Data.write_mem, hparz]
    exact ⟨by omega, hstep.1, hstep.2⟩
  · intro v m _ ⟨_, hpref, hout⟩
    have hm : MatchesState b n (UnionFind.init n) m := by
      refine MatchesState.init ?_ hpref fun i hi => ?_
      · rw [hout b (by omega), Function.update_self]
      · rw [hout (b + 1 + n + i) (by omega)]
        update_simp using hzero i hi
    refine ⟨by omega, hb, hm, fun a ha => ?_⟩
    simp only [Block.mem_footprint, Block.Owns] at ha
    rw [hout a (by omega)]
    update_simp

/-- `initSetupCode` initializes `mem[b] := n` and `mem[b + 1 + i] := i` on zeroed
`[b, b + 2 * n + 1)` in `5 * n + 6` instructions, establishing `Rep` for `Partition.discrete n`. -/
theorem initSetupCode_exec {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) {x₁ : Data 17}
    (hbdd : x₁.Bounded w) (hb : x₁.regs rBase = b) (hfr : x₁.regs rFrontier = b + (2 * n + 1))
    (hn : x₁.regs rLen = n)
    (hzero : ∀ a ∈ (Block.mk b (2 * n + 1)).footprint, x₁.mem a = 0) :
    ∃ y, ExecWithin w initSetupCode x₁ y (5 * n + 6) ∧
      y.regs rFrontier = b + (2 * n + 1) ∧
      Rep b n w (Partition.discrete n) y ∧
      MatchesState b n (UnionFind.init n) y.mem ∧
      Modifies (Block.mk b (2 * n + 1)).footprint x₁.mem y.mem := by
  obtain ⟨y, hy, hby, hny, hm, hmod⟩ := initSetupCode_exec_of_zero hfit hb hn fun i hi =>
    hzero _ (by simp only [Block.mem_footprint, Block.Owns]; omega)
  exact ⟨y, hy, (hy.regs_eq (by decide)).trans hfr,
    Rep.of_matches (hy.bounded hbdd) hby hny hm (UnionFind.rep_init n), hm, hmod⟩

/-! ## Two-pass path-compressing `find` -/

private theorem findRootLoop_exec {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {uf : Batteries.UnionFind} (hsz : uf.size = n) (cur : Fin uf.size) {x : Data 17}
    (hpbase : x.regs rPBase = b + 1) (hone : x.regs rOne = 1)
    (hflag : x.regs rFlag = 1) (hcur : x.regs rCur = cur.val)
    (hmem : ∀ i < n, x.mem (b + 1 + i) = uf.parent i) :
    ∃ y, ExecWithin w (ram_exact[while rFlag = rOne do [⟪findRootBody⟫]] : Code .exact 17)
        x y (7 * UnionFind.findSteps uf cur + 1) ∧
      y.regs rCur = uf.rootD cur.val ∧
      y.mem = x.mem := by
  have hcur_lt : cur.val < n := hsz ▸ cur.isLt
  have hp_mem : x.mem (b + 1 + cur.val) = uf.parent cur.val := hmem cur.val hcur_lt
  have hcond : (Cond.eq rFlag rOne).Holds x := by simp only [Cond.holds_eq, hflag, hone]
  refine WP.exists_execWithin (WP.loop_iter hcond ?_)
  wram_exec * [findRootBody]
  case pos =>
    refine WP.loop_exit (by simp only [Cond.holds_eq]; wram_simp [hone]) ?_
    refine ⟨?_, ?_, rfl⟩
    · rw [UnionFind.findSteps_eq uf cur,
        ite_eq_left ((Batteries.UnionFind.parentD_eq cur.isLt).symm.trans hc)]
    · wram_simp [hcur]
      exact (Batteries.UnionFind.rootD_eq_self.mpr hc).symm
  case neg =>
    refine WP.name fun x₁ hx₁ => ?_
    let next : Fin uf.size := ⟨uf.arr[cur.val].parent, uf.parent'_lt cur.val cur.isLt⟩
    have hpar_arr : uf.arr[cur.val].parent ≠ cur.val := by
      rwa [← Batteries.UnionFind.parentD_eq cur.isLt]
    have _ := Nat.sub_lt_sub_left (uf.lt_rankMax cur.val) (uf.rank'_lt cur.val cur.isLt hpar_arr)
    obtain ⟨y, hy, hy_cur, hy_mem⟩ := findRootLoop_exec hfit hsz next
      (x := x₁)
      (by rw [hx₁]; wram_simp [hpbase])
      (by rw [hx₁]; wram_simp [hone])
      (by rw [hx₁]; wram_simp [hflag])
      (by rw [hx₁]; wram_simp [next, Batteries.UnionFind.parentD_eq cur.isLt])
      (by intro i hi; rw [hx₁]; exact hmem i hi)
    refine WP.of_execWithin hy ⟨?_, ?_, hy_mem.trans (by rw [hx₁]; rfl)⟩
    · rw [UnionFind.findSteps_eq uf cur, ite_eq_right hpar_arr]
      dsimp only [next]
      omega
    · rw [hy_cur, show next.val = uf.parent cur.val from
        (Batteries.UnionFind.parentD_eq cur.isLt).symm, Batteries.UnionFind.rootD_parent]
termination_by uf.rankMax - uf.rank cur.val

private theorem compress_step_parent_eq {b n : ℕ} {uf : Batteries.UnionFind}
    (cur : Fin uf.size) (hpar_arr : uf.arr[cur.val].parent ≠ cur.val)
    {xmem ymem : ℕ → ℕ}
    (hmem : ∀ j < n, uf.rank cur.val ≤ uf.rank j → xmem (b + 1 + j) = uf.parent j)
    (hy_par : ∀ j < n, uf.rank (uf.arr[cur.val].parent) ≤ uf.rank j →
      ymem (b + 1 + j) =
        (uf.find ⟨uf.arr[cur.val].parent, uf.parent'_lt cur.val cur.isLt⟩).1.parent j)
    (hy_out : ∀ a, (∀ j < n, uf.rank (uf.arr[cur.val].parent) ≤ uf.rank j → a ≠ b + 1 + j) →
      ymem a = Function.update xmem (b + 1 + cur.val) (uf.rootD cur.val) a) :
    ∀ j < n, uf.rank cur.val ≤ uf.rank j → ymem (b + 1 + j) = (uf.find cur).1.parent j := by
  let next : Fin uf.size := ⟨uf.arr[cur.val].parent, uf.parent'_lt cur.val cur.isLt⟩
  have hrank_lt : uf.rank cur.val < uf.rank uf.arr[cur.val].parent :=
    uf.rank'_lt cur.val cur.isLt hpar_arr
  intro j hj hle
  rw [UnionFind.find_parent_eq]
  by_cases hjeq : j = cur.val
  · subst hjeq
    simp only [↓reduceIte]
    rw [hy_out (b + 1 + cur.val) fun k _ hk heq =>
        absurd ((by omega : k = cur.val) ▸ hk) (Nat.not_le_of_gt hrank_lt),
      Function.update_self]
  · simp only [hjeq, hpar_arr, ↓reduceIte]
    by_cases hjn : uf.rank uf.arr[cur.val].parent ≤ uf.rank j
    · exact hy_par j hj hjn
    · rw [hy_out (b + 1 + j) fun k _ hk heq => hjn ((by omega : k = j) ▸ hk)]
      update_simp using (hmem j hj hle).trans
        (UnionFind.find_parent_of_rank_lt uf next (Nat.lt_of_not_ge hjn)).symm

private theorem compressLoop_exec {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {uf : Batteries.UnionFind} (hsz : uf.size = n) (cur : Fin uf.size) {x : Data 17}
    (hpbase : x.regs rPBase = b + 1) (hone : x.regs rOne = 1)
    (hflag : x.regs rFlag = 1) (hcur : x.regs rCur = cur.val)
    (hroot : x.regs rRoot = uf.rootD cur.val)
    (hmem : ∀ j < n, uf.rank cur.val ≤ uf.rank j → x.mem (b + 1 + j) = uf.parent j) :
    ∃ y, ExecWithin w (ram_exact[while rFlag = rOne do [⟪compressBody⟫]] : Code .exact 17)
        x y (8 * (UnionFind.findSteps uf cur - 1) + 6) ∧
      (∀ j < n, uf.rank cur.val ≤ uf.rank j → y.mem (b + 1 + j) = (uf.find cur).1.parent j) ∧
      (∀ a, (∀ j < n, uf.rank cur.val ≤ uf.rank j → a ≠ b + 1 + j) → y.mem a = x.mem a) := by
  have hcur_lt : cur.val < n := hsz ▸ cur.isLt
  have hcond : (Cond.eq rFlag rOne).Holds x := by simp only [Cond.holds_eq, hflag, hone]
  refine WP.exists_execWithin (WP.loop_iter hcond ?_)
  wram_exec * [compressBody, hmem cur.val hcur_lt (Nat.le_refl _)]
  case pos =>
    have hpar_self : uf.parent cur.val = cur.val := Batteries.UnionFind.rootD_eq_self.mp hc.symm
    have hpar_arr : uf.arr[cur.val].parent = cur.val :=
      (Batteries.UnionFind.parentD_eq cur.isLt).symm.trans hpar_self
    refine WP.loop_exit (by simp only [Cond.holds_eq]; wram_simp [hone])
      ⟨?_, fun j hj hle => ?_, fun _ _ => rfl⟩
    · rw [UnionFind.findSteps_eq uf cur, ite_eq_left hpar_arr]
    · rw [UnionFind.find_parent_eq]
      rcases eq_or_ne j cur.val with rfl | hjeq
      · simpa only [Data.set_mem, ↓reduceIte] using (hmem cur.val hj hle).trans (hpar_self.trans hc)
      · simpa only [Data.set_mem, hjeq, hpar_arr, ↓reduceIte] using hmem j hj hle
  case neg =>
    refine WP.name fun x₁ hx₁ => ?_
    have hpar_arr : uf.arr[cur.val].parent ≠ cur.val := by
      rw [← Batteries.UnionFind.parentD_eq cur.isLt]
      exact fun hp => hc (Batteries.UnionFind.rootD_eq_self.mpr hp).symm
    let next : Fin uf.size := ⟨uf.arr[cur.val].parent, uf.parent'_lt cur.val cur.isLt⟩
    have hrank_lt : uf.rank cur.val < uf.rank next.val := uf.rank'_lt cur.val cur.isLt hpar_arr
    have hroot_next : uf.rootD next.val = uf.rootD cur.val := by
      rw [show next.val = uf.parent cur.val from (Batteries.UnionFind.parentD_eq cur.isLt).symm,
        Batteries.UnionFind.rootD_parent]
    have _ := Nat.sub_lt_sub_left (uf.lt_rankMax cur.val) hrank_lt
    have hx₁_mem : x₁.mem = Function.update x.mem (b + 1 + cur.val) (uf.rootD cur.val) :=
      congrArg Data.mem hx₁
    have hmem_next : ∀ j < n, uf.rank next.val ≤ uf.rank j → x₁.mem (b + 1 + j) = uf.parent j := by
      intro j hj hle
      have hne : j ≠ cur.val := fun h => Nat.not_le_of_gt hrank_lt (h ▸ hle)
      update_simp [hx₁_mem] using hmem j hj (Nat.le_trans (Nat.le_of_lt hrank_lt) hle)
    obtain ⟨y, hy, hy_par, hy_out⟩ := compressLoop_exec hfit hsz next (x := x₁)
      (by wram_simp [hx₁, hpbase]) (by wram_simp [hx₁, hone]) (by wram_simp [hx₁, hflag])
      (by wram_simp [hx₁, next, Batteries.UnionFind.parentD_eq cur.isLt])
      (by wram_simp [hx₁, hroot, hroot_next]) hmem_next
    have hpos_next := UnionFind.findSteps_pos uf next
    refine WP.of_execWithin hy ⟨?_,
      compress_step_parent_eq cur hpar_arr hmem hy_par (fun a ha => by
        rw [hy_out a ha, hx₁_mem]),
      fun a ha => by
        have := ha cur.val hcur_lt (Nat.le_refl _)
        rw [hy_out a (fun k hk hle' => ha k hk (Nat.le_trans (Nat.le_of_lt hrank_lt) hle')),
          hx₁_mem]
        update_simp⟩
    rw [UnionFind.findSteps_eq uf cur, ite_eq_right hpar_arr]
    dsimp only [next] at hpos_next ⊢
    omega
termination_by uf.rankMax - uf.rank cur.val

/-- Two-pass path-compressing `findCode` executes in `15 * UnionFind.findSteps s.uf x' + 4`
instructions, storing `s.uf.rootD x.val` in `rRoot`, updating `[b + 1, b + 1 + n)` to match
`(UnionFind.compressWithSteps s.uf x').forest` exactly, and preserving memory outside
`[b + 1, b + 1 + n)`. -/
theorem findCode_exec {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {s : UnionFind.State n} {x : Data 17} (elem : Fin n)
    (hpbase : x.regs rPBase = b + 1) (hone : x.regs rOne = 1)
    (hstart : x.regs rStart = elem.val)
    (hm : MatchesState b n s x.mem) :
    let elem' : Fin s.uf.size := ⟨elem.val, s.size_eq.symm ▸ elem.isLt⟩
    let c := UnionFind.compressWithSteps s.uf elem'
    ∃ y, ExecWithin w findCode x y (15 * UnionFind.findSteps s.uf elem' + 4) ∧
      y.regs rRoot = s.uf.rootD elem.val ∧
      MatchesState b n
        ⟨c.forest, (UnionFind.compressWithSteps_size s.uf elem').trans s.size_eq, s.numComp⟩ y.mem ∧
      Modifies (Block.mk (b + 1) n).footprint x.mem y.mem := by
  intro elem' c
  wram_exec * [findCode]
  wram_call (findRootLoop_exec hfit s.size_eq elem' ..) framed [hpbase, hone]
    with v₁ m₁ ⟨hy₁_cur, hy₁_mem⟩
  · wram_exec * []
    wram_call (compressLoop_exec hfit s.size_eq elem' ..)
        framed [hpbase, hone, hstart, hy₁_cur]
      with v₂ m₂ ⟨hy₂_par, hy₂_out⟩
    · refine ⟨by have := UnionFind.findSteps_pos s.uf elem'; omega,
        by wram_simp [hy₁_cur, elem'], ?_, fun a ha => ?_⟩
      · refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
        · wram_simp [hy₂_out b (fun _ _ _ => by omega), hy₁_mem, hm.numComp_eq]
        · dsimp only [c]
          rw [UnionFind.compressWithSteps_forest]
          by_cases hle : s.uf.rank elem'.val ≤ s.uf.rank j
          · exact hy₂_par j hj hle
          · rw [hy₂_out (b + 1 + j) (fun k _ hk heq => by
              have : k = j := by omega
              subst this
              omega), hy₁_mem]
            exact (hm.parent_eq j hj).trans
              (UnionFind.find_parent_of_rank_lt s.uf elem' (Nat.lt_of_not_ge hle)).symm
        · rw [hy₂_out (b + 1 + n + j) (fun k hk _ => by omega), hy₁_mem]
          simp only [c, UnionFind.compressWithSteps_forest, UnionFind.find_rank]
          exact hm.rank_eq j hj
      · simp only [Block.mem_footprint, Block.Owns] at ha
        rw [hy₂_out a (fun k hk _ => by omega), hy₁_mem]
    · wram_simp [elem']
    · intro j hj _
      wram_simp [hy₁_mem, hm.parent_eq j hj]
  · wram_simp [elem']
  · exact hm.parent_eq

/-! ## Union-by-rank `link` -/

private theorem update_parent_eq {b n : ℕ} {uf : Batteries.UnionFind} {mem : ℕ → ℕ}
    (hpar : ∀ i < n, mem (b + 1 + i) = uf.parent i) (c p : ℕ) {i : ℕ} (hi : i < n) :
    Function.update mem (b + 1 + c) p (b + 1 + i) = if c = i then p else uf.parent i := by
  rcases eq_or_ne c i with rfl | hci
  · simp only [↓reduceIte, Function.update_self]
  · rw [ite_eq_right hci]
    update_simp using hpar i hi

private theorem matchesState_link_no_promote {b n : ℕ} {s : UnionFind.State n} {mem : ℕ → ℕ}
    (hm : MatchesState b n s mem) {rx ry : Fin s.uf.size}
    (hyroot : s.uf.parent ry.val = ry.val) (hne : rx.val ≠ ry.val)
    (hrne : s.uf.rank rx.val ≠ s.uf.rank ry.val) :
    let child := if s.uf.rank ry.val < s.uf.rank rx.val then ry.val else rx.val
    let par := if s.uf.rank ry.val < s.uf.rank rx.val then rx.val else ry.val
    MatchesState b n
      ⟨s.uf.link rx ry hyroot, by simp [Batteries.UnionFind.size, s.size_eq], s.numComp - 1⟩
      (Function.update (Function.update mem (b + 1 + child) par) b (s.numComp - 1)) where
  numComp_eq := Function.update_self _ _ _
  parent_eq i hi := by
    update_simp
    rw [Batteries.UnionFind.parent_link hyroot, ite_eq_right hne]
    by_cases hlt : s.uf.rank ry.val < s.uf.rank rx.val
    · simp only [hlt, ↓reduceIte]; exact update_parent_eq hm.parent_eq ry.val rx.val hi
    · simp only [hlt, ↓reduceIte]; exact update_parent_eq hm.parent_eq rx.val ry.val hi
  rank_eq i hi := by
    have hchild_lt : (if s.uf.rank ry.val < s.uf.rank rx.val then ry.val else rx.val) < n := by
      have := s.size_eq; have := rx.isLt; have := ry.isLt; split_ifs <;> omega
    update_simp
    rw [UnionFind.rank_link, ite_eq_right (by omega)]
    exact hm.rank_eq i hi

private theorem matchesState_link_le_eq {b n : ℕ} {s : UnionFind.State n} {mem : ℕ → ℕ}
    (hm : MatchesState b n s mem) {rx ry : Fin s.uf.size}
    (hyroot : s.uf.parent ry.val = ry.val) (hne : rx.val ≠ ry.val)
    (heq : s.uf.rank rx.val = s.uf.rank ry.val) :
    MatchesState b n
      ⟨s.uf.link rx ry hyroot, by simp [Batteries.UnionFind.size, s.size_eq], s.numComp - 1⟩
      (Function.update
        (Function.update (Function.update mem (b + 1 + rx.val) ry.val)
          (b + 1 + n + ry.val) (s.uf.rank ry.val + 1))
        b (s.numComp - 1)) where
  numComp_eq := Function.update_self _ _ _
  parent_eq i hi := by
    update_simp
    rw [Batteries.UnionFind.parent_link hyroot, ite_eq_right hne, ite_eq_right (by omega)]
    exact update_parent_eq hm.parent_eq rx.val ry.val hi
  rank_eq i hi := by
    rw [UnionFind.rank_link]
    rcases eq_or_ne ry.val i with rfl | hir
    · update_simp
    · update_simp [s.size_eq, rx.isLt] using hm.rank_eq i hi

/-- `linkCode` links distinct roots `rx, ry` by rank matching `Batteries.UnionFind.link` and
decrements `mem[b]` within `18` instructions. -/
theorem linkCode_exec {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {s : UnionFind.State n} (hvalid : UnionFind.ValidRank s.uf)
    {rx ry : Fin s.uf.size}
    (hxroot : s.uf.parent rx.val = rx.val) (hyroot : s.uf.parent ry.val = ry.val)
    (hnc_le : s.numComp ≤ n) (hnc_pos : rx.val ≠ ry.val → 1 ≤ s.numComp) {x : Data 17}
    (hb : x.regs rBase = b) (hn : x.regs rLen = n) (hpbase : x.regs rPBase = b + 1)
    (hone : x.regs rOne = 1) (hans : x.regs rAns = rx.val) (hroot : x.regs rRoot = ry.val)
    (hm : MatchesState b n s x.mem) :
    ∃ y, ExecWithin w linkCode x y 18 ∧
      y.regs rAns = (if rx.val = ry.val then 0 else 1) ∧
      MatchesState b n
        ⟨s.uf.link rx ry hyroot, by simp [Batteries.UnionFind.size, s.size_eq],
          if rx.val != ry.val then s.numComp - 1 else s.numComp⟩ y.mem ∧
      Modifies (Block.mk b (2 * n + 1)).footprint x.mem y.mem := by
  have hrx_lt : rx.val < n := by have := s.size_eq; have := rx.isLt; omega
  have hry_lt : ry.val < n := by have := s.size_eq; have := ry.isLt; omega
  by_cases hxy : rx.val = ry.val
  · wram_exec * [linkCode, hxy]
    refine ⟨by wram_simp [hxy], ?_, Modifies.refl _ _⟩
    simp only [Data.set_mem, hxy, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      UnionFind.link_self s.uf hyroot hxy]
    exact hm
  · have hnc1 : 1 ≤ s.numComp := hnc_pos hxy
    have hrk_x : x.mem (b + 1 + n + rx.val) = s.uf.rank rx.val := hm.rank_eq rx.val hrx_lt
    have hrk_y : x.mem (b + 1 + n + ry.val) = s.uf.rank ry.val := hm.rank_eq ry.val hry_lt
    have hnc_m : x.mem b = s.numComp := hm.numComp_eq
    have hbne : (rx.val != ry.val) = true := bne_iff_ne.mpr hxy
    by_cases hgt : s.uf.rank ry.val < s.uf.rank rx.val
    · wram_exec * [linkCode, hxy, hgt]
      refine ⟨by wram_simp [hxy], ?_, ?_⟩
      · simpa only [Data.set_mem, Data.write_mem, hbne, hgt, ↓reduceIte] using
          matchesState_link_no_promote hm hyroot hxy (by omega)
      · exact (Modifies.write_of_owns (by omega) _).trans_self
          (Modifies.write_of_owns (by omega) _)
    · by_cases heq : s.uf.rank rx.val = s.uf.rank ry.val
      · have hrk_succ : s.uf.rank ry.val + 1 < n := by
          have := s.size_eq
          have := hvalid.rank_succ_lt_of_ne_roots rx.isLt ry.isLt hxroot hyroot hxy heq
          omega
        wram_exec * [linkCode, hxy, hgt, heq]
        refine ⟨by wram_simp [hxy], ?_, ?_⟩
        · simpa only [Data.set_mem, Data.write_mem, hbne, ↓reduceIte] using
            matchesState_link_le_eq hm hyroot hxy heq
        · exact ((Modifies.write_of_owns (by omega) _).trans_self
            (Modifies.write_of_owns (by omega) _)).trans_self
            (Modifies.write_of_owns (by omega) _)
      · wram_exec * [linkCode, hxy, hgt, heq]
        refine ⟨by wram_simp [hxy], ?_, ?_⟩
        · simpa only [Data.set_mem, Data.write_mem, hbne, hgt, ↓reduceIte] using
            matchesState_link_no_promote hm hyroot hxy heq
        · exact (Modifies.write_of_owns (by omega) _).trans_self
            (Modifies.write_of_owns (by omega) _)

/-! ## Master per-operation simulation (`opCode_exec`) and parametric `StateTransitionImpl` -/

/-- Exact per-operation Word-RAM instruction budget in terms of `(UnionFind.step s o).trace`:
`4` for `Op.numComponents`, `15 * trace + 20` for `Op.same`, and `15 * trace + 21` for `Op.union`.
-/
@[expose] def opCost {n : ℕ} (s : UnionFind.State n) : Op n → ℕ
  | .same x y => 15 * (UnionFind.step s (.same x y)).trace + 20
  | .union x y => 15 * (UnionFind.step s (.union x y)).trace + 21
  | .numComponents => 4

private theorem twoFindsCode_exec {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {s : UnionFind.State n} (xElem yElem : Fin n) {d : Data 17}
    (hb : d.regs rBase = b) (hn : d.regs rLen = n) (hone : d.regs rOne = 1)
    (hpbase : d.regs rPBase = b + 1) (hxreg : d.regs rArgX = xElem.val)
    (hyreg : d.regs rArgY = yElem.val) (hm : MatchesState b n s d.mem) :
    let x' : Fin s.uf.size := ⟨xElem.val, s.size_eq.symm ▸ xElem.isLt⟩
    let c₁ := UnionFind.compressWithSteps s.uf x'
    let hsz₁ : c₁.forest.size = n := (UnionFind.compressWithSteps_size s.uf x').trans s.size_eq
    let y' : Fin c₁.forest.size := ⟨yElem.val, hsz₁.symm ▸ yElem.isLt⟩
    let c₂ := UnionFind.compressWithSteps c₁.forest y'
    let hsz₂ : c₂.forest.size = n := (UnionFind.compressWithSteps_size c₁.forest y').trans hsz₁
    ∃ z, ExecWithin w twoFindsCode d z (15 * (c₁.steps + c₂.steps) + 11) ∧
      z.regs rBase = b ∧ z.regs rLen = n ∧ z.regs rOne = 1 ∧ z.regs rPBase = b + 1 ∧
      z.regs rZero = d.regs rZero ∧ z.regs rTag0 = d.regs rTag0 ∧
      z.regs rAns = c₁.root.val ∧ z.regs rRoot = c₂.root.val ∧
      MatchesState b n ⟨c₂.forest, hsz₂, s.numComp⟩ z.mem ∧
      Modifies (Block.mk b (2 * n + 1)).footprint d.mem z.mem := by
  intro x' c₁ hsz₁ y' c₂ hsz₂
  wram_exec * [twoFindsCode]
  wram_call (findCode_exec hfit xElem ..) framed [hpbase, hone, hxreg]
    with v₁ m₁ ⟨hz₁_root, hz₁_m, hz₁_mod⟩
  wram_exec * []
  wram_call (findCode_exec hfit (s := ⟨c₁.forest, hsz₁, s.numComp⟩) yElem ..)
      framed [hb, hn, hpbase, hone, hyreg, hz₁_m]
    with v₂ m₂ ⟨hz₂_root, hz₂_m, hz₂_mod⟩
  refine ⟨?_, ?_, ?_, hz₂_m, ?_⟩
  · have hs1 : c₁.steps = UnionFind.findSteps s.uf x' := UnionFind.compressWithSteps_steps s.uf x'
    have hs2 : c₂.steps = UnionFind.findSteps c₁.forest y' :=
      UnionFind.compressWithSteps_steps c₁.forest y'
    dsimp only [x', y'] at hs1 hs2 ⊢
    omega
  · have hr1 : c₁.root.val = s.uf.rootD xElem.val := UnionFind.compressWithSteps_root s.uf x'
    wram_simp [hz₁_root, hr1]
  · have hr2 : c₂.root.val = c₁.forest.rootD yElem.val :=
      UnionFind.compressWithSteps_root c₁.forest y'
    exact hz₂_root.trans hr2.symm
  · exact (hz₁_mod.trans_self hz₂_mod).of_block_subset (by omega) (by omega)

private theorem opCode_same_exec {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {s : UnionFind.State n} {x : Data 17} (xElem yElem : Fin n)
    (hb : x.regs rBase = b) (hn : x.regs rLen = n) (hm : MatchesState b n s x.mem)
    (harg : argMatch (.same xElem yElem) x.regs) :
    ∃ y, ExecWithin w opCode x y (opCost s (.same xElem yElem)) ∧
      decodeOp (.same xElem yElem) y.regs = some (UnionFind.step s (.same xElem yElem)).answer ∧
      y.regs rBase = b ∧ y.regs rLen = n ∧
      MatchesState b n (UnionFind.step s (.same xElem yElem)).state y.mem ∧
      Modifies (Block.mk b (2 * n + 1)).footprint x.mem y.mem := by
  obtain ⟨ht1, ht0, hxreg, hyreg⟩ := harg
  wram_exec * [opCode]
  wram_call (twoFindsCode_exec hfit xElem yElem (by wram_simp [hb]) (by wram_simp [hn])
      (by wram_simp) (by wram_simp) (by wram_simp [hxreg]) (by wram_simp [hyreg]) hm)
    with z ⟨hzb, hzn, _, _, hzz, hzt0, hz_r1, hz_r2, hz_m, hz_mod⟩
  have hzt0' : z.regs rTag0 = 0 := hzt0.trans (by wram_simp [ht0])
  have hzz' : z.regs rZero = 0 := hzz.trans (by wram_simp)
  wram_exec * []
  case pos =>
    refine ⟨by simp only [opCost, UnionFind.step]; omega, ?_,
      by wram_simp [hzb], by wram_simp [hzn], hz_m, hz_mod⟩
    have hbeq : ((UnionFind.compressWithSteps s.uf ⟨xElem.val, _⟩).root.val ==
        (UnionFind.compressWithSteps _ ⟨yElem.val, _⟩).root.val) = true := beq_iff_eq.mpr hc
    simp only [decodeOp, UnionFind.step, hbeq]; wram_simp
  case neg =>
    refine ⟨by simp only [opCost, UnionFind.step]; omega, ?_,
      by wram_simp [hzb], by wram_simp [hzn], hz_m, hz_mod⟩
    have hbeq : ((UnionFind.compressWithSteps s.uf ⟨xElem.val, _⟩).root.val ==
        (UnionFind.compressWithSteps _ ⟨yElem.val, _⟩).root.val) = false := beq_false_of_ne hc
    simp only [decodeOp, UnionFind.step, hbeq]; wram_simp

private theorem compressWithSteps_rootD_self {uf : Batteries.UnionFind} (u : Fin uf.size) :
    (UnionFind.compressWithSteps uf u).forest.rootD (UnionFind.compressWithSteps uf u).root.val =
      (UnionFind.compressWithSteps uf u).root.val := by
  rw [UnionFind.rootD_compressWithSteps, UnionFind.compressWithSteps_root,
    Batteries.UnionFind.rootD_rootD]

private theorem opCode_union_exec {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {p : Partition n} {s : UnionFind.State n} {x : Data 17} (xElem yElem : Fin n)
    (hb : x.regs rBase = b) (hn : x.regs rLen = n)
    (hm : MatchesState b n s x.mem) (hrep : UnionFind.Rep p s)
    (harg : argMatch (.union xElem yElem) x.regs) :
    ∃ y, ExecWithin w opCode x y (opCost s (.union xElem yElem)) ∧
      decodeOp (.union xElem yElem) y.regs =
        some (UnionFind.step s (.union xElem yElem)).answer ∧
      y.regs rBase = b ∧ y.regs rLen = n ∧
      MatchesState b n (UnionFind.step s (.union xElem yElem)).state y.mem ∧
      Modifies (Block.mk b (2 * n + 1)).footprint x.mem y.mem := by
  obtain ⟨ht1, ht0, hxreg, hyreg⟩ := harg
  wram_exec * [opCode]
  wram_call (twoFindsCode_exec hfit xElem yElem ..) [hb, hn, hxreg, hyreg, hm]
    with z ⟨hzb, hzn, hz1, hzpb, hzz, hzt0, hz_r1, hz_r2, hz_m, hz_mod⟩
  have hzt0' : z.regs rTag0 ≠ 0 := by rw [hzt0]; wram_simp; exact ht0
  have hzz' : z.regs rZero = 0 := hzz.trans (by wram_simp)
  wram_exec * [hzt0']
  let x' : Fin s.uf.size := ⟨xElem.val, s.size_eq.symm ▸ xElem.isLt⟩
  let c₁ := UnionFind.compressWithSteps s.uf x'
  have hsz₁ : c₁.forest.size = n := (UnionFind.compressWithSteps_size s.uf x').trans s.size_eq
  let y' : Fin c₁.forest.size := ⟨yElem.val, hsz₁.symm ▸ yElem.isLt⟩
  let c₂ := UnionFind.compressWithSteps c₁.forest y'
  have hsz₂ : c₂.forest.size = n := (UnionFind.compressWithSteps_size c₁.forest y').trans hsz₁
  let rx : Fin c₂.forest.size := ⟨c₁.root.val, (s.size_eq.trans hsz₂.symm) ▸ c₁.root.isLt⟩
  let ry : Fin c₂.forest.size := ⟨c₂.root.val, (hsz₁.trans hsz₂.symm) ▸ c₂.root.isLt⟩
  have hxroot : c₂.forest.parent rx.val = rx.val := Batteries.UnionFind.rootD_eq_self.mp
    ((UnionFind.rootD_compressWithSteps c₁.forest y' _).trans (compressWithSteps_rootD_self x'))
  have hyroot : c₂.forest.parent ry.val = ry.val :=
    Batteries.UnionFind.rootD_eq_self.mp (compressWithSteps_rootD_self y')
  have hvalid₂ : UnionFind.ValidRank c₂.forest :=
    (hrep.validRank.compressWithSteps x').compressWithSteps y'
  have hnc_pos : rx.val ≠ ry.val → 1 ≤ s.numComp := fun _ =>
    hrep.numComp_eq ▸ p.numComponents_pos (Nat.pos_of_ne_zero fun h0 => by
      have := xElem.isLt; omega)
  obtain ⟨w', hw', hw'_ans, hw'_m, hw'_mod⟩ :=
    linkCode_exec hfit (s := ⟨c₂.forest, hsz₂, s.numComp⟩) hvalid₂ hxroot hyroot
      (hrep.numComp_eq ▸ p.numComponents_le) hnc_pos hzb hzn hzpb hz1 hz_r1 hz_r2 hz_m
  have hmod_w : Modifies (Block.mk b (2 * n + 1)).footprint x.mem w'.mem := by
    wram_simp at hz_mod
    exact hz_mod.trans_self hw'_mod
  refine WP.of_execWithin hw'
    ⟨by simp only [opCost, UnionFind.step]; omega, ?_,
    (hw'.regs_eq (by decide)).trans hzb, (hw'.regs_eq (by decide)).trans hzn, hw'_m, hmod_w⟩
  change (if w'.regs rAns = 0 then some false else if w'.regs rAns = 1 then some true else none) =
    some (rx.val != ry.val)
  rw [hw'_ans]
  by_cases hxy : rx.val = ry.val
  · simp only [hxy, bne_self_eq_false, ↓reduceIte]
  · simp only [hxy, bne_iff_ne.mpr hxy, ↓reduceIte, Nat.one_ne_zero]

/-- Unbounded simulation theorem for `opCode` over `Basis.exact`: given `MatchesState b n s x.mem`
and `UnionFind.Rep p s` (without requiring global `Data.Bounded w`), every `DisjointSet.Op n`
executes within `opCost s o` instructions, decodes to `((spec n).stepFn p o).2`, preserves `rBase`
and `rLen`, updates `[b, b + 2 * n + 1)` to match `(UnionFind.step s o).state` (which represents
`((spec n).stepFn p o).1`), and modifies only `[b, b + 2 * n + 1)`. -/
theorem opCode_exec_of_matches {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {p : Partition n} {s : UnionFind.State n} {x : Data 17} (o : Op n)
    (hb : x.regs rBase = b) (hn : x.regs rLen = n)
    (hm : MatchesState b n s x.mem) (hrep : UnionFind.Rep p s)
    (harg : argMatch o x.regs) :
    ∃ y, ExecWithin w opCode x y (opCost s o) ∧
      decodeOp o y.regs = some ((spec n).stepFn p o).2 ∧
      y.regs rBase = b ∧ y.regs rLen = n ∧
      MatchesState b n (UnionFind.step s o).state y.mem ∧
      UnionFind.Rep ((spec n).stepFn p o).1 (UnionFind.step s o).state ∧
      Modifies (Block.mk b (2 * n + 1)).footprint x.mem y.mem := by
  have hcorr : (UnionFind.step s o).answer = ((spec n).stepFn p o).2 ∧
      UnionFind.Rep ((spec n).stepFn p o).1 (UnionFind.step s o).state := by
    have h := (UnionFind.impl n).correct_ofFn (s := p) (c := s) (o := o)
      (by rw [UnionFind.impl_rep]; exact hrep) trivial (rfl : UnionFind.Exec n s o _ _ _)
    rw [UnionFind.impl_rep] at h
    exact h
  suffices hwp : ∃ y, ExecWithin w opCode x y (opCost s o) ∧
      decodeOp o y.regs = some (UnionFind.step s o).answer ∧
      y.regs rBase = b ∧ y.regs rLen = n ∧
      MatchesState b n (UnionFind.step s o).state y.mem ∧
      Modifies (Block.mk b (2 * n + 1)).footprint x.mem y.mem by
    obtain ⟨y, hy, hdec, hby, hny, hmy, hmody⟩ := hwp
    exact ⟨y, hy, hdec.trans (congrArg some hcorr.1), hby, hny, hmy, hcorr.2, hmody⟩
  cases o with
  | numComponents =>
    have ht1 : x.regs rTag1 = 1 := harg
    wram_exec * [opCode]
    exact ⟨by simp only [opCost]; omega, by wram_simp [decodeOp, UnionFind.step],
      by wram_simp [hb], by wram_simp [hn], hm, Modifies.refl _ _⟩
  | same xElem yElem => exact opCode_same_exec hfit xElem yElem hb hn hm harg
  | union xElem yElem => exact opCode_union_exec hfit xElem yElem hb hn hm hrep harg

/-- Master simulation theorem for `opCode` over `Basis.exact`: every `DisjointSet.Op n` executes
within `opCost (stateOfMem b n x.mem) o` instructions, decodes to `((spec n).stepFn p o).2`,
preserves `Rep`, updates `stateOfMem` to `(UnionFind.step s o).state` exactly, and modifies only
`[b, b + 2 * n + 1)`. -/
theorem opCode_exec {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {p : Partition n} {x : Data 17} (o : Op n)
    (hr : Rep b n w p x) (harg : argMatch o x.regs) :
    ∃ y t, Exec w opCode x y t ∧
      decodeOp o y.regs = some ((spec n).stepFn p o).2 ∧
      Rep b n w ((spec n).stepFn p o).1 y ∧
      stateOfMem b n y.mem = (UnionFind.step (stateOfMem b n x.mem) o).state ∧
      Modifies (Block.mk b (2 * n + 1)).footprint x.mem y.mem ∧
      t ≤ opCost (stateOfMem b n x.mem) o := by
  obtain ⟨y, ⟨t, ht, he⟩, hdec, hby, hny, hmy, hrep', hmody⟩ :=
    opCode_exec_of_matches hfit o hr.base_eq hr.size_eq hr.matchesState hr.uf_rep harg
  exact ⟨y, t, he, hdec, Rep.of_matches (he.within.bounded hr.bounded) hby hny hmy hrep',
    hmy.stateOfMem_eq, hmody, ht⟩

/-! ## Parametric `WordRAM.StateTransitionImpl` builder -/

/-- Scale an abstract `UnionFind` per-operation charge by `15` and add the constant Word-RAM
dispatch overhead (`20` for `same`, `21` for `union`, `4` total for `numComponents`). -/
@[expose] def scaledCharge {n : ℕ} (chg : Partition n → Op n → ℕ) (p : Partition n) : Op n → ℕ
  | .same x y => 15 * chg p (.same x y) + 20
  | .union x y => 15 * chg p (.union x y) + 21
  | .numComponents => 4

/-- Build a `WordRAM.StateTransitionImpl subroutineCode (spec n)` over `Basis.exact` from any
state-only potential `pot : UnionFind.State n → ℕ` and abstract step inequality over
`UnionFind.step`, scaling the potential by `15` and charging `scaledCharge chg`. -/
@[expose] noncomputable def implOfAmortized {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    (pot : UnionFind.State n → ℕ) (initPot : ℕ) (chg : Partition n → Op n → ℕ)
    (hinit : 15 * pot (UnionFind.init n) ≤ initPot)
    (hstep : ∀ (p : Partition n) (s : UnionFind.State n) (o : Op n), UnionFind.Rep p s →
      (UnionFind.step s o).trace + pot (UnionFind.step s o).state ≤ chg p o + pot s) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode (spec n) w b ![n]
      (Partition.discrete n) :=
  Cslib.DataStructure.WordRAM.StateTransitionImpl.ofFn
    (space := 2 * n + 1) (spanTime := 5) (setupTime := 5 * n + 6) (initPotential := initPot)
    (charge := scaledCharge chg)
    (rep := Rep b n w)
    (potential := fun x => 15 * pot (stateOfMem b n x.mem))
    (encode := encodeOp)
    (argMatch := argMatch)
    (decode := decodeOp)
    (bounded := Rep.bounded)
    (arguments_fit := by
      intro _ o _ i _
      cases o with
      | numComponents =>
        simp only [encodeOp]
        split_ifs <;> fits
      | same x y | union x y =>
        have := x.isLt
        have := y.isLt
        simp only [encodeOp]
        split_ifs <;> fits)
    (encode_matches := by
      intro o regs
      cases o <;> simp +decide [argMatch, encodeOp])
    (rep_supported := fun hreg hmem hbdd hr =>
      hr.supported (hreg rBase rfl) (hreg rLen rfl) hmem hbdd)
    (potential_supported := fun _ hmem _ =>
      congrArg (15 * pot ·) (stateOfMem_congr hmem))
    (clear_nodup := by decide)
    (params_not_clear := fun j => by fin_cases j; decide)
    (incCur_eval := fun h1 hfit_c => by
      exact Cslib.DataStructure.WordRAM.incCurAdd_eval h1 hfit_c)
    (span_exec := fun _ hfr hpar => by
      obtain ⟨x₁, he, hmem, hb, hfr₁, hn₁⟩ := allocSpanCode_exec hfit hfr (hpar 0)
      exact ⟨x₁, he, hmem, hb, hfr₁, fun j => Fin.eq_zero j ▸ hn₁⟩)
    (setup_exec := fun {x₁} hbdd₁ hb₁ hfr₁ hpar₁ hzero => by
      obtain ⟨y, he, hfr_y, hrep_y, hm_y, hmod_y⟩ :=
        initSetupCode_exec hfit hbdd₁ hb₁ hfr₁ (hpar₁ 0) hzero
      exact ⟨y, he, hfr_y, hrep_y, by rw [hm_y.stateOfMem_eq]; exact hinit, hmod_y⟩)
    (step_exec := fun {p x} o hr _ harg => by
      obtain ⟨y, t, he, hdec, hrep, hst, hmod, ht⟩ := opCode_exec hfit o hr harg
      refine ⟨y, t, he, hdec, hrep, hmod, ?_⟩
      rw [hst]
      have hst_ineq := hstep p (stateOfMem b n x.mem) o hr.uf_rep
      cases o with
      | numComponents =>
        simp only [opCost] at ht
        simp only [scaledCharge, UnionFind.step]
        omega
      | same _ _ | union _ _ =>
        simp only [opCost] at ht
        simp only [scaledCharge]
        omega)

end Cslib.DataStructure.DisjointSet.WordRAM
