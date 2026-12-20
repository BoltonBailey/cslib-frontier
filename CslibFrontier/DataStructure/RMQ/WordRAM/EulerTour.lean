/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.RMQ.EulerTourLCA
public import CslibFrontier.DataStructure.RMQ.WordRAM.PM1MicroTable

import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.NatFarkas

/-!
# Linear-Time Word-RAM Euler Tour on CSR Rooted Trees

This module implements and verifies the iterative stack-based DFS Word-RAM routine
`eulerTourCode` over `Cslib.WordRAM.Basis.standard` (`Fin 28`). Given a rooted tree `T` on
`Fin n` (`n ≥ 1`) stored in Compressed Sparse Row (CSR) format `(childOffset, flatChildren)`,
`eulerTourCode` writes `T.eulerTour`, `T.eulerDepth`, and `T.firstOcc` in `64 * n + 24`
instructions and `7 * n - 2` workspace words.

## Main definitions

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.eulerTourCode`: iterative linear-time
  Word-RAM Euler tour builder on CSR rooted trees.

## Main results

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.eulerTourCode_spec`: exact correctness
  and `64 * n + 24` instruction bound matching `T.eulerTour`, `T.eulerDepth`, and `T.firstOcc`.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.eulerTourCode_not_readsWidth`,
  `eulerTourCode_isRandFree`: width-blindness and determinism of `eulerTourCode`.

## Implementation notes

* The loop invariant `EulerDFSInv` bundles the 12 loop-constant registers into `EulerDFSRegs` and
  tracks an explicit logical DFS stack of `(vertex, childIdx)` frames linked to `T.eulerRem` via
  named structures `EulerFrameWF` and `EulerFrameLink`.
* Shared tour-advancement (`eulerTour_next_step`, `eulerDFS_tour_mem_step`) and stack
  unvisited-subtree disjointness (`eulerDFS_not_isAncestor_of_unvis_frame`) lemmas are factored
  across the descend and ascend steps.
* Termination and the exact `64 * n + 24` instruction bound follow from the strictly decreasing
  potential `(2 * n - 1 - t) + (if sp = 0 then 0 else 1)`.
-/

public section

namespace Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

open Cslib.WordRAM Cslib.DataStructure.RMQ Reg

/-! ### Iterative Euler Tour Subprograms -/

/-- Descend branch of `eulerTourStepCode`: advance child cursor and push next child onto stack. -/
private def eulerTourDescendCode : Code .standard 28 := ram[
  w8 ← w6 + one;
  *w5 ← w8;
  w8 ← logBase + w6;
  w8 ← *w8;
  w9 ← blkSize + w0;
  *w9 ← w8;
  w9 ← padBase + w8;
  w9 ← *w9;
  w7 ← blkSq + w0;
  *w7 ← w9;
  w0 ← w0 + one;
  w2 ← w2 + one;
  w9 ← tourBase + w1;
  *w9 ← w8;
  w9 ← numBlk + w1;
  *w9 ← w2;
  w9 ← firstBase + w8;
  *w9 ← w1;
  w1 ← w1 + one ]

/-- Ascend branch of `eulerTourStepCode`: pop top vertex and emit parent revisit if stack nonempty.
-/
private def eulerTourAscendCode : Code .standard 28 := ram[
  w0 ← w3;
  if zero < w0 then [
    w2 ← w2 - one;
    w8 ← w0 - one;
    w8 ← blkSize + w8;
    w8 ← *w8;
    w9 ← tourBase + w1;
    *w9 ← w8;
    w9 ← numBlk + w1;
    *w9 ← w2;
    w1 ← w1 + one
  ] else [
    w2 ← w2
  ] ]

/-- One iteration of the iterative stack DFS in `eulerTourCode`: either descends to the next child
of the top stack vertex (pushing it and recording its first occurrence), or pops the finished
vertex and emits its parent if the stack remains nonempty. -/
private def eulerTourStepCode : Code .standard 28 := ram[
  w3 ← w0 - one;
  w4 ← blkSize + w3;
  w4 ← *w4;
  w5 ← blkSq + w3;
  w6 ← *w5;
  w7 ← padBase + w4;
  w7 ← w7 + one;
  w7 ← *w7;
  if w6 < w7 then [
    ⟪eulerTourDescendCode⟫
  ] else [
    ⟪eulerTourAscendCode⟫
  ] ]

/-- Linear-time iterative Word-RAM Euler tour builder on a CSR rooted tree:
takes `n` in `nVerts`, `root` in `w0`, `offBase` in `w1`, `childBase` in `w2`, and workspace
`etBase` in `w3`, writing `tour[0..2n-2]` at `tourBase = etBase + 2n`, `depth[0..2n-2]` at
`etBase + 4n - 1`, and `firstOcc[0..n-1]` at `firstBase = etBase + 6n - 2`, while leaving
`mLen = 2n - 1` and preserving registers `0..2` and `12, 15..17`. -/
def eulerTourCode : Code .standard 28 := ram[
  mLen ← two * nVerts;
  mLen ← mLen - one;
  padBase ← w1;
  logBase ← w2;
  blkSize ← w3;
  blkSq ← w3 + nVerts;
  tourBase ← blkSq + nVerts;
  numBlk ← tourBase + mLen;
  firstBase ← numBlk + mLen;
  *blkSize ← w0;
  w4 ← padBase + w0;
  w4 ← *w4;
  *blkSq ← w4;
  *tourBase ← w0;
  *numBlk ← zero;
  w4 ← firstBase + w0;
  *w4 ← zero;
  w0 ← one;
  w1 ← one;
  w2 ← zero;
  while zero < w0 do [
    ⟪eulerTourStepCode⟫
  ] ]

/-- `eulerTourCode` never reads physical word width. -/
theorem eulerTourCode_not_readsWidth : ¬eulerTourCode.ReadsWidth := by decide

/-- `eulerTourCode` is deterministic (`rand`-free). -/
theorem eulerTourCode_isRandFree : eulerTourCode.IsRandFree := by decide

/-! ### DFS Stack Invariants and Shared Helpers -/

/-- Loop-constant register invariant for the iterative Euler tour DFS (all 12 registers `< 15`). -/
private structure EulerDFSRegs (n offBase childBase etBase : ℕ) (regs : Fin 28 → ℕ) : Prop where
  h0 : regs zero = 0
  h1 : regs one = 1
  h2 : regs two = 2
  hn : regs nVerts = n
  hm : regs mLen = 2 * n - 1
  hoff : regs padBase = offBase
  hch : regs logBase = childBase
  hsn : regs blkSize = etBase
  hse : regs blkSq = etBase + n
  htb : regs tourBase = etBase + 2 * n
  hdb : regs numBlk = etBase + 4 * n - 1
  hfb : regs firstBase = etBase + 6 * n - 2

/-- Transport `EulerDFSRegs` across any state update preserving registers `< 15`. -/
private theorem EulerDFSRegs.of_eq_lt15 {n offBase childBase etBase : ℕ} {r1 r2 : Fin 28 → ℕ}
    (h : EulerDFSRegs n offBase childBase etBase r1)
    (heq : ∀ r : Fin 28, r.val < 15 → r2 r = r1 r) :
    EulerDFSRegs n offBase childBase etBase r2 :=
  ⟨(heq zero (by decide)).trans h.h0, (heq one (by decide)).trans h.h1,
   (heq two (by decide)).trans h.h2, (heq nVerts (by decide)).trans h.hn,
   (heq mLen (by decide)).trans h.hm, (heq padBase (by decide)).trans h.hoff,
   (heq logBase (by decide)).trans h.hch, (heq blkSize (by decide)).trans h.hsn,
   (heq blkSq (by decide)).trans h.hse, (heq tourBase (by decide)).trans h.htb,
   (heq numBlk (by decide)).trans h.hdb, (heq firstBase (by decide)).trans h.hfb⟩

/-- Well-formedness of a single DFS stack frame `(u, idx)` at depth `d` in memory. -/
private structure EulerFrameWF {n : ℕ} (T : RootedTree n) (etBase d : ℕ) (f : Fin n × ℕ)
    (mem : ℕ → ℕ) : Prop where
  idx_le : f.2 ≤ (T.children f.1).length
  depth_eq : T.depth f.1 = d
  node_mem : mem (etBase + d) = f.1.val
  edge_mem : mem (etBase + n + d) = T.childOffset f.1.val + f.2

/-- Transport `EulerFrameWF` across a memory update that preserves the frame's two cells. -/
private theorem EulerFrameWF.of_mem_eq {n etBase d : ℕ} {T : RootedTree n} {f : Fin n × ℕ}
    {m1 m2 : ℕ → ℕ} (h : EulerFrameWF T etBase d f m1)
    (hnode : m2 (etBase + d) = m1 (etBase + d))
    (hedge : m2 (etBase + n + d) = m1 (etBase + n + d)) :
    EulerFrameWF T etBase d f m2 :=
  ⟨h.idx_le, h.depth_eq, hnode.trans h.node_mem, hedge.trans h.edge_mem⟩

/-- Parent-child linkage between adjacent DFS stack frames `child` and `par`. -/
private structure EulerFrameLink {n : ℕ} (T : RootedTree n) (child par : Fin n × ℕ) : Prop where
  mem_take : child.1 ∈ (T.children par.1).take par.2
  parent_eq : T.parent child.1 = par.1
  ne_root : child.1 ≠ T.root

/-- Logical invariant for the iterative Euler tour DFS on `T : RootedTree n` with stack `stk`
(head = top of stack). -/
private structure EulerDFSInv {n : ℕ} (T : RootedTree n) (offBase childBase etBase : ℕ)
    (m0 : ℕ → ℕ) (stk : List (Fin n × ℕ)) (z : Data 28) : Prop where
  hregs : EulerDFSRegs n offBase childBase etBase z.regs
  hsp : z.regs w0 = stk.length
  ht_pos : 1 ≤ z.regs w1
  ht_le : z.regs w1 ≤ 2 * n - 1
  hcurD : ∀ hne : stk ≠ [], z.regs w2 = T.depth (stk.head hne).1 ∧ z.regs w2 = stk.length - 1
  hstk_wf : ∀ j (hj : j < stk.length),
    EulerFrameWF T etBase (stk.length - 1 - j) (stk[j]'hj) z.mem
  hstk_link : ∀ j (hj : j + 1 < stk.length),
    EulerFrameLink T (stk[j]'(by nat_farkas)) (stk[j + 1]'hj)
  htour_eq : T.eulerTour.take (z.regs w1) ++
      T.eulerRem (stk.map fun f => (f.1, (T.children f.1).drop f.2)) = T.eulerTour
  htour_mem : ∀ i (hi : i < z.regs w1),
    z.mem (etBase + 2 * n + i) =
      (T.eulerTour[i]'(T.length_eulerTour.symm ▸ hi.trans_le ht_le)).val ∧
    z.mem (etBase + 4 * n - 1 + i) = T.eulerDepth i
  hfirst_mem : ∀ v : Fin n, v ∈ T.eulerTour.take (z.regs w1) →
    z.mem (etBase + 6 * n - 2 + v.val) = T.firstOcc v
  hunvis : ∀ j (hj : j < stk.length), ∀ c ∈ (T.children (stk[j]'hj).1).drop (stk[j]'hj).2,
    ∀ i (hi : i < z.regs w1),
      ¬T.IsAncestor c (T.eulerTour[i]'(T.length_eulerTour.symm ▸ hi.trans_le ht_le))
  hstk_seen : ∀ f ∈ stk, f.1 ∈ T.eulerTour.take (z.regs w1)
  hframe : ∀ a, ¬(etBase ≤ a ∧ a < etBase + 7 * n - 2) → z.mem a = m0 a

/-- Shared step lemma: if `T.eulerTour.take t ++ (x :: rem) = T.eulerTour`, then `t < 2 * n - 1`,
`T.eulerTour[t] = x`, and `T.eulerTour.take (t + 1) = T.eulerTour.take t ++ [x]`. -/
private theorem eulerTour_next_step {n : ℕ} (T : RootedTree n) {t : ℕ} {x : Fin n}
    {rem : List (Fin n)} (ht_le : t ≤ 2 * n - 1)
    (heq : T.eulerTour.take t ++ x :: rem = T.eulerTour) :
    ∃ ht_lt : t < 2 * n - 1,
      T.eulerTour[t]'(T.length_eulerTour.symm ▸ ht_lt) = x ∧
      T.eulerTour.take (t + 1) = T.eulerTour.take t ++ [x] := by
  have htake_len : (T.eulerTour.take t).length = t := by
    rw [List.length_take, T.length_eulerTour]
    exact Nat.min_eq_left ht_le
  have ht_lt : t < 2 * n - 1 := by
    have hlen := congrArg List.length heq
    rw [List.length_append, htake_len, List.length_cons, T.length_eulerTour] at hlen
    nat_farkas
  have htour_t : T.eulerTour[t]'(T.length_eulerTour.symm ▸ ht_lt) = x := by
    have h1 := congrArg (fun l => l[t]?) heq
    rw [List.getElem?_append_right (by rw [htake_len]), htake_len, Nat.sub_self,
      List.getElem?_cons_zero, List.getElem?_eq_getElem (T.length_eulerTour.symm ▸ ht_lt)] at h1
    exact (Option.some.inj h1).symm
  refine ⟨ht_lt, htour_t, ?_⟩
  rw [List.take_add_one, List.getElem?_eq_getElem (T.length_eulerTour.symm ▸ ht_lt), htour_t]
  rfl

/-- Shared memory-step lemma extending `htour_mem` from prefix `t` to `t + 1`. -/
private theorem eulerDFS_tour_mem_step {n etBase t : ℕ} (T : RootedTree n) {x : Fin n}
    {m m' : ℕ → ℕ} (ht_lt : t < 2 * n - 1)
    (htour_t : T.eulerTour[t]'(T.length_eulerTour.symm ▸ ht_lt) = x)
    (hold : ∀ i (hi : i < t),
      m (etBase + 2 * n + i) = (T.eulerTour[i]'(T.length_eulerTour.symm ▸ lt_trans hi ht_lt)).val ∧
      m (etBase + 4 * n - 1 + i) = T.eulerDepth i)
    (ht_v : m' (etBase + 2 * n + t) = x.val)
    (ht_d : m' (etBase + 4 * n - 1 + t) = T.depth x)
    (hprev_v : ∀ i < t, m' (etBase + 2 * n + i) = m (etBase + 2 * n + i))
    (hprev_d : ∀ i < t, m' (etBase + 4 * n - 1 + i) = m (etBase + 4 * n - 1 + i)) :
    ∀ i (hi : i < t + 1),
      m' (etBase + 2 * n + i) = (T.eulerTour[i]'(T.length_eulerTour.symm ▸ by nat_farkas)).val ∧
      m' (etBase + 4 * n - 1 + i) = T.eulerDepth i := by
  intro i hi
  by_cases hit : i = t
  · subst hit
    refine ⟨ht_v.trans (congrArg Fin.val htour_t.symm), ?_⟩
    unfold RootedTree.eulerDepth
    rw [List.getElem?_eq_getElem (T.length_eulerTour.symm ▸ ht_lt), htour_t]
    exact ht_d
  · have hilt : i < t := by nat_farkas
    exact ⟨(hprev_v i hilt).trans (hold i hilt).1, (hprev_d i hilt).trans (hold i hilt).2⟩

/-- Every deeper frame on a linked DFS stack is a descendant of every shallower frame. -/
private theorem eulerDFS_isAncestor_of_link {n : ℕ} (T : RootedTree n) {stk : List (Fin n × ℕ)}
    (hstk_link : ∀ j (hj : j + 1 < stk.length),
      EulerFrameLink T (stk[j]'(by nat_farkas)) (stk[j + 1]'hj)) :
    ∀ {a b : ℕ} (ha : a < stk.length) (hb : b < stk.length), a ≤ b →
      T.IsAncestor (stk[b]'hb).1 (stk[a]'ha).1 := by
  suffices ∀ d {a b : ℕ} (ha : a < stk.length) (hb : b < stk.length), b - a ≤ d → a ≤ b →
      T.IsAncestor (stk[b]'hb).1 (stk[a]'ha).1 from
    fun {a b} ha hb hab => this (b - a) ha hb le_rfl hab
  intro d
  induction d with
  | zero =>
    intro a b ha hb hdiff hab
    have hba : b = a := by nat_farkas
    subst hba
    exact T.isAncestor_refl _
  | succ d ih =>
    intro a b ha hb hdiff hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact T.isAncestor_refl _
    · have hb1 : b - 1 < stk.length := by nat_farkas
      have hlink := hstk_link (b - 1) (by nat_farkas)
      have hpar := hlink.parent_eq
      have hbeq : b - 1 + 1 = b := by nat_farkas
      simp only [hbeq] at hpar
      exact T.isAncestor_trans
        ((T.isAncestor_iff_eq_or_parent _ _).mpr
          (Or.inr ⟨hlink.ne_root, hpar ▸ T.isAncestor_refl _⟩))
        (ih ha hb1 (by nat_farkas) (by nat_farkas))

/-- Shared unvisited-frame disjointness lemma: on a linked DFS stack, any unvisited child `c'` of
`stk[k + 1]` is disjoint from every descendant `v` of `stk[a]` (`a ≤ k`). -/
private theorem eulerDFS_not_isAncestor_of_unvis_frame {n : ℕ} (T : RootedTree n)
    {stk : List (Fin n × ℕ)}
    (hstk_link : ∀ j (hj : j + 1 < stk.length),
      EulerFrameLink T (stk[j]'(by nat_farkas)) (stk[j + 1]'hj))
    {a k : ℕ} (ha : a < stk.length) (hk : k + 1 < stk.length) (hak : a ≤ k)
    {c' v : Fin n} (hc' : c' ∈ (T.children (stk[k + 1]'hk).1).drop (stk[k + 1]'hk).2)
    (hv : T.IsAncestor (stk[a]'ha).1 v) :
    ¬T.IsAncestor c' v := by
  have hlink := hstk_link k hk
  have hnod := T.children_nodup (stk[k + 1]'hk).1
  rw [← List.take_append_drop (stk[k + 1]'hk).2 (T.children _), List.nodup_append] at hnod
  have hne : c' ≠ (stk[k]'(by nat_farkas)).1 := fun he =>
    hnod.2.2 _ hlink.mem_take _ (he ▸ hc') rfl
  have hanc_k := T.isAncestor_trans
    (eulerDFS_isAncestor_of_link T hstk_link ha (by nat_farkas) hak) hv
  exact fun hanc => T.disjoint_descendants_of_ne_children (List.mem_of_mem_drop hc')
    (List.mem_of_mem_take hlink.mem_take) hne hanc hanc_k

/-! ### Descend, Ascend, and Step Specifications -/

/-- Pointwise memory postcondition of `eulerTourDescendCode`. -/
private structure EulerDescendMem (etBase n sp t edgeVal cVal offCVal : ℕ)
    (m0 m1 : ℕ → ℕ) : Prop where
  edge_prev : m1 (etBase + n + (sp - 1)) = edgeVal + 1
  node_new : m1 (etBase + sp) = cVal
  edge_new : m1 (etBase + n + sp) = offCVal
  tour_new : m1 (etBase + 2 * n + t) = cVal
  depth_new : m1 (etBase + 4 * n - 1 + t) = sp
  first_new : m1 (etBase + 6 * n - 2 + cVal) = t
  other : ∀ a, a ≠ etBase + n + (sp - 1) → a ≠ etBase + sp → a ≠ etBase + n + sp →
    a ≠ etBase + 2 * n + t → a ≠ etBase + 4 * n - 1 + t → a ≠ etBase + 6 * n - 2 + cVal →
    m1 a = m0 a

/-- Pure execution lemma for `eulerTourDescendCode`: executes the 19 straight-line instructions
and returns the exact updated registers and pointwise memory specification. -/
private theorem eulerTourDescendCode_exec {w offBase childBase etBase n sp t edgeVal cVal
    offCVal : ℕ} {z1 : Data 28}
    (hn : 1 ≤ n) (hoff_disj : offBase + (n + 1) ≤ etBase)
    (hch_disj : childBase + (n - 1) ≤ etBase) (hfit : Fits w (etBase + 7 * n))
    (hsp_pos : 1 ≤ sp) (hsp_lt : sp < n) (ht_lt : t < 2 * n - 1)
    (he_lt : edgeVal < n - 1) (hc_lt : cVal < n)
    (hr : EulerDFSRegs n offBase childBase etBase z1.regs)
    (hw0 : z1.regs w0 = sp) (hw1 : z1.regs w1 = t) (hw2 : z1.regs w2 = sp - 1)
    (hw5 : z1.regs w5 = etBase + n + (sp - 1)) (hw6 : z1.regs w6 = edgeVal)
    (hmem_ch : z1.mem (childBase + edgeVal) = cVal)
    (hmem_offc : z1.mem (offBase + cVal) = offCVal) :
    ∃ z', ExecWithin w eulerTourDescendCode z1 z' 19 ∧
      (∀ r : Fin 28, r.val < 18 → z'.regs r = z1.regs r) ∧
      z'.regs w0 = sp + 1 ∧ z'.regs w1 = t + 1 ∧ z'.regs w2 = sp ∧
      EulerDescendMem etBase n sp t edgeVal cVal offCVal z1.mem z'.mem := by
  have h1 : Function.update z1.mem (etBase + n + (sp - 1)) (edgeVal + 1)
      (childBase + edgeVal) = cVal := by
    rw [Function.update_of_ne (by nat_farkas), hmem_ch]
  have h2 : Function.update (Function.update z1.mem (etBase + n + (sp - 1)) (edgeVal + 1))
      (etBase + sp) cVal (offBase + cVal) = offCVal := by
    rw [Function.update_of_ne (by nat_farkas), Function.update_of_ne (by nat_farkas), hmem_offc]
  wram_exec * (disch := nat_farkas_disch) [eulerTourDescendCode, hr.h1, hr.hoff, hr.hch, hr.hsn,
    hr.hse, hr.htb, hr.hdb, hr.hfb, hw0, hw1, hw2, hw5, hw6, h1, h2]
  refine ⟨fun r hr18 => by
      simp (discharger := decide) only [Data.write_regs, regs_set_of_lt18 hr18],
    by wram_simp, by wram_simp,
    by
      wram_simp
      nat_farkas,
    ⟨by wram_simp (disch := nat_farkas_disch), by wram_simp (disch := nat_farkas_disch),
      by wram_simp (disch := nat_farkas_disch), by wram_simp (disch := nat_farkas_disch),
      by
        wram_simp (disch := nat_farkas_disch)
        nat_farkas,
      by wram_simp (disch := nat_farkas_disch),
      fun a h1 h2 h3 h4 h5 h6 => by wram_simp (disch := nat_farkas_disch) [h1, h2, h3, h4, h5, h6]⟩⟩

/-- Pure invariant preservation lemma for `hunvis` across one DFS descend step. -/
private theorem eulerDFS_hunvis_descend {n : ℕ} (T : RootedTree n)
    {u : Fin n} {idx t : ℕ} {rest : List (Fin n × ℕ)}
    (hidx_lt : idx < (T.children u).length) (ht_lt : t < 2 * n - 1)
    (htour_t : T.eulerTour[t]'(T.length_eulerTour.symm ▸ ht_lt) = (T.children u)[idx]'hidx_lt)
    (hstk_link : ∀ j (hj : j + 1 < ((u, idx) :: rest).length),
      EulerFrameLink T (((u, idx) :: rest)[j]'(by nat_farkas)) (((u, idx) :: rest)[j + 1]'hj))
    (hunvis : ∀ j (hj : j < ((u, idx) :: rest).length),
      ∀ c ∈ (T.children (((u, idx) :: rest)[j]'hj).1).drop (((u, idx) :: rest)[j]'hj).2,
      ∀ i (hi : i < t),
        ¬T.IsAncestor c (T.eulerTour[i]'(T.length_eulerTour.symm ▸ lt_trans hi ht_lt))) :
    ∀ j (hj : j < (((T.children u)[idx]'hidx_lt, 0) :: (u, idx + 1) :: rest).length),
      ∀ c' ∈ (T.children ((((T.children u)[idx]'hidx_lt, 0) :: (u, idx + 1) :: rest)[j]'hj).1).drop
          ((((T.children u)[idx]'hidx_lt, 0) :: (u, idx + 1) :: rest)[j]'hj).2,
      ∀ i (hi : i < t + 1),
        ¬T.IsAncestor c' (T.eulerTour[i]'(T.length_eulerTour.symm ▸ by nat_farkas)) := by
  set stk : List (Fin n × ℕ) := (u, idx) :: rest
  set c := (T.children u)[idx]'hidx_lt
  set stk' : List (Fin n × ℕ) := (c, 0) :: (u, idx + 1) :: rest
  have hc_mem : c ∈ T.children u := List.getElem_mem hidx_lt
  have hdrop_eq : (T.children u).drop idx = c :: (T.children u).drop (idx + 1) :=
    List.drop_eq_getElem_cons hidx_lt
  intro j hj c' hc' i hi'
  by_cases hit : i = t
  · subst hit
    rw [htour_t]
    rcases j with _ | _ | j
    · simp only [stk', List.getElem_cons_zero, List.drop_zero] at hc'
      have hdc' := T.depth_of_mem_children hc'
      intro hanc
      have := hanc.depth_le
      nat_farkas
    · simp only [stk', List.getElem_cons_succ, List.getElem_cons_zero] at hc'
      have hnod_drop : (c :: (T.children u).drop (idx + 1)).Nodup := by
        rw [← hdrop_eq]
        exact (List.drop_sublist idx (T.children u)).nodup (T.children_nodup u)
      have hne_cc' : c' ≠ c := fun he => (List.nodup_cons.mp hnod_drop).1 (he ▸ hc')
      exact fun hanc => T.disjoint_descendants_of_ne_children (List.mem_of_mem_drop hc') hc_mem
        hne_cc' hanc (T.isAncestor_refl c)
    · have hj_old : j + 1 < stk.length := by
        simp only [stk', stk, List.length_cons] at hj ⊢
        nat_farkas
      exact eulerDFS_not_isAncestor_of_unvis_frame T hstk_link (a := 0) (k := j) (by simp [stk])
        hj_old (Nat.zero_le _) (by simpa [stk', stk] using hc')
        (T.isAncestor_of_mem_children hc_mem)
  · have hilt : i < t := by nat_farkas
    rcases j with _ | _ | j
    · simp only [stk', List.getElem_cons_zero, List.drop_zero] at hc'
      exact fun hanc => hunvis 0 (by simp [stk]) c (by
          simp only [stk, List.getElem_cons_zero, hdrop_eq]
          exact List.mem_cons_self ..) i hilt
        (T.isAncestor_trans (T.isAncestor_of_mem_children hc') hanc)
    · simp only [stk', List.getElem_cons_succ, List.getElem_cons_zero] at hc'
      exact hunvis 0 (by simp [stk]) c' (by
        simp only [stk, List.getElem_cons_zero, hdrop_eq]
        exact List.mem_cons_of_mem c hc') i hilt
    · have hj_old : j + 1 < stk.length := by
        simp only [stk', stk, List.length_cons] at hj ⊢
        nat_farkas
      exact hunvis (j + 1) hj_old c' (by simpa [stk', stk] using hc') i hilt

private theorem eulerTourDescendCode_spec {w n offBase childBase etBase : ℕ}
    (T : RootedTree n) (hn : 1 ≤ n)
    (hoff_disj : offBase + (n + 1) ≤ etBase) (hch_disj : childBase + (n - 1) ≤ etBase)
    (hfit : Fits w (etBase + 7 * n)) {m0 : ℕ → ℕ}
    (hoff_mem : ∀ u ≤ n, m0 (offBase + u) = T.childOffset u)
    (hch_mem : ∀ e (he : e < n - 1),
      m0 (childBase + e) = (T.flatChildren[e]'(T.length_flatChildren.symm ▸ he)).val)
    {u : Fin n} {idx : ℕ} {rest : List (Fin n × ℕ)} {z z1 : Data 28}
    (hinv : EulerDFSInv T offBase childBase etBase m0 ((u, idx) :: rest) z)
    (hidx_lt : idx < (T.children u).length) (hmem_eq : z1.mem = z.mem)
    (hregs_lt : ∀ r : Fin 28, r.val < 18 → z1.regs r = z.regs r)
    (hw0 : z1.regs w0 = ((u, idx) :: rest).length) (hw1 : z1.regs w1 = z.regs w1)
    (hw2 : z1.regs w2 = ((u, idx) :: rest).length - 1)
    (hw5 : z1.regs w5 = etBase + n + (((u, idx) :: rest).length - 1))
    (hw6 : z1.regs w6 = T.childOffset u.val + idx) :
    ∃ z', ExecWithin w eulerTourDescendCode z1 z' 19 ∧
      EulerDFSInv T offBase childBase etBase m0
        (((T.children u)[idx]'hidx_lt, 0) :: (u, idx + 1) :: rest) z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      (2 * n - 1 - z'.regs w1) + (if z'.regs w0 = 0 then 0 else 1) <
        (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1) := by
  set stk : List (Fin n × ℕ) := (u, idx) :: rest
  set sp := stk.length
  set t := z.regs w1
  set c := (T.children u)[idx]'hidx_lt
  set stk' : List (Fin n × ℕ) := (c, 0) :: (u, idx + 1) :: rest
  have hsp_pos : 1 ≤ sp := Nat.succ_pos _
  have htop_wf := hinv.hstk_wf 0 (by simp [stk])
  simp only [stk, List.getElem_cons_zero, Nat.sub_zero] at htop_wf
  have hc_mem : c ∈ T.children u := List.getElem_mem hidx_lt
  obtain ⟨hc_ne, hc_par⟩ := (T.mem_children_iff u c).mp hc_mem
  have hdc : T.depth c = sp := by
    rw [T.depth_of_mem_children hc_mem, htop_wf.depth_eq, Nat.sub_add_cancel hsp_pos]
  have hsp_lt_n : sp < n := hdc ▸ T.depth_lt c
  have hdrop_eq := List.drop_eq_getElem_cons hidx_lt
  have hrem_push : T.eulerRem (stk.map fun f => (f.1, (T.children f.1).drop f.2)) =
      c :: T.eulerRem (stk'.map fun f => (f.1, (T.children f.1).drop f.2)) := by
    simpa only [stk, stk', List.map_cons, hdrop_eq, List.drop_zero] using
      T.eulerRem_push u c ((T.children u).drop (idx + 1)) _
  obtain ⟨ht_lt, htour_t, htake_succ⟩ :=
    eulerTour_next_step T hinv.ht_le (hrem_push ▸ hinv.htour_eq)
  have hnot_c : ∀ i (hi : i < t),
      T.eulerTour[i]'(T.length_eulerTour.symm ▸ lt_trans hi ht_lt) ≠ c := fun i hi heq =>
    hinv.hunvis 0 (by simp [stk]) c (hdrop_eq ▸ List.mem_cons_self) i hi (heq ▸ T.isAncestor_refl c)
  have hflat_e := T.flatChildren_getElem u hidx_lt
  have he_lt : T.childOffset u.val + idx < n - 1 := T.length_flatChildren ▸ hflat_e.1
  obtain ⟨z', hexec, hregs', hw0', hw1', hw2', hm⟩ := eulerTourDescendCode_exec
    hn hoff_disj hch_disj hfit hsp_pos hsp_lt_n ht_lt he_lt c.isLt
    (hinv.hregs.of_eq_lt15 fun r hr => hregs_lt r (by nat_farkas)) hw0 hw1 hw2 hw5 hw6
    (hmem_eq.symm ▸ (hinv.hframe _ (by nat_farkas)).trans ((hch_mem _ he_lt).trans
      (congrArg Fin.val hflat_e.2)))
    (hmem_eq.symm ▸ (hinv.hframe _ (by nat_farkas)).trans (hoff_mem c.val (le_of_lt c.isLt)))
  rw [hmem_eq] at hm
  have hr_eq : ∀ r : Fin 28, r.val < 18 → z'.regs r = z.regs r := fun r hr =>
    (hregs' r hr).trans (hregs_lt r hr)
  refine ⟨z', hexec, ⟨hinv.hregs.of_eq_lt15 fun r hr => hr_eq r (by nat_farkas), hw0',
      hw1'.symm ▸ Nat.succ_pos t, hw1'.symm ▸ ht_lt,
      fun _ => ⟨by simpa [stk', hw2'] using hdc.symm, by simpa [stk', sp, stk] using hw2'⟩,
      fun j hj => by
        rcases j with _ | _ | j
        · simpa [stk', sp, stk] using EulerFrameWF.mk (T := T) (etBase := etBase) (d := sp)
            (f := (c, 0)) (mem := z'.mem) (Nat.zero_le _) hdc hm.node_new
            (by simpa using hm.edge_new)
        · simpa [stk', sp, stk, show sp + 1 - 1 - 1 = sp - 1 by nat_farkas] using
            EulerFrameWF.mk (T := T) (etBase := etBase) (d := sp - 1) (f := (u, idx + 1))
              (mem := z'.mem) hidx_lt htop_wf.depth_eq
              (Eq.trans (by apply hm.other <;> nat_farkas) htop_wf.node_mem)
              (by simpa [Nat.add_assoc] using hm.edge_prev)
        · have hj_old : j + 1 < sp := Nat.lt_of_succ_lt_succ hj
          simpa [stk', stk, show stk'.length - 1 - (j + 2) = stk.length - 1 - (j + 1) by
            simp only [stk', stk, List.length_cons, Nat.succ_sub_succ, Nat.sub_zero]] using
            (hinv.hstk_wf (j + 1) hj_old).of_mem_eq
              (by apply hm.other <;> nat_farkas) (by apply hm.other <;> nat_farkas),
      fun j hj => by
        rcases j with _ | j
        · refine ⟨?_, hc_par, hc_ne⟩
          simp only [stk', List.getElem_cons_zero, List.getElem_cons_succ, List.take_add_one,
            List.getElem?_eq_getElem hidx_lt]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        · have hl := hinv.hstk_link j (Nat.lt_of_succ_lt_succ hj)
          cases j with | zero => exact ⟨hl.mem_take, hl.parent_eq, hl.ne_root⟩ | succ _ => exact hl,
      by simpa only [hw1', htake_succ, List.append_assoc, List.singleton_append, ← hrem_push] using
        hinv.htour_eq,
      fun i hi => eulerDFS_tour_mem_step T ht_lt htour_t hinv.htour_mem hm.tour_new
        (hm.depth_new.trans hdc.symm) (fun _ _ => by apply hm.other <;> nat_farkas)
        (fun _ _ => by apply hm.other <;> nat_farkas) i (hw1' ▸ hi),
      fun v hv => by
        rcases List.mem_append.mp (htake_succ ▸ (hw1' ▸ hv)) with hv_old | hv_c
        · have hne_vc : v ≠ c := fun he => by
            subst he
            obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hv_old
            rw [List.length_take] at hi
            exact hnot_c i (lt_of_lt_of_le hi (Nat.min_le_left _ _))
              (by simpa [List.getElem_take] using hget)
          refine (hm.other _ ?_ ?_ ?_ ?_ ?_
            fun h => hne_vc (Fin.ext (Nat.add_left_cancel h))).trans (hinv.hfirst_mem v hv_old)
          all_goals nat_farkas
        · exact (List.mem_singleton.mp hv_c).symm ▸ hm.first_new.trans
            ((List.findIdx_eq (T.length_eulerTour.symm ▸ ht_lt)).mpr
              ⟨by simp [htour_t], fun i hi => by simp [hnot_c i hi]⟩).symm,
      fun j hj c' hc' i hi => eulerDFS_hunvis_descend T hidx_lt ht_lt htour_t
        hinv.hstk_link hinv.hunvis j hj c' hc' i (hw1' ▸ hi),
      fun f hf => (hw1'.symm ▸ htake_succ.symm ▸ List.mem_append).mpr (by
        rcases List.mem_cons.mp hf with rfl | hf1
        · exact Or.inr (List.mem_singleton_self _)
        · rcases List.mem_cons.mp hf1 with rfl | hf2
          · exact Or.inl (hinv.hstk_seen (u, idx) (by simp [stk]))
          · exact Or.inl (hinv.hstk_seen f (by simp [stk, hf2]))),
      fun a ha => Eq.trans (by apply hm.other <;> nat_farkas) (hinv.hframe a ha)⟩,
    fun r _ hr18 => hr_eq r hr18, by
      simpa [hw0', hw1', hinv.hsp, show sp + 1 ≠ 0 by nat_farkas,
        show sp ≠ 0 by nat_farkas, t] using (by nat_farkas : 2 * n - 1 - (t + 1) < 2 * n - 1 - t)⟩

private theorem eulerTourAscendCode_spec {w n offBase childBase etBase : ℕ}
    (T : RootedTree n) (hn : 1 ≤ n) (hfit : Fits w (etBase + 7 * n)) {m0 : ℕ → ℕ}
    {u : Fin n} {idx : ℕ} {rest : List (Fin n × ℕ)} {z z1 : Data 28}
    (hinv : EulerDFSInv T offBase childBase etBase m0 ((u, idx) :: rest) z)
    (hidx_eq : idx = (T.children u).length) (hmem_eq : z1.mem = z.mem)
    (hregs_lt : ∀ r : Fin 28, r.val < 18 → z1.regs r = z.regs r)
    (hw1 : z1.regs w1 = z.regs w1)
    (hw2 : z1.regs w2 = ((u, idx) :: rest).length - 1)
    (hw3 : z1.regs w3 = ((u, idx) :: rest).length - 1) :
    ∃ z', ExecWithin w eulerTourAscendCode z1 z' 14 ∧
      EulerDFSInv T offBase childBase etBase m0 rest z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      (2 * n - 1 - z'.regs w1) + (if z'.regs w0 = 0 then 0 else 1) <
        (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1) := by
  set t := z.regs w1
  have hsp_le_n : ((u, idx) :: rest).length ≤ n := by
    have hdu : T.depth u = ((u, idx) :: rest).length - 1 := (hinv.hstk_wf 0 (by simp)).depth_eq
    nat_farkas [T.depth_lt u]
  have hdrop_nil : (T.children u).drop idx = [] := by rw [hidx_eq, List.drop_length]
  have hr1 : EulerDFSRegs n offBase childBase etBase z1.regs :=
    hinv.hregs.of_eq_lt15 fun r hr => hregs_lt r (by nat_farkas)
  cases rest with
  | nil =>
    have hsp1 : z.regs w0 = 1 := hinv.hsp
    wram_exec * (disch := nat_farkas_disch) [eulerTourAscendCode, hr1.h0, hw2,
      show z1.regs w3 = 0 by simpa using hw3]
    have hw1' : ((z1.set w0 0).set w2 ([(u, idx)].length - 1)).regs w1 = z.regs w1 := by
      wram_simp [hw1, t]
    refine ⟨⟨hr1.of_eq_lt15 fun r hr => by
          simp (discharger := decide) only [regs_set_of_lt18 (by nat_farkas : r.val < 18)],
        by wram_simp [List.length_nil], hw1'.symm ▸ hinv.ht_pos, hw1'.symm ▸ hinv.ht_le,
        fun hne => absurd rfl hne, fun _ hj => by simp at hj, fun _ hj => by simp at hj,
        hw1'.symm ▸ by
          simpa [RootedTree.eulerRem, hdrop_nil, T.eulerRem_done] using hinv.htour_eq,
        fun i hi => hmem_eq.symm ▸ hinv.htour_mem i (hw1' ▸ hi),
        fun v hv => hmem_eq.symm ▸ hinv.hfirst_mem v (hw1' ▸ hv),
        fun _ hj => by simp at hj, fun _ hf => by simp at hf, hmem_eq.symm ▸ hinv.hframe⟩,
      fun r _ hr18 => (by simp (discharger := decide) only [regs_set_of_lt18 hr18] : _ = _).trans
        (hregs_lt r hr18),
      by wram_simp [hsp1, hw1, Nat.lt_succ_self]⟩
  | cons pf rest' =>
    rcases pf with ⟨p, pidx⟩
    set sp := ((u, idx) :: (p, pidx) :: rest').length
    have hsp_eq : z.regs w0 = sp := hinv.hsp
    have hsp_ge2 : 2 ≤ sp := Nat.succ_le_succ (Nat.succ_pos _)
    have hpar_wf := hinv.hstk_wf 1 (by simp)
    have hdp : T.depth p = sp - 1 - 1 := hpar_wf.depth_eq
    have hmem_p : z1.mem (etBase + (sp - 1 - 1)) = p.val := hmem_eq.symm ▸ hpar_wf.node_mem
    have hrem_pop : T.eulerRem (((u, idx) :: (p, pidx) :: rest').map fun f =>
        (f.1, (T.children f.1).drop f.2)) =
        p :: T.eulerRem (((p, pidx) :: rest').map fun f => (f.1, (T.children f.1).drop f.2)) :=
      by simpa only [List.map_cons, hdrop_nil] using T.eulerRem_pop u p ((T.children p).drop pidx) _
    obtain ⟨ht_lt, htour_t, htake_succ⟩ :=
      eulerTour_next_step T hinv.ht_le (hrem_pop ▸ hinv.htour_eq)
    wram_exec * (disch := nat_farkas_disch) [eulerTourAscendCode, hr1.h0, hr1.h1, hr1.hsn, hr1.htb,
      hr1.hdb, hw1, show z1.regs w2 = sp - 1 from hw2, show z1.regs w3 = sp - 1 from hw3,
      show 0 < sp - 1 by nat_farkas, hmem_p]
    have hm_ne : ∀ a, a ≠ etBase + 2 * n + t → a ≠ etBase + 4 * n - 1 + t →
        Function.update (Function.update z1.mem (etBase + 2 * n + t) p.val)
          (etBase + 4 * n - 1 + t) (sp - 1 - 1) a = z.mem a := fun a ha1 ha2 =>
      (Function.update_of_ne ha2 _ _).trans ((Function.update_of_ne ha1 _ _).trans (hmem_eq ▸ rfl))
    refine ⟨⟨hr1.of_eq_lt15 fun r hr => by
          simp (discharger := decide) only [Data.write_regs,
            regs_set_of_lt18 (by nat_farkas : r.val < 18)],
        by wram_simp [show sp - 1 = ((p, pidx) :: rest').length from rfl], by wram_simp,
        by simpa using ht_lt,
        fun _ => ⟨by wram_simp [List.head_cons, hdp],
          by wram_simp [show sp - 1 - 1 = ((p, pidx) :: rest').length - 1 from rfl]⟩,
        fun j hj => by
          rw [show ((p, pidx) :: rest').length - 1 - j = sp - 1 - (j + 1) by
            simp only [sp, List.length_cons, Nat.succ_sub_succ, Nat.sub_zero]]
          exact (hinv.hstk_wf (j + 1) (Nat.succ_lt_succ hj)).of_mem_eq
            (hm_ne _ (by nat_farkas) (by nat_farkas)) (hm_ne _ (by nat_farkas) (by nat_farkas)),
        fun j hj => hinv.hstk_link (j + 1) (Nat.succ_lt_succ hj),
        by
          wram_simp
          rw [htake_succ, List.append_assoc, List.singleton_append, ← hrem_pop]
          exact hinv.htour_eq,
        fun i hi => eulerDFS_tour_mem_step T ht_lt htour_t hinv.htour_mem
          (by rw [Function.update_of_ne (by nat_farkas), Function.update_self])
          (by rw [Function.update_self, hdp])
          (fun _ _ => hm_ne _ (by nat_farkas) (by nat_farkas))
          (fun _ _ => hm_ne _ (by nat_farkas) (by nat_farkas))
          i (by simpa using hi),
        fun v hv => (hm_ne _ (by nat_farkas) (by nat_farkas)).trans (hinv.hfirst_mem v
          ((List.mem_append.mp (htake_succ ▸ (by simpa using hv))).elim id
            fun h => List.mem_singleton.mp h ▸ hinv.hstk_seen (p, pidx) (by simp))),
        fun j hj c' hc' i hi => by
          have hi' : i < t + 1 := by simpa using hi
          by_cases hit : i = t
          · subst hit
            rw [htour_t]
            cases j with
            | zero =>
              have hdc' : T.depth c' = T.depth p + 1 :=
                T.depth_of_mem_children (List.mem_of_mem_drop (by simpa using hc'))
              exact fun hanc => Nat.not_lt.mpr hanc.depth_le (by nat_farkas)
            | succ j =>
              exact eulerDFS_not_isAncestor_of_unvis_frame T hinv.hstk_link (a := 1) (k := j + 1)
                (by simp) (Nat.succ_lt_succ hj) (by nat_farkas) hc' (T.isAncestor_refl p)
          · exact hinv.hunvis (j + 1) (Nat.succ_lt_succ hj) c' hc' i (by nat_farkas),
        fun f hf => by
          wram_simp
          exact htake_succ.symm ▸ List.mem_append_left _
            (hinv.hstk_seen f (List.mem_cons_of_mem _ hf)),
        fun a ha => (hm_ne a (by nat_farkas) (by nat_farkas)).trans (hinv.hframe a ha)⟩,
      fun r _ hr18 => (by
          simp (discharger := decide) only [Data.write_regs, regs_set_of_lt18 hr18] : _ = _).trans
        (hregs_lt r hr18),
      by
        have ht_lt' : t < 2 * n - 1 := ht_lt
        wram_simp [hsp_eq, show sp ≠ 0 by nat_farkas, show sp - 1 ≠ 0 by nat_farkas]
        nat_farkas⟩

private theorem eulerTourStepCode_spec {w n offBase childBase etBase : ℕ}
    (T : RootedTree n) (hn : 1 ≤ n)
    (hoff_disj : offBase + (n + 1) ≤ etBase) (hch_disj : childBase + (n - 1) ≤ etBase)
    (hfit : Fits w (etBase + 7 * n)) {m0 : ℕ → ℕ}
    (hoff_mem : ∀ u ≤ n, m0 (offBase + u) = T.childOffset u)
    (hch_mem : ∀ e (he : e < n - 1),
      m0 (childBase + e) = (T.flatChildren[e]'(T.length_flatChildren.symm ▸ he)).val)
    {stk : List (Fin n × ℕ)} {z : Data 28}
    (hinv : EulerDFSInv T offBase childBase etBase m0 stk z) (hpos : 0 < z.regs w0) :
    ∃ z' stk', ExecWithin w eulerTourStepCode z z' 30 ∧
      EulerDFSInv T offBase childBase etBase m0 stk' z' ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
      (2 * n - 1 - z'.regs w1) + (if z'.regs w0 = 0 then 0 else 1) <
        (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1) := by
  rcases hstk : stk with _ | ⟨⟨u, idx⟩, rest⟩
  · have hsp := hinv.hsp
    rw [hstk, List.length_nil] at hsp
    exact absurd hpos (by nat_farkas)
  subst hstk
  set sp := ((u, idx) :: rest).length
  have hsp_eq : z.regs w0 = sp := hinv.hsp
  have hsp_pos : 1 ≤ sp := by simp [sp]
  have htop_wf := hinv.hstk_wf 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.sub_zero] at htop_wf
  have hidx_le : idx ≤ (T.children u).length := htop_wf.idx_le
  have hsp_le_n : sp ≤ n := by
    have := T.depth_lt u
    have : T.depth u = sp - 1 := htop_wf.depth_eq
    nat_farkas
  have hmem_sn' : z.mem (etBase + (sp - 1)) = u.val := htop_wf.node_mem
  have hmem_se' : z.mem (etBase + n + (sp - 1)) = T.childOffset u.val + idx := htop_wf.edge_mem
  have hcurD_sp : z.regs w2 = sp - 1 := (hinv.hcurD (List.cons_ne_nil _ _)).2
  have hoff_u1 : z.mem (offBase + u.val + 1) = T.childOffset u.val + (T.children u).length := by
    rw [Nat.add_assoc offBase u.val 1, hinv.hframe _ (by nat_farkas),
      hoff_mem (u.val + 1) (by nat_farkas), T.childOffset_succ u.isLt]
  refine (fun h : WP w eulerTourStepCode z fun z' T_s =>
      T_s ≤ 30 ∧ ∃ stk', EulerDFSInv T offBase childBase etBase m0 stk' z' ∧
        (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z'.regs r = z.regs r) ∧
        (2 * n - 1 - z'.regs w1) + (if z'.regs w0 = 0 then 0 else 1) <
          (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1) =>
    let ⟨z', _, he, ht, stk', hi, hfr, hd⟩ := h
    ⟨z', stk', he.mono ht, hi, hfr, hd⟩) ?_
  wram_exec * (disch := nat_farkas_disch) [eulerTourStepCode, hinv.hregs.h1, hinv.hregs.hoff,
    hinv.hregs.hsn, hinv.hregs.hse, hsp_eq, hmem_sn', hmem_se', hoff_u1]
  · refine WP.of_spec (eulerTourDescendCode_spec T hn hoff_disj hch_disj hfit hoff_mem hch_mem
      hinv (by nat_farkas) rfl
      (fun r hr18 => by simp (discharger := decide) only [regs_set_of_lt18 hr18])
      (by wram_simp [hsp_eq, sp]) (by wram_simp) (by wram_simp [hcurD_sp, sp])
      (by wram_simp [sp]) (by wram_simp)) ?_
    rintro z' ⟨hi, hfr, hd⟩
    exact ⟨by nat_farkas, _, hi, hfr, hd⟩
  · refine WP.of_spec (eulerTourAscendCode_spec T hn hfit hinv (by nat_farkas) rfl
      (fun r hr18 => by simp (discharger := decide) only [regs_set_of_lt18 hr18])
      (by wram_simp) (by wram_simp [hcurD_sp, sp]) (by wram_simp [sp])) ?_
    rintro z' ⟨hi, hfr, hd⟩
    exact ⟨by nat_farkas, _, hi, hfr, hd⟩

/-! ### Top-Level Euler Tour Theorem -/

/-- **Linear-time Word-RAM Euler tour theorem:** on any CSR-encoded rooted tree `T : RootedTree n`
(`n ≥ 1`), `eulerTourCode` executes in `64 * n + 24` instructions, writing `T.eulerTour`,
`T.eulerDepth`, and `T.firstOcc` into `[etBase, etBase + 7 * n - 2)` while leaving `mLen = 2n - 1`,
`tourBase = etBase + 2n`, `firstBase = etBase + 6n - 2`, and preserving `0..2`, `12`, `15..17` and
memory outside `[etBase, etBase + 7 * n - 2)`. -/
theorem eulerTourCode_spec {w n offBase childBase etBase : ℕ}
    (T : RootedTree n) (hn : 1 ≤ n)
    (hoff_disj : offBase + (n + 1) ≤ etBase) (hch_disj : childBase + (n - 1) ≤ etBase)
    (hfit : Fits w (etBase + 7 * n)) {x : Data 28}
    (hoff_mem : ∀ u ≤ n, x.mem (offBase + u) = T.childOffset u)
    (hch_mem : ∀ e (he : e < n - 1),
      x.mem (childBase + e) = (T.flatChildren[e]'(T.length_flatChildren.symm ▸ he)).val)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hn_reg : x.regs nVerts = n) (hw0 : x.regs w0 = T.root.val)
    (hw1 : x.regs w1 = offBase) (hw2 : x.regs w2 = childBase) (hw3 : x.regs w3 = etBase) :
    ∃ y, ExecWithin w eulerTourCode x y (64 * n + 24) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
      y.regs nVerts = n ∧ y.regs mLen = 2 * n - 1 ∧
      y.regs tourBase = etBase + 2 * n ∧ y.regs firstBase = etBase + 6 * n - 2 ∧
      (∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → y.regs r = x.regs r) ∧
      (∀ i (hi : i < 2 * n - 1),
        y.mem (etBase + 2 * n + i) = (T.eulerTour[i]'(T.length_eulerTour.symm ▸ hi)).val ∧
        y.mem (etBase + 4 * n - 1 + i) = T.eulerDepth i) ∧
      (∀ v : Fin n, y.mem (etBase + 6 * n - 2 + v.val) = T.firstOcc v) ∧
      (∀ a, ¬(etBase ≤ a ∧ a < etBase + 7 * n - 2) → y.mem a = x.mem a) := by
  have hmem_offr : x.mem (offBase + T.root.val) = T.childOffset T.root.val :=
    hoff_mem T.root.val (le_of_lt T.root.isLt)
  have htk1 : T.eulerTour.take 1 = [T.root] := by
    rw [← T.eulerRem_init]
    rfl
  have hrt_0 := T.eulerTour_getElem_zero
  wram_exec * (disch := nat_farkas_disch) [eulerTourCode, h0, h1, h2, hn_reg, hw0, hw1, hw2, hw3,
    hmem_offr]
  let I (z : Data 28) : Prop :=
    (∃ stk, EulerDFSInv T offBase childBase etBase x.mem stk z) ∧
    ∀ r : Fin 28, 15 ≤ r.val → r.val < 18 → z.regs r = x.regs r
  let meas (z : Data 28) : ℕ :=
    (2 * n - 1 - z.regs w1) + (if z.regs w0 = 0 then 0 else 1)
  refine WP.of_spec (ExecWithin.loop_invariant (T := 30) I meas
    (fun s ⟨⟨stk, hinv⟩, hfr⟩ hc => by
      have hpos : 0 < s.regs w0 := by simpa only [Cond.holds_lt, hinv.hregs.h0] using hc
      obtain ⟨s', stk', he, hinv', hfr', hdec⟩ :=
        eulerTourStepCode_spec T hn hoff_disj hch_disj hfit hoff_mem hch_mem hinv hpos
      exact ⟨s', he, ⟨⟨stk', hinv'⟩, fun r hr15 hr18 => (hfr' r hr15 hr18).trans (hfr r hr15 hr18)⟩,
        hdec⟩) ?_) ?_
  · refine ⟨⟨[(T.root, 0)], ⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2],
        by wram_simp [hn_reg], by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by
          wram_simp
          nat_farkas,
        by
          wram_simp
          nat_farkas,
        by
          wram_simp
          nat_farkas⟩,
        by wram_simp [List.length_singleton], by wram_simp,
        by
          wram_simp
          nat_farkas,
        fun _ => ⟨by wram_simp [List.head_cons, T.depth_root],
          by wram_simp [List.length_singleton]⟩,
        fun j hj => by
          cases j with
          | succ _ => simp at hj
          | zero =>
            simp only [List.length_singleton, List.getElem_cons_zero, Nat.sub_self]
            exact ⟨Nat.zero_le _, T.depth_root, by wram_simp (disch := nat_farkas_disch),
              by wram_simp (disch := nat_farkas_disch)⟩,
        fun _ hj => by simp at hj,
        by
          wram_simp
          rw [htk1]
          simpa [List.drop_zero] using T.eulerRem_init,
        fun i hi => by
          wram_simp at hi
          obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
          refine ⟨by wram_simp (disch := nat_farkas_disch) [hrt_0], ?_⟩
          wram_simp (disch := nat_farkas_disch)
          rw [RootedTree.eulerDepth,
            List.getElem?_eq_getElem (T.length_eulerTour.symm ▸ by nat_farkas), hrt_0]
          exact T.depth_root.symm,
        fun v hv => by
          wram_simp at hv
          obtain rfl : v = T.root := List.mem_singleton.mp (htk1 ▸ hv)
          wram_simp (disch := nat_farkas_disch) [T.firstOcc_root],
        fun j hj c hc i hi => by
          cases j with
          | succ _ => simp at hj
          | zero =>
            wram_simp at hi
            obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
            simp only [List.getElem_cons_zero, List.drop_zero] at hc
            have hdc := T.depth_of_mem_children hc
            rw [hrt_0]
            exact fun hanc => Nat.not_lt.mpr hanc.depth_le (by nat_farkas),
        fun f hf => by
          rw [List.mem_singleton.mp hf]
          wram_simp [htk1, List.mem_singleton],
        fun a ha => by wram_simp (disch := nat_farkas_disch)⟩⟩,
      fun r hr15 hr18 => by
        simp (discharger := decide) only [Data.write_regs, regs_set_of_lt18 hr18,
          regs_set_of_ge15 hr15]⟩
  · rintro y ⟨⟨⟨stk, hinv⟩, hfr⟩, hstop⟩
    have hw0_zero : y.regs w0 = 0 := by
      simp only [Cond.holds_lt, hinv.hregs.h0, not_lt] at hstop
      nat_farkas
    have hstk_nil : stk = [] := List.eq_nil_of_length_eq_zero (by rw [← hinv.hsp, hw0_zero])
    have htake_full : T.eulerTour.take (y.regs w1) = T.eulerTour := by
      simpa [hstk_nil, RootedTree.eulerRem] using hinv.htour_eq
    have hw1_full : y.regs w1 = 2 * n - 1 := by
      have hlen := congrArg List.length htake_full
      rw [List.length_take, T.length_eulerTour, Nat.min_eq_left hinv.ht_le] at hlen
      exact hlen
    refine ⟨?_, hinv.hregs.h0, hinv.hregs.h1, hinv.hregs.h2, hinv.hregs.hn, hinv.hregs.hm,
      hinv.hregs.htb, hinv.hregs.hfb, hfr, fun i hi => hinv.htour_mem i (by nat_farkas),
      fun v => hinv.hfirst_mem v (htake_full.symm ▸ T.mem_eulerTour v), hinv.hframe⟩
    dsimp only [meas]
    wram_simp
    nat_farkas

end Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender
