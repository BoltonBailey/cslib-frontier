/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.PermSpec
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.TripleFrame
import Mathlib.Tactic.Ring

/-!
# LP-Free SSG Static Word-RAM Scratch Layout and Frame Invariants

Defines the shared static Word-RAM memory map (`SSGParams`, input/scratch base addresses,
admissible word-width predicate `ssgAllowed`, and global safety envelope `ssgBaseSafe`), the
memory-region invariants (`InputIntact`, `RandListIntact`, `RevCSRIntact`, `PermIntact`), and
their `Memory.Modifies` frame-preservation lemmas shared across Phases 1, 2, 3, and 5 of the
LP-free permutation-order SSG solver.

## Main definitions

* `SSGParams`, `ssgParamsWords`, `pInst`.
* Address layout: `vtypeAddr`, `offAddr`, `edgeAddr`, `avgLAddr`, `avgRAddr`, `inEnd`,
  `randBase`, `revOffBase`, `revCurBase`, `revEdgeBase`, `permBase`, `rankBase`, `stratBase`,
  `degBase`, `queueBase`, `reachBase`, `escBase`, `matSignBase`, `matMagBase`, `nextSignBase`,
  `nextMagBase`, `metaBase`, `memEnd`, `ssgScratch`.
* `ssgAllowed`, `ssgBaseSafe`.
* `InputIntact`, `RandListIntact`, `RevCSRIntact`, `PermIntact`.

## Main results

* `memEnd_eq_inEnd_add_scratch`, `fits_ssgBase_of_allowed`.
* `ssgBaseSafe_of_modifies`, `InputIntact.of_modifies`, `RandListIntact.of_modifies`,
  `RevCSRIntact.of_modifies`, `PermIntact.of_modifies`, `RevCSRIntact.off_le_m`.
* `vtype_tag_eq_iff`, `exists_prefix_slot`.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## Header parameters and static Word-RAM address layout -/

/-- Header parameters `(n, m, start, r)` of a CSR-encoded `SSGInstance`. -/
structure SSGParams where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Number of directed CSR edges `m`. -/
  m : ℕ
  /-- Index of the designated starting vertex `start`. -/
  start : ℕ
  /-- Number of random vertices `r`. -/
  r : ℕ

/-- 4-word `WordEncoding` packing `(n, m, start, r)` of `SSGParams`. -/
word_enc_structure ssgParamsWords : SSGParams where
  n : wordWords,
  m : wordWords,
  start : wordWords,
  r : wordWords

instance : WordEncoding SSGParams := ⟨4, ssgParamsWords⟩

/-- Input memory address of vertex type tag `vtype[u]`. -/
abbrev vtypeAddr (u : ℕ) : ℕ := 5 + u
/-- Input memory address of CSR offset `off[u]`. -/
abbrev offAddr (p : SSGParams) (u : ℕ) : ℕ := 5 + p.n + u
/-- Input memory address of CSR edge endpoint `edge[e]`. -/
abbrev edgeAddr (p : SSGParams) (e : ℕ) : ℕ := 6 + 2 * p.n + e
/-- Input memory address of random-vertex left successor `avgL[u]`. -/
abbrev avgLAddr (p : SSGParams) (u : ℕ) : ℕ := 6 + 2 * p.n + p.m + u
/-- Input memory address of random-vertex right successor `avgR[u]`. -/
abbrev avgRAddr (p : SSGParams) (u : ℕ) : ℕ := 6 + 3 * p.n + p.m + u
/-- End address (exclusive) of the input region. -/
abbrev inEnd (p : SSGParams) : ℕ := 6 + 4 * p.n + p.m

/-- Scratch base address of the random-vertex table `rand[0..r)`. -/
abbrev randBase (p : SSGParams) : ℕ := 6 + 4 * p.n + p.m
/-- Scratch base address of the reverse-CSR offset array `revOff[0..n]`. -/
abbrev revOffBase (p : SSGParams) : ℕ := 6 + 4 * p.n + p.m + p.r
/-- Scratch base address of the reverse-CSR cursor array `revCur[0..n)`. -/
abbrev revCurBase (p : SSGParams) : ℕ := 7 + 5 * p.n + p.m + p.r
/-- Scratch base address of the reverse-CSR edge array `revEdge[0..m)`. -/
abbrev revEdgeBase (p : SSGParams) : ℕ := 7 + 6 * p.n + p.m + p.r
/-- Scratch base address of the current permutation array `perm[0..r)`. -/
abbrev permBase (p : SSGParams) : ℕ := 7 + 6 * p.n + 2 * p.m + p.r
/-- Scratch base address of the vertex rank array `rank[0..n)`. -/
abbrev rankBase (p : SSGParams) : ℕ := 7 + 6 * p.n + 2 * p.m + 2 * p.r
/-- Scratch base address of the attractor strategy array `strat[0..n)`. -/
abbrev stratBase (p : SSGParams) : ℕ := 7 + 7 * p.n + 2 * p.m + 2 * p.r
/-- Scratch base address of the remaining-outdegree array `deg[0..n)`. -/
abbrev degBase (p : SSGParams) : ℕ := 7 + 8 * p.n + 2 * p.m + 2 * p.r
/-- Scratch base address of the BFS queue array `queue[0..n)`. -/
abbrev queueBase (p : SSGParams) : ℕ := 7 + 9 * p.n + 2 * p.m + 2 * p.r
/-- Scratch base address of the active-reachability array `reach[0..r)`. -/
abbrev reachBase (p : SSGParams) : ℕ := 7 + 10 * p.n + 2 * p.m + 2 * p.r
/-- Scratch base address of the zero-trap escape array `esc[0..n)`. -/
abbrev escBase (p : SSGParams) : ℕ := 7 + 10 * p.n + 2 * p.m + 3 * p.r
/-- Scratch base address of the Bareiss current sign matrix `matSign[0..r*(r+1))`. -/
abbrev matSignBase (p : SSGParams) : ℕ := 7 + 11 * p.n + 2 * p.m + 3 * p.r
/-- Scratch base address of the Bareiss current magnitude matrix `matMag[0..r*(r+1))`. -/
abbrev matMagBase (p : SSGParams) : ℕ := 7 + 11 * p.n + 2 * p.m + 3 * p.r + p.r * (p.r + 1)
/-- Scratch base address of the Bareiss next sign matrix `nextSign[0..r*(r+1))`. -/
abbrev nextSignBase (p : SSGParams) : ℕ :=
  7 + 11 * p.n + 2 * p.m + 3 * p.r + 2 * (p.r * (p.r + 1))
/-- Scratch base address of the Bareiss next magnitude matrix `nextMag[0..r*(r+1))`. -/
abbrev nextMagBase (p : SSGParams) : ℕ :=
  7 + 11 * p.n + 2 * p.m + 3 * p.r + 3 * (p.r * (p.r + 1))
/-- Scratch base address of the 4-word metadata block (`meta[0..4)`). -/
abbrev metaBase (p : SSGParams) : ℕ :=
  7 + 11 * p.n + 2 * p.m + 3 * p.r + 4 * (p.r * (p.r + 1))
/-- End address (exclusive) of the entire SSG memory footprint. -/
abbrev memEnd (p : SSGParams) : ℕ :=
  11 + 11 * p.n + 2 * p.m + 3 * p.r + 4 * (p.r * (p.r + 1))
/-- Number of scratch words beyond the input region (`memEnd - inEnd`). -/
abbrev ssgScratch (p : SSGParams) : ℕ :=
  5 + 7 * p.n + p.m + 3 * p.r + 4 * (p.r * (p.r + 1))

/-- Admissible word widths for the LP-free SSG Word-RAM subroutines: wide enough to hold
`2 ^ (2 * r + 3)` (matching the sharp `2 ^ r` no-pivot M-matrix Bareiss bound) and all
`O(n + m + r ^ 2)` scratch addresses. -/
@[expose] def ssgAllowed (inst : SSGInstance) (w : ℕ) : Prop :=
  max (2 * inst.game.r + 5) (Cslib.WordRAM.logWidth 5 (inst.game.n + inst.game.m + 4)) ≤ w

/-- Extract the 4-word `SSGParams` tuple `(n, m, start, r)` from an `SSGInstance`. -/
abbrev pInst (inst : SSGInstance) : SSGParams :=
  ⟨inst.game.n, inst.game.m, inst.start.val, inst.game.r⟩

/-- Global safety envelope for every `Memory.Prog` step after scratch allocation. -/
@[expose] def ssgBaseSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  Fits w (memEnd p + 8) ∧ Fits w (2 ^ (2 * p.r + 3)) ∧
    p.r ≤ p.n ∧ p.start < p.n ∧ memEnd p ≤ s.frontier

local macro "ssg_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, ssgScratch, memEnd, metaBase, nextMagBase, nextSignBase,
    matMagBase, matSignBase, escBase, reachBase, queueBase, degBase, stratBase, rankBase, permBase,
    revEdgeBase, revCurBase, revOffBase, randBase, inEnd, avgRAddr, avgLAddr, edgeAddr, offAddr,
    vtypeAddr]
  omega))

local macro "ssg_omega_all" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, ssgScratch, memEnd, metaBase, nextMagBase, nextSignBase,
    matMagBase, matSignBase, escBase, reachBase, queueBase, degBase, stratBase, rankBase, permBase,
    revEdgeBase, revCurBase, revOffBase, randBase, inEnd, avgRAddr, avgLAddr, edgeAddr, offAddr,
    vtypeAddr] at *
  omega))

/-- Decomposition of the total memory footprint into input and scratch word counts. -/
theorem memEnd_eq_inEnd_add_scratch (p : SSGParams) :
    memEnd p = inEnd p + ssgScratch p := by
  dsimp only [memEnd, metaBase, nextMagBase, nextSignBase, matMagBase, matSignBase, escBase,
    reachBase, queueBase, degBase, stratBase, rankBase, permBase, revEdgeBase, revCurBase,
    revOffBase, randBase, inEnd, ssgScratch]
  ring

/-- Any admissible word width `ssgAllowed inst w` fits both `memEnd + 8` and `2 ^ (2 * r + 3)`. -/
theorem fits_ssgBase_of_allowed (inst : SSGInstance) {w : ℕ}
    (hw : ssgAllowed inst w) :
    Fits w (memEnd ⟨inst.game.n, inst.game.m, inst.start.val, inst.game.r⟩ + 8) ∧
      Fits w (2 ^ (2 * inst.game.r + 3)) := by
  have hr : inst.game.r ≤ inst.game.n := inst.game.r_le_n
  have hw1 : 2 * inst.game.r + 5 ≤ w := le_trans (le_max_left _ _) hw
  have hw2 : logWidth 5 (inst.game.n + inst.game.m + 4) ≤ w := le_trans (le_max_right _ _) hw
  have hpow1 : 2 ^ (2 * inst.game.r + 4) ≤ 2 ^ (w - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpow2 : (inst.game.n + inst.game.m + 5) ^ 5 ≤ 2 ^ w :=
    (two_pow_logWidth_ge_pow 5 (inst.game.n + inst.game.m + 4)).trans
      (Nat.pow_le_pow_right (by decide) hw2)
  have hmem_le : memEnd ⟨inst.game.n, inst.game.m, inst.start.val, inst.game.r⟩ + 8 <
      2 ^ (w - 1) := by
    set s := inst.game.n + inst.game.m + 5
    have hs5 : 5 ≤ s := by omega
    have hpoly : 2 * (memEnd ⟨inst.game.n, inst.game.m, inst.start.val, inst.game.r⟩ + 8) <
        s ^ 5 := by
      have hrr : inst.game.r * (inst.game.r + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
      have hs1 : s ≤ s * s := Nat.le_mul_of_pos_left s (by omega)
      have hs2 : s * s = s ^ 2 := (sq s).symm
      have hsq : memEnd ⟨inst.game.n, inst.game.m, inst.start.val, inst.game.r⟩ + 8 ≤
          20 * s ^ 2 := by
        dsimp only [memEnd]
        omega
      have h1 : 125 ≤ s ^ 3 := le_trans (by decide : 125 ≤ 5 ^ 3) (Nat.pow_le_pow_left hs5 3)
      have h40 : 40 * s ^ 2 < s ^ 5 := by
        have h2 : s ^ 5 = s ^ 3 * s ^ 2 := by rw [← pow_add]
        have hs2_pos : 0 < s ^ 2 := hs2 ▸ Nat.mul_pos (by omega) (by omega)
        rw [h2]
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : 40 < 125) hs2_pos)
          (Nat.mul_le_mul_right _ h1)
      omega
    have h2w : 2 * 2 ^ (w - 1) = 2 ^ w := by
      have : 1 ≤ w := by omega
      conv_rhs => rw [show w = (w - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have hpow_lt : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have h2r : 2 ^ (2 * inst.game.r + 3) < 2 ^ (2 * inst.game.r + 4) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨lt_of_lt_of_le hmem_le hpow_lt, lt_of_lt_of_le (lt_of_lt_of_le h2r hpow1) hpow_lt⟩

/-! ## Shared `FramedTriple` and memory-region frame helpers -/

/-- Memory cell equality below a modified half-open interval `[lo, hi)`. -/
theorem mem_eq_of_modifies_Ico_lt {p : SSGParams} {s t : Memory.State} {lo hi a : ℕ}
    (hfr : memEnd p ≤ s.frontier) (hm : Memory.Modifies (Set.Ico lo hi) s t)
    (ha : a < memEnd p) (hlo : a < lo) : t.mem a = s.mem a :=
  hm.2 a (lt_of_lt_of_le ha hfr) fun h => Nat.not_le_of_lt hlo (Set.mem_Ico.mp h).1

/-- Memory cell equality at or above a modified half-open interval `[lo, hi)`. -/
theorem mem_eq_of_modifies_Ico_ge {p : SSGParams} {s t : Memory.State} {lo hi a : ℕ}
    (hfr : memEnd p ≤ s.frontier) (hm : Memory.Modifies (Set.Ico lo hi) s t)
    (ha : a < memEnd p) (hhi : hi ≤ a) : t.mem a = s.mem a :=
  hm.2 a (lt_of_lt_of_le ha hfr) fun h => Nat.not_lt_of_ge hhi (Set.mem_Ico.mp h).2

/-- Characterization of the 5 integer vertex-type tags used in CSR input memory. -/
theorem vtype_tag_eq_iff (t : SSGVertexType) :
    (t.tag = 0 ↔ t = .sink0) ∧ (t.tag = 1 ↔ t = .sink1) ∧
    (t.tag = 2 ↔ t = .max) ∧ (t.tag = 3 ↔ t = .min) ∧ (t.tag = 4 ↔ t = .avg) := by
  cases t <;> decide

/-! ## Memory region invariants and frame preservation -/

/-- The CSR input prefix `[0, inEnd p)` in memory faithfully holds `inst`. -/
structure InputIntact (inst : SSGInstance) (s : Memory.State) : Prop where
  /-- Header word `1` holds vertex count `n`. -/
  mem1 : s.mem 1 = inst.game.n
  /-- Header word `2` holds edge count `m`. -/
  mem2 : s.mem 2 = inst.game.m
  /-- Header word `3` holds starting vertex index `start`. -/
  mem3 : s.mem 3 = inst.start.val
  /-- Header word `4` holds random-vertex count `r`. -/
  mem4 : s.mem 4 = inst.game.r
  /-- Vertex-type tag array `vtype[0..n)`. -/
  vtype : ∀ u : Fin inst.game.n, s.mem (vtypeAddr u.val) = (inst.game.vtype u).tag
  /-- CSR offset array `off[0..n]`. -/
  off : ∀ u : Fin (inst.game.n + 1), s.mem (offAddr (pInst inst) u.val) = ssgOffset inst.game u.val
  /-- CSR edge target array `edge[0..m)`. -/
  edge : ∀ (u : Fin inst.game.n) (k : ℕ) (hk : k < (inst.game.adj u).length),
    s.mem (edgeAddr (pInst inst) (ssgOffset inst.game u.val + k)) = ((inst.game.adj u)[k]'hk).val
  /-- Left random-vertex successor array `avgL[0..n)`. -/
  avgL : ∀ u : Fin inst.game.n, s.mem (avgLAddr (pInst inst) u.val) = (inst.game.avgLeft u).val
  /-- Right random-vertex successor array `avgR[0..n)`. -/
  avgR : ∀ u : Fin inst.game.n, s.mem (avgRAddr (pInst inst) u.val) = (inst.game.avgRight u).val

/-- Random-vertex lookup table `randBase[k] = (G.randomVertex k).val`. -/
@[expose] def RandListIntact (inst : SSGInstance) (s : Memory.State) : Prop :=
  ∀ k : Fin inst.game.r, s.mem (randBase (pInst inst) + k.val) = (inst.game.randomVertex k).val

/-- Reverse adjacency CSR in `[revOffBase, permBase)` faithfully represents `revAdj G` as a
multiset per vertex (exact same predecessor counts as `revAdj G v`, which is all BFS uses). -/
structure RevCSRIntact (inst : SSGInstance) (s : Memory.State) : Prop where
  /-- Initial reverse-CSR offset is `0`. -/
  off_zero : s.mem (revOffBase (pInst inst)) = 0
  /-- Consecutive reverse-CSR offsets differ by `(revAdj inst.game v).length`. -/
  off_succ : ∀ v : Fin inst.game.n,
    s.mem (revOffBase (pInst inst) + (v.val + 1)) =
      s.mem (revOffBase (pInst inst) + v.val) + (revAdj inst.game v).length
  /-- Terminal reverse-CSR offset equals `m`. -/
  off_n : s.mem (revOffBase (pInst inst) + inst.game.n) = inst.game.m
  /-- Every reverse-CSR edge entry is a valid vertex index `< n`. -/
  edge_lt : ∀ e < inst.game.m, s.mem (revEdgeBase (pInst inst) + e) < inst.game.n
  /-- Predecessor slice for `v` has exact multiplicity `(G.adj u).count v` for every `u`. -/
  edge_count : ∀ (v u : Fin inst.game.n),
    let e0 := s.mem (revOffBase (pInst inst) + v.val)
    let e1 := s.mem (revOffBase (pInst inst) + (v.val + 1))
    ((List.range (e1 - e0)).map fun d => s.mem (revEdgeBase (pInst inst) + (e0 + d))).count u.val =
      (inst.game.adj u).count v

/-- The permutation buffer `permBase[0..r-1]` holds `l` (a permutation of `List.range r`). -/
@[expose] def PermIntact (inst : SSGInstance) (l : List ℕ) (s : Memory.State) : Prop :=
  l.Perm (List.range inst.game.r) ∧
    ∀ i < inst.game.r, s.mem (permBase (pInst inst) + i) = l.getD i 0

/-- Invert a CSR prefix-sum array `pref` with step sizes `len` at any index `e < pref n`. -/
theorem exists_prefix_slot {n : ℕ} {pref : ℕ → ℕ} {len : Fin n → ℕ}
    (h0 : pref 0 = 0) (hsucc : ∀ u : Fin n, pref (u.val + 1) = pref u.val + len u)
    {e : ℕ} (he : e < pref n) :
    ∃ (u : Fin n) (k : ℕ), k < len u ∧ pref u.val + k = e := by
  have haux : ∀ m ≤ n, e < pref m →
      ∃ (u : Fin n) (k : ℕ), k < len u ∧ pref u.val + k = e := by
    intro m
    induction m with
    | zero =>
      intro _ h
      omega
    | succ m ih =>
      intro hm hlt
      by_cases hprev : e < pref m
      · exact ih (by omega) hprev
      · have hlt' : m < n := by omega
        have hge : pref m ≤ e := Nat.le_of_not_lt hprev
        rw [hsucc ⟨m, hlt'⟩] at hlt
        exact ⟨⟨m, hlt'⟩, e - pref m, Nat.sub_lt_left_of_lt_add hge hlt, Nat.add_sub_of_le hge⟩
  exact haux n le_rfl he

/-- Every CSR edge target stored in `InputIntact` is a valid vertex index `< n`. -/
theorem InputIntact.edge_lt_n {inst : SSGInstance} {s : Memory.State}
    (hin : InputIntact inst s) {e : ℕ} (he : e < inst.game.m) :
    s.mem (edgeAddr (pInst inst) e) < inst.game.n := by
  obtain ⟨u, k, hk, rfl⟩ := exists_prefix_slot (ssgOffset_zero inst.game)
    (fun v => ssgOffset_succ inst.game v.isLt) (ssgOffset_n inst.game ▸ he)
  rw [hin.edge u k hk]
  exact ((inst.game.adj u)[k]'hk).isLt

/-- Frame preservation for `InputIntact` across modifications outside `[0, inEnd)`. -/
theorem InputIntact.of_modifies {inst : SSGInstance} {s t : Memory.State} {S : Set ℕ}
    (hin : InputIntact inst s) (hfr : inEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies S s t) (hS : ∀ a ∈ S, inEnd (pInst inst) ≤ a) :
    InputIntact inst t := by
  have heq : ∀ a < inEnd (pInst inst), t.mem a = s.mem a := fun a ha =>
    hm.2 a (lt_of_lt_of_le ha hfr) fun hmem => by
      have := hS a hmem
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq 1 (by ssg_omega), hin.mem1]
  · rw [heq 2 (by ssg_omega), hin.mem2]
  · rw [heq 3 (by ssg_omega), hin.mem3]
  · rw [heq 4 (by ssg_omega), hin.mem4]
  · intro u
    have := u.isLt
    rw [heq _ (by ssg_omega), hin.vtype u]
  · intro u
    have := u.isLt
    rw [heq _ (by ssg_omega), hin.off u]
  · intro u k hk
    have hlt : ssgOffset inst.game u.val + k < inst.game.m := by
      have h1 := ssgOffset_succ inst.game u.isLt
      have h2 := ssgOffset_le_m (G := inst.game) (u := u.val + 1) u.isLt
      have h3 : (⟨u.val, u.isLt⟩ : Fin inst.game.n) = u := Fin.eta u u.isLt
      rw [h3] at h1
      omega
    rw [heq _ (by ssg_omega), hin.edge u k hk]
  · intro u
    have := u.isLt
    rw [heq _ (by ssg_omega), hin.avgL u]
  · intro u
    have := u.isLt
    rw [heq _ (by ssg_omega), hin.avgR u]

/-- Frame preservation for `ssgBaseSafe` across any `Memory.Modifies` step. -/
theorem ssgBaseSafe_of_modifies {w : ℕ} {p : SSGParams} {s t : Memory.State} {S : Set ℕ}
    (h : ssgBaseSafe w p s) (hm : Memory.Modifies S s t) :
    ssgBaseSafe w p t :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hm.1⟩

private theorem RevCSRIntact.off_mono {inst : SSGInstance} {s : Memory.State}
    (hr : RevCSRIntact inst s) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ inst.game.n) :
    s.mem (revOffBase (pInst inst) + a) ≤ s.mem (revOffBase (pInst inst) + b) := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hlt : m < inst.game.n := by omega
    have hs := hr.off_succ ⟨m, hlt⟩
    have := ih (by omega)
    dsimp only at hs
    rw [hs]
    omega

/-- Upper bound `revOff[v] ≤ m` for every `v ≤ n`. -/
theorem RevCSRIntact.off_le_m {inst : SSGInstance} {s : Memory.State}
    (hr : RevCSRIntact inst s) {v : ℕ} (hv : v ≤ inst.game.n) :
    s.mem (revOffBase (pInst inst) + v) ≤ inst.game.m :=
  (hr.off_mono hv le_rfl).trans_eq hr.off_n

/-- Frame preservation for `RandListIntact` across modifications outside
`[randBase, revOffBase)`. -/
theorem RandListIntact.of_modifies {inst : SSGInstance} {s t : Memory.State} {S : Set ℕ}
    (h : RandListIntact inst s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies S s t)
    (hS : ∀ a ∈ S, a < randBase (pInst inst) ∨ revOffBase (pInst inst) ≤ a) :
    RandListIntact inst t := by
  intro k
  have hk := k.isLt
  rw [hm.2 _ (lt_of_lt_of_le (by ssg_omega) hfr) fun hmem => by
    rcases hS _ hmem with h1 | h2 <;> ssg_omega_all]
  exact h k

/-- Frame preservation for `RevCSRIntact` across modifications outside `[revOffBase, permBase)`. -/
theorem RevCSRIntact.of_modifies {inst : SSGInstance} {s t : Memory.State} {S : Set ℕ}
    (h : RevCSRIntact inst s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies S s t)
    (hS : ∀ a ∈ S, a < revOffBase (pInst inst) ∨ permBase (pInst inst) ≤ a) :
    RevCSRIntact inst t := by
  have heq : ∀ a, revOffBase (pInst inst) ≤ a → a < permBase (pInst inst) → t.mem a = s.mem a :=
    fun a h1 h2 => hm.2 a (lt_of_lt_of_le (lt_of_lt_of_le h2 (by ssg_omega)) hfr) fun hmem => by
      rcases hS _ hmem with h3 | h4 <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by ssg_omega) (by ssg_omega), h.off_zero]
  · intro v
    have hv := v.isLt
    rw [heq _ (by ssg_omega) (by ssg_omega), heq _ (by ssg_omega) (by ssg_omega)]
    exact h.off_succ v
  · rw [heq _ (by ssg_omega) (by ssg_omega), h.off_n]
  · intro e he
    rw [heq _ (by ssg_omega) (by ssg_omega)]
    exact h.edge_lt e he
  · intro v u
    have hv := v.isLt
    have h1 : t.mem (revOffBase (pInst inst) + v.val) = s.mem (revOffBase (pInst inst) + v.val) :=
      heq _ (by ssg_omega) (by ssg_omega)
    have h2 : t.mem (revOffBase (pInst inst) + (v.val + 1)) =
        s.mem (revOffBase (pInst inst) + (v.val + 1)) :=
      heq _ (by ssg_omega) (by ssg_omega)
    have hle := h.off_le_m (v := v.val + 1) v.isLt
    dsimp only
    rw [h1, h2]
    have hmap : ((List.range (s.mem (revOffBase (pInst inst) + (v.val + 1)) -
          s.mem (revOffBase (pInst inst) + v.val))).map fun d =>
          t.mem (revEdgeBase (pInst inst) + (s.mem (revOffBase (pInst inst) + v.val) + d))) =
        ((List.range (s.mem (revOffBase (pInst inst) + (v.val + 1)) -
          s.mem (revOffBase (pInst inst) + v.val))).map fun d =>
          s.mem (revEdgeBase (pInst inst) + (s.mem (revOffBase (pInst inst) + v.val) + d))) := by
      refine List.map_congr_left fun d hd => ?_
      have hdlt := List.mem_range.mp hd
      exact heq _ (by ssg_omega) (by ssg_omega_all)
    rw [hmap]
    exact h.edge_count v u

/-- Frame preservation for `PermIntact` across modifications outside `[permBase, rankBase)`. -/
theorem PermIntact.of_modifies {inst : SSGInstance} {l : List ℕ} {s t : Memory.State}
    {S : Set ℕ} (h : PermIntact inst l s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies S s t)
    (hS : ∀ a ∈ S, a < permBase (pInst inst) ∨ rankBase (pInst inst) ≤ a) :
    PermIntact inst l t := by
  refine ⟨h.1, fun i hi => ?_⟩
  rw [hm.2 _ (lt_of_lt_of_le (by ssg_omega) hfr) fun hmem => by
    rcases hS _ hmem with h1 | h2 <;> ssg_omega_all]
  exact h.2 i hi

/-- Interval frame preservation for `InputIntact` when `inEnd ≤ lo`. -/
theorem InputIntact.of_modifies_Ico {inst : SSGInstance} {s t : Memory.State}
    {lo hi : ℕ} (h : InputIntact inst s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies (Set.Ico lo hi) s t) (hlo : inEnd (pInst inst) ≤ lo) :
    InputIntact inst t :=
  h.of_modifies (le_trans (by ssg_omega) hfr) hm fun _ ha => hlo.trans (Set.mem_Ico.mp ha).1

/-- Interval frame preservation for `RandListIntact` when `revOffBase ≤ lo`. -/
theorem RandListIntact.of_modifies_Ico {inst : SSGInstance} {s t : Memory.State}
    {lo hi : ℕ} (h : RandListIntact inst s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies (Set.Ico lo hi) s t) (hlo : revOffBase (pInst inst) ≤ lo) :
    RandListIntact inst t :=
  h.of_modifies hfr hm fun _ ha => Or.inr (hlo.trans (Set.mem_Ico.mp ha).1)

/-- Interval frame preservation for `RevCSRIntact` when `permBase ≤ lo`. -/
theorem RevCSRIntact.of_modifies_Ico {inst : SSGInstance} {s t : Memory.State}
    {lo hi : ℕ} (h : RevCSRIntact inst s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies (Set.Ico lo hi) s t) (hlo : permBase (pInst inst) ≤ lo) :
    RevCSRIntact inst t :=
  h.of_modifies hfr hm fun _ ha => Or.inr (hlo.trans (Set.mem_Ico.mp ha).1)

/-- Interval frame preservation for `PermIntact` when `rankBase ≤ lo`. -/
theorem PermIntact.of_modifies_Ico {inst : SSGInstance} {l : List ℕ} {s t : Memory.State}
    {lo hi : ℕ} (h : PermIntact inst l s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies (Set.Ico lo hi) s t) (hlo : rankBase (pInst inst) ≤ lo) :
    PermIntact inst l t :=
  h.of_modifies hfr hm fun _ ha => Or.inr (hlo.trans (Set.mem_Ico.mp ha).1)

end Cslib.Algorithms.WordRAM.StochasticGame
