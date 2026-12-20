/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.CompressProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Linarith

/-!
# Single-pass framed specifications for the compression-leaf subroutines

This module certifies each step invoked inside `leafProg` (`buildWProg`, `unpackGuessProg`,
`checkProperProg`, `buildTerminalsProg`, `countDelProg`, `commitLeafProg`) as single-pass
`Memory.FramedTriple` specifications bundling history admissibility, memory cost, region framing,
and functional correctness.

## Main definitions

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.WListSpec`: compacted candidate-set invariant.
* `Cslib.Algorithms.WordRAM.OddCycleTransversal.delSet`,
  `Cslib.Algorithms.WordRAM.OddCycleTransversal.guessCol`: decoded deletion set and colouring.

## Main results

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.buildWProg_spec`,
  `Cslib.Algorithms.WordRAM.OddCycleTransversal.unpackGuessProg_spec`,
  `Cslib.Algorithms.WordRAM.OddCycleTransversal.checkProperProg_spec`,
  `Cslib.Algorithms.WordRAM.OddCycleTransversal.buildTerminalsProg_spec`,
  `Cslib.Algorithms.WordRAM.OddCycleTransversal.countDelProg_spec`,
  `Cslib.Algorithms.WordRAM.OddCycleTransversal.commitLeafProg_spec`: single-pass framed
  specifications of the compression-leaf subroutines.
-/

public section

namespace Cslib.Algorithms.WordRAM.OddCycleTransversal

open SimpleGraph Cslib.ForMathlib.SimpleGraph Cslib.ForMathlib.SimpleGraph.OddCycleTransversal
open Cslib.Algorithms.Lean.IterativeCompression
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

attribute [local wram_arith] octWorkspace splitCount sepBase colBase wBase wListBase digitBase
  guessBase keepBase flipBase flowBase distBase parBase sepOutBase

/-! ### Frame-congruence and `MemReady` triple combinators -/

/-- Transport `MatrixLoaded G` across `Memory.Modifies` disjoint from `[0, sepBase n)`. -/
theorem MatrixLoaded.of_modifies {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Set ℕ} {s₁ s₂ : Memory.State} (hG : MatrixLoaded G s₁)
    (hfr : octWorkspace n ≤ s₁.frontier) (hmod : Memory.Modifies S s₁ s₂)
    (hdisj : ∀ a < sepBase n, a ∉ S) : MatrixLoaded G s₂ :=
  hG.congr fun a ha => hmod.2 a (by wram_omega) (hdisj a ha)

/-- Any `FramedTriple` starting from a `MemReady` state preserves `MemReady`. -/
private theorem MemReady.of_framedTriple {α : Type} {w n c : ℕ} {s : Memory.State}
    {p : Memory.Prog α} {S : Set ℕ} {Q : α → Memory.State → Prop} (hs : MemReady w n s)
    (h : Memory.FramedTriple w s p c S Q) :
    Memory.FramedTriple w s p c S fun r t => MemReady w n t ∧ Q r t :=
  Memory.Triple.mono (h.wellFormed hs.1) le_rfl fun _ _ ⟨hm, hq, hwf'⟩ =>
    ⟨hm, ⟨hwf', hs.2.trans hm.1⟩, hq⟩

/-- Sequence two `FramedTriple`s from a `MemReady` state, passing `MemReady` to the continuation. -/
theorem oct_call {α β : Type} {w n c₁ c₂ : ℕ} {s : Memory.State} {p : Memory.Prog β}
    {k : β → Memory.Prog α} {S S₁ : Set ℕ} {Q₁ : β → Memory.State → Prop}
    {Q : α → Memory.State → Prop} (hs : MemReady w n s)
    (hp : Memory.FramedTriple w s p c₁ S₁ Q₁) (hS : S₁ ⊆ S)
    (hk : ∀ b t, MemReady w n t → Q₁ b t → Memory.Modifies S₁ s t →
      Memory.FramedTriple w t (k b) c₂ S Q) :
    Memory.FramedTriple w s (p >>= k) (c₁ + c₂) S Q :=
  Memory.FramedTriple.call (hs.of_framedTriple hp) hS fun b t ⟨ht, hq⟩ hm => hk b t ht hq hm

/-- Framed iteration from a `MemReady` state, threading `MemReady` and the cumulative frame. -/
theorem oct_iterate_framed {δ σ : Type} {w n c count : ℕ} {s : Memory.State}
    {body : δ × σ → Memory.Prog σ} {d : δ} {a₀ : σ} {S : Set ℕ}
    {Q : σ → Memory.State → Prop} (inv : ℕ → σ → Memory.State → Prop)
    (hs : MemReady w n s) (h₀ : inv 0 a₀ s)
    (hstep : ∀ k < count, ∀ a t, MemReady w n t → inv k a t → Memory.Modifies S s t →
      Memory.FramedTriple w t (body (d, a)) c S (inv (k + 1)))
    (hpost : ∀ a t, MemReady w n t → inv count a t → Memory.Modifies S s t → Q a t) :
    Memory.FramedTriple w s (iterate body d count a₀) (c * count) S Q :=
  (Memory.FramedTriple.iterate (w := w) (s := s) (body := body) (d := d) (n := count) (a₀ := a₀)
    (c := c) (S := S) (safe := fun _ _ _ => True) (Q := Q)
    (fun k a t => MemReady w n t ∧ inv k a t) ⟨hs, h₀⟩
    (fun k hk a t ⟨ht, hi⟩ hm => ⟨trivial, ht.of_framedTriple (hstep k hk a t ht hi hm)⟩)
    fun a t ⟨ht, hi⟩ hm => hpost a t ht hi hm).2

/-- Zero-fill a subrange of `octWorkspace n` from a `MemReady` state. -/
theorem oct_fillZero {w n base count : ℕ} {s : Memory.State}
    (hs : MemReady w n s) (hb : base + count ≤ octWorkspace n) :
    Memory.FramedTriple w s (fillConstProg base 0 count) count (Set.Ico base (base + count))
      fun _ t => ∀ j < count, t.mem (base + j) = 0 :=
  (fillConstProg_spec hs.1 (fits_zero w)
    (by fits [hs.1.frontier_fits, hs.2]) (hb.trans hs.2)).mono le_rfl
    fun _ _ h => h.2.2

private theorem oct_iterate_ro {δ σ : Type} {w c count : ℕ} {s : Memory.State}
    {body : δ × σ → Memory.Prog σ} {d : δ} {a₀ : σ} (inv : ℕ → σ → Prop) (h₀ : inv 0 a₀)
    (hstep : ∀ k < count, ∀ a, inv k a →
      Memory.FramedTriple w s (body (d, a)) c ∅ fun r t => t = s ∧ inv (k + 1) r) :
    Memory.FramedTriple w s (iterate body d count a₀) (c * count) ∅ fun r t =>
      t = s ∧ inv count r :=
  (Memory.FramedTriple.iterate (w := w) (s := s) (body := body) (d := d) (n := count) (a₀ := a₀)
    (c := c) (S := ∅) (safe := fun _ _ _ => True) (Q := fun r t => t = s ∧ inv count r)
    (fun k a t => t = s ∧ inv k a) ⟨rfl, h₀⟩
    (fun k hk a _ ⟨ht, hi⟩ _ => ⟨trivial, ht ▸ hstep k hk a hi⟩) fun _ _ h _ => h).2

/-! ### Compacted candidate-set invariant and `buildWProg` -/

/-- Invariant relating indicator array `wBase` to the sorted compacted list `wListBase`. -/
structure WListSpec {n : ℕ} (Wset : Finset (Fin n)) (L : ℕ) (s : Memory.State) : Prop where
  /-- Compacted list length equals `Wset.card`. -/
  card_eq : L = Wset.card
  /-- Indicator word at `wBase n + v.1` matches membership `v ∈ Wset`. -/
  w_mem : ∀ v : Fin n, s.mem (wBase n + v.val) = if v ∈ Wset then 1 else 0
  /-- Every `wListBase` entry is a valid vertex index `< n`. -/
  entry_lt : ∀ j < L, s.mem (wListBase n + j) < n
  /-- Every `wListBase` entry belongs to `Wset`. -/
  entry_mem : ∀ j : Fin L, ⟨s.mem (wListBase n + j.val), entry_lt j.val j.isLt⟩ ∈ Wset
  /-- Entries of `wListBase` are strictly increasing. -/
  entry_strictMono : ∀ i j, i < j → j < L → s.mem (wListBase n + i) < s.mem (wListBase n + j)
  /-- Every `w ∈ Wset` appears in `wListBase` at some index `j : Fin L`. -/
  mem_iff_exists : ∀ w : Fin n, w ∈ Wset ↔ ∃ j : Fin L, s.mem (wListBase n + j.val) = w.val

theorem WListSpec.congr {n : ℕ} {Wset : Finset (Fin n)} {L : ℕ} {s₁ s₂ : Memory.State}
    (hW : WListSpec Wset L s₁)
    (heq : ∀ a, wBase n ≤ a → a < digitBase n → s₂.mem a = s₁.mem a) :
    WListSpec Wset L s₂ := by
  have hL_le : L ≤ n := hW.card_eq ▸ Wset.card_le_univ.trans (by simp)
  have hw_eq : ∀ v : Fin n, s₂.mem (wBase n + v.val) = s₁.mem (wBase n + v.val) :=
    fun v => heq _ (by wram_omega) (by wram_omega)
  have hwl_eq : ∀ j < L, s₂.mem (wListBase n + j) = s₁.mem (wListBase n + j) :=
    fun j hj => heq _ (by wram_omega) (by wram_omega)
  refine ⟨hW.card_eq, fun v => (hw_eq v).trans (hW.w_mem v),
    fun j hj => (hwl_eq j hj).symm ▸ hW.entry_lt j hj,
    fun j => by
      convert hW.entry_mem j using 1
      exact Fin.ext (hwl_eq j.val j.isLt),
    fun i j hij hj => by
      rw [hwl_eq i (hij.trans hj), hwl_eq j hj]
      exact hW.entry_strictMono i j hij hj,
    fun w => ?_⟩
  rw [hW.mem_iff_exists]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, (hwl_eq j.val j.isLt).trans hj⟩,
    fun ⟨j, hj⟩ => ⟨j, (hwl_eq j.val j.isLt).symm.trans hj⟩⟩

/-- Transport `WListSpec` across `Memory.Modifies` disjoint from `[wBase n, digitBase n)`. -/
theorem WListSpec.of_modifies {n : ℕ} {Wset : Finset (Fin n)} {L : ℕ} {S : Set ℕ}
    {s₁ s₂ : Memory.State} (hW : WListSpec Wset L s₁) (hfr : octWorkspace n ≤ s₁.frontier)
    (hmod : Memory.Modifies S s₁ s₂) (hdisj : ∀ a, wBase n ≤ a → a < digitBase n → a ∉ S) :
    WListSpec Wset L s₂ :=
  hW.congr fun a ha1 ha2 => hmod.2 a (by wram_omega) (hdisj a ha1 ha2)

theorem WListSpec.card_le_n {n : ℕ} {Wset : Finset (Fin n)} {L : ℕ} {s : Memory.State}
    (hW : WListSpec Wset L s) : L ≤ n :=
  hW.card_eq ▸ Wset.card_le_univ.trans (by simp)

private theorem WListSpec.entry_inj {n : ℕ} {Wset : Finset (Fin n)} {L : ℕ} {s : Memory.State}
    (hW : WListSpec Wset L s) {i j : Fin L}
    (h : s.mem (wListBase n + i.val) = s.mem (wListBase n + j.val)) : i = j := by
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact absurd h (ne_of_lt (hW.entry_strictMono i.val j.val hlt j.isLt))
  · exact Fin.ext heq
  · exact absurd h.symm (ne_of_lt (hW.entry_strictMono j.val i.val hgt i.isLt))

private theorem copyRange_framed {w n srcB dstB len : ℕ} {s : Memory.State}
    (hs : MemReady w n s) (hdisj : srcB + len ≤ dstB ∨ dstB ≤ srcB)
    (hsrc : srcB + len ≤ octWorkspace n) (hdst : dstB + len ≤ octWorkspace n) :
    Memory.FramedTriple w s (copyRange ((srcB, dstB), len)) (2 * len)
      (Set.Ico dstB (dstB + len)) fun _ t =>
      ∀ i < len, t.mem (dstB + i) = s.mem (srcB + i) :=
  framedTriple_iff_realization.mpr
    ⟨validHistory_copyRange hs hsrc hdst, memoryCost_copyRange_le _ s,
      ⟨(frontier_copyRange _ s).ge, fun _ _ ha =>
        preservesAt_copyRange ((not_and_or.mp ha).imp not_le.mp not_lt.mp) s⟩,
      (copyRange_spec hdisj s).1⟩

private theorem buildWList_spec {w n : ℕ} {Wset : Finset (Fin n)} {s : Memory.State}
    (hs : MemReady w n s)
    (hs_w : ∀ v : Fin n, s.mem (wBase n + v.val) = if v ∈ Wset then 1 else 0) :
    Memory.FramedTriple w s (iterate buildWListStep n n (0, 0)) (2 * n)
      (Set.Ico (wListBase n) (digitBase n)) fun res t => WListSpec Wset res.2 t := by
  have hw : Fits w (octWorkspace n) := by fits [hs.1.frontier_fits, hs.2]
  have hfr0 := hs.2
  refine oct_iterate_framed (c := 2) (S := Set.Ico (wListBase n) (digitBase n))
    (fun k vL st => vL.1 = k ∧
      vL.2 = (Wset.filter fun w => w.val < k).card ∧
      (∀ j < vL.2, st.mem (wListBase n + j) < k ∧ ∃ w ∈ Wset, st.mem (wListBase n + j) = w.val) ∧
      (∀ i j, i < j → j < vL.2 → st.mem (wListBase n + i) < st.mem (wListBase n + j)) ∧
      (∀ w : Fin n, w.val < k → w ∈ Wset → ∃ j < vL.2, st.mem (wListBase n + j) = w.val))
    hs ⟨rfl, by simp, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk vL st hrt ⟨hv, hcard, hlt_mem, hmono, hex⟩ hm_loop => by
      have hfr := hrt.2
      let vFin : Fin n := ⟨k, hk⟩
      have hlen_le : vL.2 ≤ k :=
        hcard ▸ (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
          (by rw [Fin.card_filter_val_lt]; omega)
      have hwv : st.mem (wBase n + k) = if vFin ∈ Wset then 1 else 0 :=
        (hm_loop.2 (wBase n + k) (by wram_omega) (by region_omega)).trans (hs_w vFin)
      unfold buildWListStep
      dsimp only [LoopAccArgs.idx, LoopAccArgs.acc]
      rw [hv]
      by_cases hvW : vFin ∈ Wset
      · framed_triple [hwv, hvW]
        have hupd (j : ℕ) (hj : j < vL.2) :
            Function.update st.mem (wListBase n + vL.2) k (wListBase n + j) =
              st.mem (wListBase n + j) := by update_simp
        refine ⟨rfl, by rw [Fin.card_filter_val_lt_succ hk, ite_eq_left hvW, hcard],
          fun j hj => ?_, fun i j hij hj => ?_,
          (Fin.forall_val_lt_succ hk).mpr
            ⟨fun w hw' hwW =>
              let ⟨j, hj, hjw⟩ := hex w hw' hwW
              ⟨j, by omega, (hupd j hj).trans hjw⟩,
              fun _ => ⟨vL.2, Nat.lt_succ_self _, by simp⟩⟩⟩
        · dsimp only at hj ⊢
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
          · obtain ⟨hlt, w, hwW, hweq⟩ := hlt_mem j hj'
            exact ⟨by rw [hupd j hj']; omega, w, hwW, (hupd j hj').trans hweq⟩
          · exact ⟨by simp, vFin, hvW, by simp [vFin]⟩
        · dsimp only at hj ⊢
          rw [hupd i (by omega)]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
          · rw [hupd j hj']; exact hmono i j hij hj'
          · rw [Function.update_self]; exact (hlt_mem i hij).1
      · framed_triple [hwv, hvW]
        exact ⟨rfl, by rw [Fin.card_filter_val_lt_succ hk, ite_eq_right hvW, add_zero, hcard],
          fun j hj => ⟨(hlt_mem j hj).1.trans (Nat.lt_succ_self k), (hlt_mem j hj).2⟩, hmono,
          (Fin.forall_val_lt_succ hk).mpr ⟨hex, fun h => absurd h hvW⟩⟩)
    fun vL t _ ⟨_, hcard_end, hlt_mem_end, hmono_end, hex_end⟩ hm_loop => by
      rw [Finset.filter_eq_self.mpr fun w _ => w.isLt] at hcard_end
      exact ⟨hcard_end,
        fun v => (hm_loop.2 (wBase n + v.val) (by wram_omega) (by region_omega)).trans (hs_w v),
        fun j hj => (hlt_mem_end j hj).1,
        fun j => let ⟨w, hwW, hweq⟩ := (hlt_mem_end j.val j.isLt).2
          (Fin.ext hweq : (⟨_, _⟩ : Fin n) = w).symm ▸ hwW,
        hmono_end,
        fun w => ⟨fun hw' => let ⟨j, hj, hjw⟩ := hex_end w w.isLt hw'; ⟨⟨j, hj⟩, hjw⟩,
          fun ⟨j, hj⟩ => let ⟨w', hw'W, hw'eq⟩ := (hlt_mem_end j.val j.isLt).2
            (Fin.ext (hj.symm.trans hw'eq) : w = w').symm ▸ hw'W⟩⟩

/-- Single-pass framed specification for `buildWProg`: forms `W = S ∪ {m}` and compacts it into
`wListBase`, at cost `5 * (n + 1)` within `[wBase n, digitBase n)`. -/
theorem buildWProg_spec {w n m : ℕ} (hm : m < n) {s : Memory.State}
    (hs : MemReady w n s)
    (hsep01 : ∀ v : Fin n, s.mem (sepBase n + v.val) ≤ 1) :
    let S : Finset (Fin n) := Finset.univ.filter fun v => s.mem (sepBase n + v.val) = 1
    let Wset : Finset (Fin n) := insert ⟨m, hm⟩ S
    Memory.FramedTriple w s (buildWProg (n, m)) (5 * (n + 1)) (Set.Ico (wBase n) (digitBase n))
      fun L t => WListSpec Wset L t := by
  intro S Wset
  have hw : Fits w (octWorkspace n) := by fits [hs.1.frontier_fits, hs.2]
  unfold buildWProg
  dsimp only
  refine (oct_call hs (c₂ := 2 * n + 1)
    (copyRange_framed hs (srcB := sepBase n) (dstB := wBase n) (len := n)
      (.inl (by wram_omega)) (by wram_omega) (by wram_omega)) (by region_omega)
    fun _ s1 hs1 hcopy_eq _ => ?_).mono (by omega) fun _ _ => id
  refine Memory.FramedTriple.write_bind_of_mem (c := 2 * n) (by have := hs1.2; wram_omega)
    (by wram_omega) (by region_omega) ?_
  have hs2_w : ∀ v : Fin n, Function.update s1.mem (wBase n + m) 1 (wBase n + v.val) =
      if v ∈ Wset then 1 else 0 := fun v => by
    by_cases hvm : v.val = m
    · rw [hvm, Function.update_self,
        ite_eq_left ((Fin.ext hvm : v = ⟨m, hm⟩) ▸ Finset.mem_insert_self _ _)]
    · have hne : v ≠ ⟨m, hm⟩ := fun h => hvm (congrArg Fin.val h)
      update_simp
      have := hsep01 v
      rcases (by omega : s.mem (sepBase n + v.val) = 0 ∨ s.mem (sepBase n + v.val) = 1) with
        h | h <;> simp [Wset, S, hne, h, hcopy_eq v.val v.isLt]
  exact Memory.FramedTriple.call (c₂ := 0)
    (buildWList_spec (memReady_write hs1 _ 1 (by wram_omega)) hs2_w)
    (by region_omega) fun _ _ hW _ => .pure hW

/-! ### Decoded guess predicates and `unpackGuessProg` -/

/-- Deleted subset `D ⊆ W` encoded by the unpacked guess digits. -/
@[expose] def delSet {n : ℕ} (Wset : Finset (Fin n)) (s : Memory.State) : Finset (Fin n) :=
  Wset.filter fun w => s.mem (guessBase n + w.val) = 0

/-- Candidate `Bool` colouring encoded by the unpacked guess digits on `W \ D`. -/
@[expose] def guessCol (n : ℕ) (s : Memory.State) (w : Fin n) : Bool :=
  s.mem (guessBase n + w.val) == 2

/-- `delSet` depends only on `guessBase n + w.val` for `w ∈ Wset`. -/
theorem delSet_congr {n : ℕ} {Wset : Finset (Fin n)} {s₁ s₂ : Memory.State}
    (h : ∀ w ∈ Wset, s₁.mem (guessBase n + w.val) = s₂.mem (guessBase n + w.val)) :
    delSet Wset s₁ = delSet Wset s₂ := by
  ext w
  simp only [delSet, Finset.mem_filter]
  exact and_congr_right fun hw => by rw [h w hw]

/-- `guessCol` depends only on `guessBase n + w.val`. -/
theorem guessCol_congr {n : ℕ} {s₁ s₂ : Memory.State}
    (h : ∀ w : Fin n, s₁.mem (guessBase n + w.val) = s₂.mem (guessBase n + w.val)) :
    guessCol n s₁ = guessCol n s₂ :=
  funext fun w => by
    unfold guessCol
    rw [h w]

private theorem digit_pos_iff_notMem_delSet {n L : ℕ} {Wset : Finset (Fin n)} {s : Memory.State}
    (hW : WListSpec Wset L s)
    (hg_eq : ∀ j : Fin L,
      s.mem (guessBase n + s.mem (wListBase n + j.val)) = s.mem (digitBase n + j.val))
    (j : Fin L) :
    0 < s.mem (digitBase n + j.val) ↔
      (⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ : Fin n) ∉ delSet Wset s := by
  simp only [delSet, Finset.mem_filter, hW.entry_mem j, true_and, hg_eq j]
  omega

/-- Single-pass framed specification for `unpackGuessProg`. -/
theorem unpackGuessProg_spec {w n L : ℕ} {Wset : Finset (Fin n)} {s : Memory.State}
    (hs : MemReady w n s)
    (hW : WListSpec Wset L s) (hdig : ∀ j < L, s.mem (digitBase n + j) ≤ 2) :
    Memory.FramedTriple w s (unpackGuessProg (n, L)) (4 * (n + 1))
      (Set.Ico (guessBase n) (keepBase n)) fun _ t =>
      (∀ j : Fin L, t.mem (guessBase n + s.mem (wListBase n + j.val)) =
        s.mem (digitBase n + j.val)) ∧
      (∀ v : Fin n, v ∉ Wset → t.mem (guessBase n + v.val) = 0) ∧
      (∀ v : Fin n, t.mem (guessBase n + v.val) ≤ 2) := by
  have hw : Fits w (octWorkspace n) := by fits [hs.1.frontier_fits, hs.2]
  have hL_le := hW.card_le_n
  have hfr0 := hs.2
  unfold unpackGuessProg
  dsimp only
  refine (oct_call hs (c₂ := 3 * L) (oct_fillZero hs (by wram_omega)) (by region_omega)
    fun _ s1 hs1 hzero1 hm1 => ?_).mono (by omega) fun _ _ => id
  have hfr1 := hs1.2
  refine Memory.FramedTriple.call (c₂ := 0)
    (oct_iterate_framed (c := 3) (S := Set.Ico (guessBase n) (keepBase n))
      (fun j idx st => idx = j ∧
        (∀ i : Fin L, i.val < j →
          st.mem (guessBase n + s.mem (wListBase n + i.val)) = s.mem (digitBase n + i.val)) ∧
        ∀ v : Fin n, (∀ i : Fin L, i.val < j → s.mem (wListBase n + i.val) ≠ v.val) →
          st.mem (guessBase n + v.val) = 0)
      hs1 ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun v _ => hzero1 v.val v.isLt⟩
      (fun j hj idx st hrt ⟨hidx, hset, hzero⟩ hm_loop => by
        subst idx
        have hfrt := hrt.2
        have hltj := hW.entry_lt j hj
        have hdigj := hdig j hj
        have hst_low : ∀ a < guessBase n, st.mem a = s.mem a := fun a ha =>
          ((hm1.mono (by region_omega)).trans hm_loop).2 a (by wram_omega) (by region_omega)
        have hst_w := hst_low (wListBase n + j) (by wram_omega)
        have hst_d := hst_low (digitBase n + j) (by wram_omega)
        unfold unpackStep
        framed_triple [hst_w, hst_d, hltj, hdigj, and_self]
        refine ⟨rfl, (Fin.forall_val_lt_succ hj).mpr ⟨fun i hi => ?_, by simp⟩, fun v hv => ?_⟩
        · have hne : s.mem (wListBase n + i.val) ≠ s.mem (wListBase n + j) :=
            fun h => hi.ne (congrArg Fin.val (hW.entry_inj (j := ⟨j, hj⟩) h))
          update_simp
          exact hset i hi
        · have hne : s.mem (wListBase n + j) ≠ v.val := hv ⟨j, hj⟩ (Nat.lt_succ_self j)
          update_simp
          exact hzero v fun i hi => hv i (by omega))
      fun _ t _ ⟨_, hset_end, hzero_end⟩ _ => by
        have hset' : ∀ j : Fin L,
            t.mem (guessBase n + s.mem (wListBase n + j.val)) = s.mem (digitBase n + j.val) :=
          fun j => hset_end j j.isLt
        have hzero' : ∀ v : Fin n, v ∉ Wset → t.mem (guessBase n + v.val) = 0 :=
          fun v hv => hzero_end v fun i _ h => hv ((hW.mem_iff_exists v).mpr ⟨i, h⟩)
        refine ⟨hset', hzero', fun v => ?_⟩
        by_cases hv : v ∈ Wset
        · obtain ⟨i, hi⟩ := (hW.mem_iff_exists v).mp hv
          rw [← hi, hset' i]
          exact hdig i.val i.isLt
        · rw [hzero' v hv]
          decide)
    subset_rfl fun _ _ h _ => .pure h

/-! ### Proper-colouring check (`checkProperProg`) -/

private abbrev BadGuessPair {n L : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) {Wset : Finset (Fin n)}
    {s : Memory.State} (hW : WListSpec Wset L s) (i j : Fin L) : Prop :=
  let u : Fin n := ⟨s.mem (wListBase n + i.val), hW.entry_lt i.val i.isLt⟩
  let v : Fin n := ⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩
  0 < s.mem (digitBase n + i.val) ∧ 0 < s.mem (digitBase n + j.val) ∧
    s.mem (digitBase n + i.val) = s.mem (digitBase n + j.val) ∧ (prefixGraph G m).Adj u v

private theorem properInner_spec {w n m L : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset : Finset (Fin n)} {s : Memory.State} (hfr : octWorkspace n ≤ s.frontier)
    (hG : MatrixLoaded G s) (hW : WListSpec Wset L s) {P : Prop} [Decidable P]
    {iFin : Fin L} {ok : ℕ} (hdu : 0 < s.mem (digitBase n + iFin.val))
    (hok : ok = if P then 1 else 0) :
    Memory.FramedTriple w s
      (iterate properInnerStep (((n, m), s.mem (wListBase n + iFin.val)),
        s.mem (digitBase n + iFin.val)) L (0, ok))
      (3 * L) ∅ fun jok t => t = s ∧
        jok.2 = if P ∧ ∀ j : Fin L, ¬ BadGuessPair G m hW iFin j then 1 else 0 := by
  have hL_le := hW.card_le_n
  let uFin : Fin n := ⟨s.mem (wListBase n + iFin.val), hW.entry_lt iFin.val iFin.isLt⟩
  refine (oct_iterate_ro (c := 3)
    (fun l jok => jok.1 = l ∧
      jok.2 = if P ∧ ∀ j : Fin L, j.val < l → ¬ BadGuessPair G m hW iFin j then 1 else 0)
    ⟨rfl, by simp [hok]⟩ (fun l hl jok ⟨hj, hjok_eq⟩ => by
      let jFin : Fin L := ⟨l, hl⟩
      let vFin : Fin n := ⟨s.mem (wListBase n + l), hW.entry_lt l hl⟩
      have hpost (hb : BadGuessPair G m hW iFin jFin ↔ False) :
          jok.2 =
            if P ∧ ∀ j : Fin L, j.val < l + 1 → ¬ BadGuessPair G m hW iFin j then 1 else 0 := by
        simp only [Fin.forall_val_lt_succ hl, hjok_eq, jFin, hb, not_false_eq_true, and_true]
      have hmat : s.mem (3 + s.mem (wListBase n + iFin.val) * n + s.mem (wListBase n + l)) =
          if G.Adj uFin vFin then 1 else 0 := hG uFin vFin
      have hmul : s.mem (wListBase n + iFin.val) * n < n * n :=
        Nat.mul_lt_mul_of_pos_right uFin.isLt (by omega)
      unfold properInnerStep
      dsimp only [ProperInnerArgs.n, ProperInnerArgs.m, ProperInnerArgs.u,
        ProperInnerArgs.du, ProperInnerArgs.j, ProperInnerArgs.ok]
      rw [hj]
      framed_triple [hmat]
      · rename_i hcond hadj
        have hadj' : G.Adj uFin vFin := by simpa using hadj
        have hbad : BadGuessPair G m hW iFin jFin :=
          ⟨hdu, hcond.2.2.2.2.1, hcond.2.2.2.2.2, hadj', hcond.2.2.1, hcond.2.2.2.1⟩
        exact ⟨rfl, rfl, (ite_eq_right fun h => h.2 jFin (Nat.lt_succ_self l) hbad).symm⟩
      · rename_i _ hadj
        have hadj' : ¬ G.Adj uFin vFin := by simpa using hadj
        exact ⟨rfl, rfl, hpost ⟨fun hb => hadj' hb.2.2.2.1, False.elim⟩⟩
      · rename_i hcond
        exact ⟨rfl, rfl, hpost ⟨fun hb =>
          hcond ⟨uFin.isLt, vFin.isLt, hb.2.2.2.2.1, hb.2.2.2.2.2, hb.2.1, hb.2.2.1⟩,
          False.elim⟩⟩)).mono le_rfl fun jok _ ⟨hst', _, h⟩ =>
    ⟨hst', by simpa only [Fin.is_lt, true_implies] using h⟩

/-- Single-pass framed specification for `checkProperProg` (read-only, empty frame). -/
theorem checkProperProg_spec {w n m L : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset : Finset (Fin n)} {s : Memory.State} (hfr : octWorkspace n ≤ s.frontier)
    (hG : MatrixLoaded G s) (hW : WListSpec Wset L s)
    (hg_eq : ∀ j : Fin L,
      s.mem (guessBase n + s.mem (wListBase n + j.val)) = s.mem (digitBase n + j.val))
    (hg_le : ∀ v : Fin n, s.mem (guessBase n + v.val) ≤ 2) :
    Memory.FramedTriple w s (checkProperProg ((n, m), L)) (6 * (n + 1) ^ 2) ∅ fun res t =>
      t = s ∧ res =
        if ∀ u ∈ Wset, ∀ v ∈ Wset, (prefixGraph G m).Adj u v →
            u ∉ delSet Wset s → v ∉ delSet Wset s → guessCol n s u ≠ guessCol n s v
        then 1 else 0 := by
  have hL_le := hW.card_le_n
  unfold checkProperProg
  dsimp only
  refine (Memory.FramedTriple.read_bind (c := (3 * L + 2) * L) (by wram_omega) ?_).mono
    (by nlinarith) fun _ _ => id
  refine Memory.FramedTriple.call (c₂ := 0)
    (oct_iterate_ro (c := 3 * L + 2)
      (fun k iok => iok.1 = k ∧
        iok.2 = if ∀ i : Fin L, i.val < k → ∀ j : Fin L, ¬ BadGuessPair G m hW i j then 1 else 0)
      ⟨rfl, by simp⟩ (fun k hk iok ⟨hi, hok_eq⟩ => by
        let iFin : Fin L := ⟨k, hk⟩
        unfold properOuterStep
        dsimp only [ProperOuterArgs.n, ProperOuterArgs.m, ProperOuterArgs.L,
          ProperOuterArgs.i, ProperOuterArgs.ok]
        rw [hi]
        by_cases hdu : 0 < s.mem (digitBase n + k)
        · refine Memory.FramedTriple.read_bind (c := 3 * L + 1) (by wram_omega)
            (Memory.FramedTriple.read_bind (c := 3 * L) (by wram_omega) ?_)
          rw [ite_eq_left ⟨hW.entry_lt k hk, hdu⟩]
          refine Memory.FramedTriple.call (c₂ := 0)
            (properInner_spec (w := w) (m := m) hfr hG hW (iFin := iFin) hdu hok_eq)
            subset_rfl fun jok _ ⟨hst', hjok_end⟩ _ => .pure ⟨hst', rfl, ?_⟩
          rw [hjok_end]
          simp only [Fin.forall_val_lt_succ hk, iFin]
        · framed_triple [hdu, and_false]
          have hnb : ∀ j : Fin L, ¬ BadGuessPair G m hW iFin j := fun _ hb => hdu hb.1
          refine ⟨rfl, rfl, ?_⟩
          simp only [hok_eq, Fin.forall_val_lt_succ hk]
          simp [iFin, hnb]))
    subset_rfl fun iok t ⟨hst, _, hok_fin⟩ _ => .pure ⟨hst, ?_⟩
  rw [hok_fin]
  congr 1
  apply propext
  constructor
  · intro hno u huW v hvW hadj huD hvD hcol_eq
    obtain ⟨i, hi⟩ := (hW.mem_iff_exists u).mp huW
    obtain ⟨j, hj⟩ := (hW.mem_iff_exists v).mp hvW
    have hui : (⟨s.mem (wListBase n + i.val), hW.entry_lt i.val i.isLt⟩ : Fin n) = u := Fin.ext hi
    have hvj : (⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩ : Fin n) = v := Fin.ext hj
    have hdi := (digit_pos_iff_notMem_delSet hW hg_eq i).mpr (hui.symm ▸ huD)
    have hdj := (digit_pos_iff_notMem_delSet hW hg_eq j).mpr (hvj.symm ▸ hvD)
    have hdeq : s.mem (digitBase n + i.val) = s.mem (digitBase n + j.val) := by
      unfold guessCol at hcol_eq
      rw [← hg_eq i, hi, ← hg_eq j, hj]
      have := hg_le u
      have := hg_le v
      have hgu : 0 < s.mem (guessBase n + u.val) := by
        rw [← hi, hg_eq i]
        exact hdi
      have hgv : 0 < s.mem (guessBase n + v.val) := by
        rw [← hj, hg_eq j]
        exact hdj
      rcases (by omega : s.mem (guessBase n + u.val) = 1 ∨ s.mem (guessBase n + u.val) = 2) with
          h1 | h1 <;>
        rcases (by omega : s.mem (guessBase n + v.val) = 1 ∨ s.mem (guessBase n + v.val) = 2) with
          h2 | h2 <;> simp only [h1, h2, Nat.reduceBEq, Bool.false_eq_true,
            Bool.true_eq_false] at hcol_eq ⊢
    exact hno i i.isLt j ⟨hdi, hdj, hdeq, by rwa [hui, hvj]⟩
  · intro hprop i _ j ⟨hdi, hdj, hdeq, hadj⟩
    exact hprop _ (hW.entry_mem i) _ (hW.entry_mem j) hadj
      ((digit_pos_iff_notMem_delSet hW hg_eq i).mp hdi)
      ((digit_pos_iff_notMem_delSet hW hg_eq j).mp hdj)
      (by simp only [guessCol, hg_eq i, hg_eq j, hdeq])

/-! ### Keep/flip terminal marking (`buildTerminalsProg`) -/

private abbrev termBase (n : ℕ) : Bool → ℕ
  | false => keepBase n
  | true => flipBase n

private theorem termBase_add_lt {n : ℕ} (b : Bool) (v : Fin n) :
    termBase n b + v.val < octWorkspace n := by
  cases b <;> dsimp only [termBase] <;> wram_omega

private theorem termBase_add_ne {n : ℕ} {b₁ b₂ : Bool} (h : b₁ ≠ b₂) (v : Fin n) :
    termBase n b₁ + v.val ≠ termBase n b₂ + v.val := by
  have := v.isLt
  cases b₁ <;> cases b₂ <;> first | exact absurd rfl h | (dsimp only [termBase]; wram_omega)

private theorem termBase_notMem_pair {n : ℕ} (b : Bool) {x v : Fin n} (h : x.val ≠ v.val) :
    termBase n b + x.val ∉ ({keepBase n + v.val, flipBase n + v.val} : Set ℕ) := by
  cases b <;> dsimp only [termBase] <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] <;>
    exact ⟨by wram_omega, by wram_omega⟩

private def HasTermNbr {n m L : ℕ} (G : SimpleGraph (Fin n)) {Wset : Finset (Fin n)}
    {s : Memory.State} (hW : WListSpec Wset L s) (v : Fin n) (b : Bool) (j : ℕ) : Prop :=
  ∃ idx : Fin L, idx.val < j ∧
    let u : Fin n := ⟨s.mem (wListBase n + idx.val), hW.entry_lt idx.val idx.isLt⟩
    0 < s.mem (digitBase n + idx.val) ∧ (prefixGraph G m).Adj u v ∧
      (guessCol n s u == (s.mem (colBase n + v.val) == 1)) = b

private theorem termInnerStep_spec {w n m L : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset : Finset (Fin n)} {s st' : Memory.State} (vFin : Fin n) {j : ℕ} (hj : j < L)
    (hrt' : MemReady w n st')
    (hG : MatrixLoaded G s) (hW : WListSpec Wset L s)
    (hcol01 : ∀ v : Fin n, s.mem (colBase n + v.val) ≤ 1)
    (hg_eq : ∀ idx : Fin L,
      s.mem (guessBase n + s.mem (wListBase n + idx.val)) = s.mem (digitBase n + idx.val))
    (hg_le : ∀ v : Fin n, s.mem (guessBase n + v.val) ≤ 2)
    (hi_low : ∀ a < keepBase n, st'.mem a = s.mem a)
    (hi_term : ∀ b : Bool, st'.mem (termBase n b + vFin.val) ≤ 1 ∧
      (st'.mem (termBase n b + vFin.val) = 1 ↔ HasTermNbr (m := m) G hW vFin b j)) :
    Memory.FramedTriple w st'
      (termInnerStep (((n, m), (vFin.val, s.mem (colBase n + vFin.val))), j))
      4 ({keepBase n + vFin.val, flipBase n + vFin.val} : Set ℕ) fun idx'' st'' =>
      idx'' = j + 1 ∧
        ∀ b : Bool, st''.mem (termBase n b + vFin.val) ≤ 1 ∧
          (st''.mem (termBase n b + vFin.val) = 1 ↔ HasTermNbr (m := m) G hW vFin b (j + 1)) := by
  have hw : Fits w (octWorkspace n) := by fits [hrt'.1.frontier_fits, hrt'.2]
  have hL_le := hW.card_le_n
  have hfr' := hrt'.2
  let jFin : Fin L := ⟨j, hj⟩
  let uFin : Fin n := ⟨s.mem (wListBase n + j), hW.entry_lt j hj⟩
  have hstay (b : Bool)
      (hno : ¬ (0 < s.mem (digitBase n + j) ∧ (prefixGraph G m).Adj uFin vFin ∧
        (guessCol n s uFin == (s.mem (colBase n + vFin.val) == 1)) = b)) :
      st'.mem (termBase n b + vFin.val) ≤ 1 ∧
        (st'.mem (termBase n b + vFin.val) = 1 ↔ HasTermNbr (m := m) G hW vFin b (j + 1)) :=
    ⟨(hi_term b).1, (hi_term b).2.trans (by
      simp only [HasTermNbr, Fin.exists_val_lt_succ hj]
      exact (or_iff_left fun h => hno ⟨h.1, h.2.1, h.2.2⟩).symm)⟩
  have hmul : s.mem (wListBase n + j) * n < n * n :=
    Nat.mul_lt_mul_of_pos_right uFin.isLt (by omega)
  unfold termInnerStep
  dsimp only [TermInnerArgs.n, TermInnerArgs.m, TermInnerArgs.v, TermInnerArgs.cv]
  iterate 2 framed_triple_step
  rw [hi_low _ (by wram_omega), hi_low _ (by wram_omega)]
  by_cases hicond : s.mem (wListBase n + j) < n ∧ vFin.val < n ∧
      s.mem (wListBase n + j) < m ∧ vFin.val < m ∧ 0 < s.mem (digitBase n + j)
  · rw [ite_eq_left hicond]
    framed_triple_step
    rw [hi_low _ (by wram_omega), show s.mem _ = _ from hG uFin vFin]
    by_cases hadj : G.Adj uFin vFin
    · have hp_adj : (prefixGraph G m).Adj uFin vFin := ⟨hadj, hicond.2.2.1, hicond.2.2.2.1⟩
      rw [ite_eq_left hadj, ite_eq_left rfl,
        ← apply_ite (fun a => Memory.write a 1 >>= fun _ => pure (j + 1))]
      generalize hb₀ : (guessCol n s uFin == (s.mem (colBase n + vFin.val) == 1)) = b₀
      have hcol_iff : s.mem (digitBase n + j) - 1 = s.mem (colBase n + vFin.val) ↔ b₀ = true := by
        have hdu_le : s.mem (digitBase n + j) ≤ 2 := hg_eq jFin ▸ hg_le uFin
        have := hcol01 vFin
        have := hicond.2.2.2.2
        rw [← hb₀, guessCol, hg_eq jFin]
        rcases (by omega : s.mem (digitBase n + j) = 1 ∨ s.mem (digitBase n + j) = 2) with
            hd | hd <;>
          rcases (by omega : s.mem (colBase n + vFin.val) = 0 ∨ s.mem (colBase n + vFin.val) = 1)
            with hc | hc <;> simp only [jFin, hd, hc] <;> decide
      have hdst : (if s.mem (digitBase n + j) - 1 = s.mem (colBase n + vFin.val) then
          flipBase n + vFin.val else keepBase n + vFin.val) = termBase n b₀ + vFin.val := by
        cases b₀ <;> simp only [termBase, hcol_iff, Bool.false_eq_true, ↓reduceIte]
      have := termBase_add_lt b₀ vFin
      rw [hdst]
      framed_triple
      · cases b₀ <;> simp [termBase]
      · refine ⟨rfl, fun b => ?_⟩
        by_cases hb : b = b₀
        · subst hb
          exact ⟨by simp, ⟨fun _ => ⟨jFin, Nat.lt_succ_self j, hicond.2.2.2.2, hp_adj, hb₀⟩,
            fun _ => by simp⟩⟩
        · have := termBase_add_ne hb vFin
          update_simp
          exact hstay b fun h => hb (hb₀.symm.trans h.2.2).symm
    · framed_triple [hadj]
      exact ⟨rfl, fun b => hstay b fun h => hadj h.2.1.1⟩
  · framed_triple [hicond]
    exact ⟨rfl, fun b => hstay b fun ⟨hp, ha, _⟩ =>
      hicond ⟨uFin.isLt, vFin.isLt, ha.2.1, ha.2.2, hp⟩⟩

/-- Single-pass framed specification for `buildTerminalsProg`. Using the 2-cell frame
`{keepBase n + v, flipBase n + v}` on the inner loop preserves both `< keepBase n` and all other
vertices `x ≠ v` automatically. -/
theorem buildTerminalsProg_spec {w n m L : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {Wset : Finset (Fin n)} {s : Memory.State} (hs : MemReady w n s)
    (hG : MatrixLoaded G s) (hW : WListSpec Wset L s)
    (hcol01 : ∀ v : Fin n, s.mem (colBase n + v.val) ≤ 1)
    (hg_eq : ∀ j : Fin L,
      s.mem (guessBase n + s.mem (wListBase n + j.val)) = s.mem (digitBase n + j.val))
    (hg_le : ∀ v : Fin n, s.mem (guessBase n + v.val) ≤ 2) :
    let c₀ : Fin n → Bool := fun v => s.mem (colBase n + v.val) == 1
    Memory.FramedTriple w s (buildTerminalsProg ((n, m), L)) (8 * (n + 1) ^ 2)
      (Set.Ico (keepBase n) (flowBase n)) fun _ t =>
      (∀ v : Fin n, t.mem (keepBase n + v.val) ≤ 1 ∧
        (t.mem (keepBase n + v.val) = 1 ↔
          v ∈ keepTerminals (prefixGraph G m) (Wset : Set (Fin n))
            (delSet Wset s : Set (Fin n)) (guessCol n s) c₀)) ∧
      (∀ v : Fin n, t.mem (flipBase n + v.val) ≤ 1 ∧
        (t.mem (flipBase n + v.val) = 1 ↔
          v ∈ flipTerminals (prefixGraph G m) (Wset : Set (Fin n))
            (delSet Wset s : Set (Fin n)) (guessCol n s) c₀)) := by
  intro c₀
  have hL_le := hW.card_le_n
  have hfr0 := hs.2
  let TermPred (b : Bool) (v : Fin n) : Prop :=
    v ∉ Wset ∧ ∃ u ∈ Wset, u ∉ delSet Wset s ∧ (prefixGraph G m).Adj u v ∧
      (guessCol n s u == c₀ v) = b
  have hasNbr_L_iff (v : Fin n) (hvW : v ∉ Wset) (b : Bool) :
      HasTermNbr (m := m) G hW v b L ↔ TermPred b v := by
    refine ⟨fun ⟨idx, _, hpos, hadj, hcol⟩ =>
        ⟨hvW, _, hW.entry_mem idx, (digit_pos_iff_notMem_delSet hW hg_eq idx).mp hpos, hadj, hcol⟩,
      fun ⟨_, u, huW, huD, hadj, hcol⟩ => ?_⟩
    obtain ⟨idx, hidx⟩ := (hW.mem_iff_exists u).mp huW
    have hui : (⟨s.mem (wListBase n + idx.val), hW.entry_lt idx.val idx.isLt⟩ : Fin n) = u :=
      Fin.ext hidx
    exact ⟨idx, idx.isLt, (digit_pos_iff_notMem_delSet hW hg_eq idx).mpr (hui.symm ▸ huD),
      hui.symm ▸ hadj, hui.symm ▸ hcol⟩
  unfold buildTerminalsProg
  dsimp only [GraphStepArgs.n]
  refine (oct_call hs (c₂ := n + (4 * L + 2) * n) (oct_fillZero hs (by wram_omega))
    (by region_omega) fun _ s1 hs1 hk0 hm1 => ?_).mono (by nlinarith) fun _ _ => id
  have hfr1 := hs1.2
  refine oct_call hs1 (c₂ := (4 * L + 2) * n) (oct_fillZero hs1 (by wram_omega))
    (by region_omega) fun _ s2 hs2 hf0 hm2 => ?_
  have hm12 : Memory.Modifies (Set.Ico (keepBase n) (flowBase n)) s s2 :=
    (hm1.mono (by region_omega)).trans (hm2.mono (by region_omega))
  have hterm_zero : ∀ (x : Fin n) (b : Bool), s2.mem (termBase n b + x.val) = 0 := fun x b => by
    cases b
    · exact (hm2.2 (keepBase n + x.val) (by wram_omega) (by region_omega)).trans (hk0 x.val x.isLt)
    · exact hf0 x.val x.isLt
  refine Memory.FramedTriple.call (c₂ := 0)
    (oct_iterate_framed (c := 4 * L + 2) (S := Set.Ico (keepBase n) (flowBase n))
      (fun v idx st => idx = v ∧
        (∀ x : Fin n, x.val < v → ∀ b : Bool,
          st.mem (termBase n b + x.val) ≤ 1 ∧ (st.mem (termBase n b + x.val) = 1 ↔ TermPred b x)) ∧
        (∀ x : Fin n, v ≤ x.val → ∀ b : Bool, st.mem (termBase n b + x.val) = 0))
      hs2 ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun x _ => hterm_zero x⟩
      (fun v hv idx st hrt ⟨hidx, hdone, hzero⟩ hm_out => by
        subst idx
        have hfrt := hrt.2
        let vFin : Fin n := ⟨v, hv⟩
        have hst_low : ∀ a < keepBase n, st.mem a = s.mem a :=
          fun a ha => (hm12.trans hm_out).2 a (by wram_omega) (by region_omega)
        have hzv_W : s.mem (wBase n + v) = 0 ↔ vFin ∉ Wset := by
          rw [hW.w_mem vFin]
          by_cases h : vFin ∈ Wset <;> simp [h]
        have hst_w := hst_low (wBase n + v) (by wram_omega)
        have hst_c := hst_low (colBase n + v) (by wram_omega)
        unfold termOuterStep
        dsimp only [TermOuterArgs.n, TermOuterArgs.m, TermOuterArgs.L]
        by_cases hcond : s.mem (wBase n + v) = 0 ∧ v < m
        · refine Memory.FramedTriple.read_bind (c := 4 * L + 1) (by wram_omega)
            (Memory.FramedTriple.read_bind (c := 4 * L) (by wram_omega) ?_)
          rw [hst_w, hst_c, ite_eq_left hcond]
          refine Memory.FramedTriple.call (c₂ := 0)
            (oct_iterate_framed (c := 4) (S := ({keepBase n + v, flipBase n + v} : Set ℕ))
              (fun j idx' st' => idx' = j ∧
                ∀ b : Bool, st'.mem (termBase n b + v) ≤ 1 ∧
                  (st'.mem (termBase n b + v) = 1 ↔ HasTermNbr (m := m) G hW vFin b j))
              hrt ⟨rfl, fun b => by
                rw [hzero vFin le_rfl b]
                exact ⟨Nat.zero_le 1, by simp [HasTermNbr]⟩⟩
              (fun j hj idx' st' hrt' ⟨hidx', hi_term⟩ hm_in => by
                subst idx'
                have hi_low : ∀ a < keepBase n, st'.mem a = s.mem a := fun a ha =>
                  (hm_in.2 a (by wram_omega) (by region_omega)).trans (hst_low a ha)
                exact termInnerStep_spec (m := m) vFin hj hrt' hG hW hcol01 hg_eq hg_le hi_low
                  hi_term)
              fun _ _ _ h _ => h.2)
            (by region_omega) fun _ st' hi_term hm_in => .pure ?_
          have hother (x : Fin n) (hx : x.val ≠ v) (b : Bool) :
              st'.mem (termBase n b + x.val) = st.mem (termBase n b + x.val) :=
            hm_in.2 _ ((termBase_add_lt b x).trans_le hfrt) (termBase_notMem_pair b (v := vFin) hx)
          exact ⟨rfl, (Fin.forall_val_lt_succ hv).mpr
            ⟨fun x hx b => hother x (by omega) b ▸ hdone x hx b,
              fun b => ⟨(hi_term b).1,
                (hi_term b).2.trans (hasNbr_L_iff vFin (hzv_W.mp hcond.1) b)⟩⟩,
            fun x hx b => (hother x (by omega) b).trans (hzero x (by omega) b)⟩
        · framed_triple [hst_w, hst_c, hcond]
          refine ⟨rfl, (Fin.forall_val_lt_succ hv).mpr ⟨hdone, fun b => ?_⟩,
            fun x hx => hzero x (by omega)⟩
          rw [hzero vFin le_rfl b]
          exact ⟨Nat.zero_le 1, ⟨fun h => absurd h Nat.zero_ne_one,
            fun ⟨hnW, _, _, _, hadj, _⟩ => absurd ⟨hzv_W.mpr hnW, hadj.2.2⟩ hcond⟩⟩)
      fun _ t _ ⟨_, hdone_end, _⟩ _ =>
        ⟨fun v => ⟨(hdone_end v v.isLt false).1, by
            simpa only [termBase, TermPred, mem_keepTerminals, beq_eq_false_iff_ne, ne_eq,
              Finset.mem_coe, Bool.false_eq_true, ↓reduceIte] using (hdone_end v v.isLt false).2⟩,
          fun v => ⟨(hdone_end v v.isLt true).1, by
            simpa only [termBase, TermPred, mem_flipTerminals, beq_iff_eq,
              Finset.mem_coe, ↓reduceIte] using (hdone_end v v.isLt true).2⟩⟩)
    subset_rfl fun _ _ h _ => .pure h

/-! ### Deletion counter (`countDelProg`) and leaf commit (`commitLeafProg`) -/

/-- Single-pass framed specification for `countDelProg` (read-only, empty frame). -/
theorem countDelProg_spec {w n L : ℕ} {Wset : Finset (Fin n)} {s : Memory.State}
    (hfr : octWorkspace n ≤ s.frontier) (hW : WListSpec Wset L s)
    (hg_eq : ∀ j : Fin L,
      s.mem (guessBase n + s.mem (wListBase n + j.val)) = s.mem (digitBase n + j.val)) :
    Memory.FramedTriple w s (countDelProg (n, L)) (2 * (n + 1)) ∅ fun res t =>
      t = s ∧ res = (delSet Wset s).card := by
  have hL_le := hW.card_le_n
  let D₀ : Finset (Fin L) := Finset.univ.filter fun j => s.mem (digitBase n + j.val) = 0
  unfold countDelProg
  dsimp only
  refine (Memory.FramedTriple.read_bind (c := 1 * L) (by wram_omega) ?_).mono
    (by omega) fun _ _ => id
  refine Memory.FramedTriple.call (c₂ := 0)
    (oct_iterate_ro (c := 1)
      (fun k jc => jc.1 = k ∧ jc.2 = (D₀.filter fun j => j.val < k).card)
      ⟨rfl, by simp⟩ (fun k hk jc ⟨hk', hcnt⟩ => by
        unfold countDelStep
        dsimp only [LoopAccArgs.idx, LoopAccArgs.acc]
        rw [hk']
        framed_triple
        all_goals
          refine ⟨rfl, rfl, ?_⟩
          rw [Fin.card_filter_val_lt_succ hk, hcnt]
          simp [D₀, *]))
    subset_rfl fun jc t ⟨hst, _, hcnt_end⟩ _ => .pure ⟨hst, ?_⟩
  rw [hcnt_end, Finset.filter_eq_self.mpr fun j _ => j.isLt]
  let fEmb : Fin L → Fin n := fun j => ⟨s.mem (wListBase n + j.val), hW.entry_lt j.val j.isLt⟩
  have himg : D₀.image fEmb = delSet Wset s := by
    ext w
    simp only [D₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, delSet]
    refine ⟨fun ⟨j, hd0, hw'⟩ => hw' ▸ ⟨hW.entry_mem j, (hg_eq j).trans hd0⟩, fun ⟨hwW, hg0⟩ => ?_⟩
    obtain ⟨j, hj⟩ := (hW.mem_iff_exists w).mp hwW
    exact ⟨j, (hg_eq j).symm.trans (hj.symm ▸ hg0), Fin.ext hj⟩
  rw [← himg, Finset.card_image_of_injective _ fun i j h => hW.entry_inj (congrArg Fin.val h)]

private def commitCol {n : ℕ} (Wset : Finset (Fin n)) (s : Memory.State) (v : Fin n) : ℕ :=
  if v ∈ Wset then
    if s.mem (guessBase n + v.val) = 2 then 1 else 0
  else if s.mem (distBase n + (outIdx v).val) < splitCount n then
    if s.mem (colBase n + v.val) = 1 then 1 else 0
  else
    if s.mem (colBase n + v.val) = 1 then 0 else 1

/-- Single-pass framed specification for `commitLeafProg`. Lifting conditional writes via
`apply_ite` collapses the 2 × 4 branch tree into two straight-line writes. -/
theorem commitLeafProg_spec {w n : ℕ} {Wset : Finset (Fin n)} {s : Memory.State}
    (hs : MemReady w n s)
    (hw_mem : ∀ v : Fin n, s.mem (wBase n + v.val) = if v ∈ Wset then 1 else 0) :
    let X : Finset (Fin n) := Finset.univ.filter fun v => s.mem (sepOutBase n + v.val) = 1
    Memory.FramedTriple w s (commitLeafProg n) (8 * (n + 1)) (Set.Ico (sepBase n) (wBase n))
      fun _ t =>
        (∀ v : Fin n, t.mem (sepBase n + v.val) = if v ∈ delSet Wset s ∪ X then 1 else 0) ∧
        (∀ v : Fin n, t.mem (colBase n + v.val) ≤ 1) ∧
        (∀ v ∈ Wset, (t.mem (colBase n + v.val) == 1) = guessCol n s v) ∧
        (∀ v : Fin n, v ∉ Wset →
          (t.mem (colBase n + v.val) == 1) =
            ((s.mem (colBase n + v.val) == 1) ==
              decide (s.mem (distBase n + (outIdx v).val) < splitCount n))) := by
  intro X
  have hw : Fits w (octWorkspace n) := by fits [hs.1.frontier_fits, hs.2]
  have hsq := splitCount_sq n
  have hfr0 := hs.2
  unfold commitLeafProg
  refine (Memory.FramedTriple.read_bind (c := 7 * n) (by wram_omega) ?_).mono
    (by omega) fun _ _ => id
  refine Memory.FramedTriple.call (c₂ := 0)
    (oct_iterate_framed (c := 7) (S := Set.Ico (sepBase n) (wBase n))
      (fun v idx st => idx = v ∧
        (∀ u : Fin n, v ≤ u.val → st.mem (colBase n + u.val) = s.mem (colBase n + u.val)) ∧
        (∀ u : Fin n, u.val < v →
          st.mem (sepBase n + u.val) = (if u ∈ delSet Wset s ∪ X then 1 else 0) ∧
          st.mem (colBase n + u.val) = commitCol Wset s u))
      hs ⟨rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      (fun v hv idx st hrt ⟨hidx, hcol_ge, hdone⟩ hm_loop => by
        subst idx
        have hfrt := hrt.2
        let vFin : Fin n := ⟨v, hv⟩
        have hst_hi (a : ℕ) (h1 : wBase n ≤ a) (h2 : a < octWorkspace n) : st.mem a = s.mem a :=
          hm_loop.2 a (by omega) (by region_omega)
        have hw_iff : s.mem (wBase n + v) = 1 ↔ vFin ∈ Wset := by
          rw [hw_mem vFin]
          by_cases h : vFin ∈ Wset <;> simp [h]
        have hsep_val : (if (s.mem (wBase n + v) = 1 ∧ s.mem (guessBase n + v) = 0) ∨
            s.mem (sepOutBase n + v) = 1 then 1 else 0) =
            if vFin ∈ delSet Wset s ∪ X then 1 else 0 := by
          simp only [Finset.mem_union, delSet, Finset.mem_filter, Finset.mem_univ, true_and, X,
            vFin, hw_iff]
        have hcc_eq : (if s.mem (wBase n + v) = 1 then
            if s.mem (guessBase n + v) = 2 then 1 else 0
            else if s.mem (distBase n + (v + n + 2)) < splitCount n then
              if s.mem (colBase n + v) = 1 then 1 else 0
            else if s.mem (colBase n + v) = 1 then 0 else 1) = commitCol Wset s vFin := by
          simp only [commitCol, outIdx, hw_iff, vFin]
          rfl
        have hsep_fit : Fits w (if vFin ∈ delSet Wset s ∪ X then 1 else 0) := by
          split_ifs <;> wram_omega
        have hcol_fit : Fits w (commitCol Wset s vFin) := by
          dsimp only [commitCol]
          split_ifs <;> wram_omega
        unfold commitStep
        dsimp only
        iterate 5 framed_triple_step
        rw [hst_hi _ (by wram_omega) (by wram_omega), hst_hi _ (by wram_omega) (by wram_omega),
          hst_hi _ (by wram_omega [hsq]) (by wram_omega [hsq]), hcol_ge vFin le_rfl,
          hst_hi _ (by wram_omega [hsq]) (by wram_omega [hsq]),
          ← apply_ite (fun val => Memory.write (sepBase n + v) val >>= _)]
        simp only [← apply_ite (fun val => Memory.write (colBase n + v) val >>= fun _ =>
          pure (v + 1))]
        rw [hsep_val, hcc_eq]
        framed_triple
        refine ⟨rfl, fun u hu => ?_,
          (Fin.forall_val_lt_succ hv).mpr ⟨fun u hu => ⟨?_, ?_⟩, ⟨by update_simp, by simp [vFin]⟩⟩⟩
        · update_simp
          exact hcol_ge u (by omega)
        · have := u.isLt
          update_simp
          exact (hdone u hu).1
        · have := u.isLt
          update_simp
          exact (hdone u hu).2)
      fun _ t _ ⟨_, _, hdone_end⟩ _ => by
        refine ⟨fun v => (hdone_end v v.isLt).1,
          fun v => by
            rw [(hdone_end v v.isLt).2]
            dsimp only [commitCol]
            split_ifs <;> decide,
          fun v hvW => by
            rw [(hdone_end v v.isLt).2]
            dsimp only [commitCol]
            rw [ite_eq_left hvW]
            unfold guessCol
            by_cases h : s.mem (guessBase n + v.val) = 2 <;> simp [h],
          fun v hvW => by
            rw [(hdone_end v v.isLt).2]
            dsimp only [commitCol]
            rw [ite_eq_right hvW]
            by_cases hd : s.mem (distBase n + (outIdx v).val) < splitCount n <;>
              by_cases hc : s.mem (colBase n + v.val) = 1 <;> simp [hd, hc]⟩)
    subset_rfl fun _ _ h _ => .pure h

end Cslib.Algorithms.WordRAM.OddCycleTransversal
