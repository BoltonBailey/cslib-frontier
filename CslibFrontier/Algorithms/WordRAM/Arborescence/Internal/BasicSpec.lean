/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.BasicProg
public import CslibFrontier.Algorithms.Lean.Arborescence.Table
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.UpdateSimp

/-!
# Correctness and memory-cost specifications for basic subroutines (internal)

Proves admissibility, frame preservation, `O(n²)`/`O(n)` memory cost, and functional
correctness for `copyWordsProg`, `zeroWordsProg`, `argMinArrayProg`, `selectParentsProg`,
`findCycleProg`, and `cycleMaskProg`. The framed row contract `fillCandidateRow_spec` applies to the
parent-selection, cycle-entry and cycle-exit candidate scans.
-/

namespace Cslib.Algorithms.WordRAM.Arborescence.Internal

open Cslib.Algorithms.Lean.Arborescence
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed

/-! ### Correctness, admissibility, and `O(n³)` memory-cost specifications -/

private theorem foldl_take_finRange_succ {α : Type*} {n k : ℕ} (hk : k < n)
    (g : α → Fin n → α) (init : α) :
    ((List.finRange n).take (k + 1)).foldl g init =
      g (((List.finRange n).take k).foldl g init) ⟨k, hk⟩ := by
  rw [List.take_succ_finRange hk, List.foldl_append, List.foldl_cons, List.foldl_nil]

public theorem copyWordsProg_spec {w : ℕ} (a : CopyArgs) (s₀ : Memory.State)
    (hsrc_f : a.src + a.len ≤ s₀.frontier) (hdst_f : a.dst + a.len ≤ s₀.frontier)
    (hdisj : a.src + a.len ≤ a.dst ∨ a.dst + a.len ≤ a.src)
    (hfit_src : Fits w (a.src + a.len)) (hfit_dst : Fits w (a.dst + a.len))
    (hfit_len : Fits w a.len) (hval : ∀ i < a.len, Fits w (s₀.mem (a.src + i))) :
    let s' := (Memory.spec 0).clientState s₀ (copyWordsProg a)
    iterationSafe copyStep CopyStepSafe w a a.len 0 s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (copyWordsProg a)) ∧
      memoryCost (copyWordsProg a) s₀ ≤ 2 * a.len ∧
      s'.frontier = s₀.frontier ∧
      (∀ x, ¬(a.dst ≤ x ∧ x < a.dst + a.len) → s'.mem x = s₀.mem x) ∧
      (∀ i < a.len, s'.mem (a.dst + i) = s₀.mem (a.src + i)) := by
  intro s'
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate (w := w) (s := s₀) (c := 2)
    (S := Set.Ico a.dst (a.dst + a.len)) (body := copyStep) (safe := CopyStepSafe) (d := a)
    (n := a.len) (a₀ := 0)
    (fun k idx t => idx = k ∧ t.frontier = s₀.frontier ∧
      ∀ j < k, t.mem (a.dst + j) = s₀.mem (a.src + j))
    ⟨rfl, rfl, by simp⟩
    (fun k hk idx t ⟨hidx, hfr, hdst⟩ hmod => by
      subst idx
      have hsrc := hmod.mem_eq_of_not_mem (a := a.src + k) (by omega) (by region_omega)
      have hv := hsrc ▸ hval k hk
      refine ⟨⟨by region_omega, by region_omega, by region_omega⟩, ?_⟩
      unfold copyStep
      framed_triple
      exact ⟨rfl, hfr, Nat.forall_lt_succ_right.2
        ⟨fun j hj => by update_simp using hdst j hj, by simp [hsrc]⟩⟩)
    fun _ _ ⟨_, hfr, hdone⟩ _ => And.intro hfr hdone
  obtain ⟨hvh, hmc, hfr, hchg, hdone⟩ := hft.realization_of_frontier_eq
  exact ⟨hsafe, hvh, hmc, hfr, fun x hx => by_contra fun hne => hx (hchg x hne), hdone⟩

private theorem zeroWordsProg_spec {w : ℕ} (a : ZeroArgs) (s₀ : Memory.State)
    (hdst_f : a.dst + a.len ≤ s₀.frontier)
    (hfit_dst : Fits w (a.dst + a.len)) (hfit_len : Fits w a.len) :
    iterationSafe zeroStep ZeroStepSafe w a a.len 0 s₀ ∧
      Memory.FramedTriple w s₀ (zeroWordsProg a) a.len (Set.Ico a.dst (a.dst + a.len))
        fun _ t => t.frontier = s₀.frontier ∧ ∀ i < a.len, t.mem (a.dst + i) = 0 := by
  simpa only [zeroWordsProg, one_mul] using Memory.FramedTriple.iterate (c := 1)
    (fun k idx t => idx = k ∧ t.frontier = s₀.frontier ∧ ∀ j < k, t.mem (a.dst + j) = 0)
    ⟨rfl, rfl, by simp⟩
    (fun k hk idx t ⟨hidx, hfr, hz⟩ _ => by
      subst idx
      refine ⟨⟨by region_omega, by region_omega⟩, ?_⟩
      unfold zeroStep
      framed_triple
      exact ⟨rfl, hfr, Nat.forall_lt_succ_right.2
        ⟨fun j hj => by update_simp using hz j hj, by simp⟩⟩)
    fun _ _ ⟨_, hfr, hdone⟩ _ => And.intro hfr hdone

/-- Encodes `some j` as `j.1` and `none` as the sentinel `n`. -/
@[expose] public def optFinIdx {n : ℕ} : Option (Fin n) → ℕ
  | some j => j.val
  | none => n

public theorem argMinArrayProg_spec {w n : ℕ} (predBase costBase : ℕ)
    (pred : Fin n → Bool) (val : Fin n → ℤ) (s₀ : Memory.State)
    (h2 : Fits w 2) (hfit_p : Fits w (predBase + n)) (hfit_c : Fits w (costBase + n))
    (hfit_n : Fits w n)
    (hp_f : predBase + n ≤ s₀.frontier) (hc_f : costBase + n ≤ s₀.frontier)
    (hp_mem : ∀ i : Fin n, s₀.mem (predBase + i.val) = if pred i then 1 else 0)
    (hc_mem : ∀ i : Fin n, s₀.mem (costBase + i.val) = Signed.encode (val i)) :
    let a : ArgMinArgs := ⟨n, predBase, costBase⟩
    iterationSafe argMinStep ArgMinStepSafe w a n ⟨0, n, 0⟩ s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (argMinArrayProg a)) ∧
      memoryCost (argMinArrayProg a) s₀ ≤ 2 * n ∧
      (Memory.spec 0).clientState s₀ (argMinArrayProg a) = s₀ ∧
      (Memory.spec 0).clientResult s₀ (argMinArrayProg a) = optFinIdx (argMinFin n pred val) := by
  intro a
  let stepFn := fun (acc : Option (Fin n)) (i : Fin n) =>
    if pred i then List.argAux (fun x y => val x < val y) acc i else acc
  let Q (r : ℕ) (t : Memory.State) : Prop := t = s₀ ∧ r = optFinIdx (argMinFin n pred val)
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate (w := w) (s := s₀) (c := 2) (S := ∅)
    (body := argMinStep) (safe := ArgMinStepSafe) (d := a) (n := n) (a₀ := ⟨0, n, 0⟩)
    (Q := fun st t => Q st.bestIdx t)
    (fun k st t =>
      st.idx = k ∧ t = s₀ ∧ st.bestIdx = optFinIdx (((List.finRange n).take k).foldl stepFn none) ∧
        ∀ j, ((List.finRange n).take k).foldl stepFn none = some j →
          st.bestCost = Signed.encode (val j))
    ⟨rfl, rfl, rfl, by nofun⟩
    (fun k hk ⟨idx, bestIdx, bestCost⟩ t ⟨hidx, ht, hbi, hbc⟩ _ => by
      dsimp only at hidx hbi hbc
      subst idx t
      refine ⟨⟨h2, by region_omega, by region_omega, by region_omega⟩, ?_⟩
      rw [foldl_take_finRange_succ hk stepFn none]
      generalize ((List.finRange n).take k).foldl stepFn none = acc at hbi hbc ⊢
      unfold argMinStep
      dsimp only [a, stepFn]
      cases hp_b : pred ⟨k, hk⟩
      · framed_triple [hp_mem ⟨k, hk⟩, hc_mem ⟨k, hk⟩, hp_b, Bool.false_eq_true, Nat.zero_ne_one]
      · cases acc with
        | none =>
          framed_triple [hp_mem ⟨k, hk⟩, hc_mem ⟨k, hk⟩, hp_b, hbi, optFinIdx]
          simp [List.argAux, optFinIdx]
        | some j =>
          have hbne : bestIdx ≠ n := by simpa [hbi, optFinIdx] using j.isLt.ne
          framed_triple [hp_mem ⟨k, hk⟩, hc_mem ⟨k, hk⟩, hp_b, hbne, hbc j rfl, signedLtWord_iff]
          all_goals simp [List.argAux, optFinIdx, *])
    fun st t ⟨_, ht, hbi, _⟩ _ =>
      ⟨ht, hbi.trans (by simp [argMinFin, stepFn, List.take_of_length_le])⟩
  obtain ⟨hvh, hmc, -, ht, hr⟩ := framedTriple_iff_realization.mp <|
    hft.call (c₂ := 0) (Q := Q) subset_rfl fun _ _ h _ => .pure h
  exact ⟨hsafe, hvh, hmc, ht, hr⟩

attribute [local wram_arith] curAdjBase curCostBase candPredBase candCostBase
  frameBase frameParentBase wsSize WsFits

/-- The two consecutive candidate arrays for feasibility flags and costs in the workspace. -/
public abbrev candidateRegion (ws n : ℕ) : Set ℕ :=
  Set.Ico (candPredBase ws n) (candCostBase ws n + n)

attribute [local region_simps] candidateRegion

/-- Writing a flag and its cost touches only the candidate arrays and advances the row index. -/
public theorem writeCandidate_spec {w ws n pred cost : ℕ} {t : Memory.State} (x : Fin n)
    (hf : ws + wsSize n ≤ t.frontier) (hp : Fits w pred) (hc : Fits w cost) :
    Memory.FramedTriple w t (do
      Memory.write (candPredBase ws n + x.val) pred
      Memory.write (candCostBase ws n + x.val) cost
      pure (x.val + 1)) 2 (candidateRegion ws n) fun r t' =>
        r = x.val + 1 ∧ t' = ⟨Function.update
          (Function.update t.mem (candPredBase ws n + x.val) pred)
          (candCostBase ws n + x.val) cost, t.frontier⟩ := by
  framed_triple

/-- A scan that writes the flag and cost for its current candidate fills both arrays with
at most `budget * n` memory accesses and preserves the allocation frontier. -/
public theorem fillCandidateRow_spec {δ : Type} {body : δ × ℕ → Memory.Prog ℕ}
    {safe : ℕ → δ × ℕ → Memory.State → Prop} {d : δ} {ws w n budget : ℕ} {s : Memory.State}
    (pred cost : Fin n → ℕ)
    (step : ∀ (x : Fin n) (t : Memory.State), t.frontier = s.frontier →
      Memory.Modifies (candidateRegion ws n) s t → safe w (d, x.val) t ∧
      Memory.FramedTriple w t (body (d, x.val)) budget (candidateRegion ws n) fun r t' =>
        r = x.val + 1 ∧ t' = ⟨Function.update
          (Function.update t.mem (candPredBase ws n + x.val) (pred x))
          (candCostBase ws n + x.val) (cost x), t.frontier⟩) :
    iterationSafe body safe w d n 0 s ∧
      Memory.FramedTriple w s (iterate body d n 0) (budget * n) (candidateRegion ws n) fun _ t =>
        t.frontier = s.frontier ∧ ∀ x : Fin n,
          t.mem (candPredBase ws n + x.val) = pred x ∧
          t.mem (candCostBase ws n + x.val) = cost x := by
  refine Memory.FramedTriple.iterate
    (fun k idx t => idx = k ∧ t.frontier = s.frontier ∧ ∀ z : Fin n, z.val < k →
      t.mem (candPredBase ws n + z.val) = pred z ∧ t.mem (candCostBase ws n + z.val) = cost z)
    ⟨rfl, rfl, by simp⟩ (fun k hk idx t ⟨hi, hfr, hprev⟩ hm => ?_)
    fun _ _ ⟨_, hfr, hdone⟩ _ => ⟨hfr, fun z => hdone z z.isLt⟩
  subst idx
  obtain ⟨hs, ht⟩ := step ⟨k, hk⟩ t hfr hm
  refine ⟨hs, ht.mono le_rfl fun _ _ ⟨hr, ht'⟩ => ?_⟩
  subst hr ht'
  refine ⟨rfl, hfr, fun z hz => ?_⟩
  by_cases heq : z.val = k
  · obtain rfl : z = ⟨k, hk⟩ := Fin.ext heq
    exact ⟨by update_simp, by update_simp⟩
  · update_simp using hprev z (by omega)

private theorem fillSelectRowProg_spec {w n ws : ℕ} (vFin : Fin n)
    (a : AdjTable n) (c : CostTable ℤ n) (s : Memory.State)
    (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s.frontier)
    (ha_s : ∀ u col : Fin n, s.mem (curAdjBase ws n + u.val * n + col.val) =
      if a[u.val][col.val] then 1 else 0)
    (hc_s : ∀ u col : Fin n, s.mem (curCostBase ws n + u.val * n + col.val) =
      Signed.encode c[u.val][col.val])
    (hfit_c : ∀ u col : Fin n, Fits w (Signed.encode c[u.val][col.val])) :
    let rowArgs : SelectRowArgs :=
      ⟨n, vFin.val, curAdjBase ws n, curCostBase ws n, candPredBase ws n, candCostBase ws n⟩
    iterationSafe selectRowStep SelectRowStepSafe w rowArgs n 0 s ∧
      Memory.FramedTriple w s (fillSelectRowProg rowArgs) (4 * n)
        (candidateRegion ws n) fun _ t => t.frontier = s.frontier ∧ ∀ col : Fin n,
          t.mem (candPredBase ws n + col.val) =
            (if a[vFin.val][col.val] && col != vFin then 1 else 0) ∧
          t.mem (candCostBase ws n + col.val) = Signed.encode c[vFin.val][col.val] := by
  refine fillCandidateRow_spec _ _ fun col t hfr hmod => ?_
  have hcell := List.mul_add_lt_sq vFin.isLt col.isLt
  have ha := (hmod.mem_eq_of_not_mem (by region_omega) (by region_omega)).trans (ha_s vFin col)
  have hc := (hmod.mem_eq_of_not_mem (by region_omega) (by region_omega)).trans (hc_s vFin col)
  have hguard : ((if a[vFin.val][col.val] then 1 else 0 : ℕ) = 1 ∧ col.val ≠ vFin.val) ↔
      (a[vFin.val][col.val] && col != vFin) := by simp [bne_iff_ne, Fin.ext_iff]
  have hfit_p : Fits w (if a[vFin.val][col.val] && col != vFin then 1 else 0) := by
    split_ifs <;> exact hws.of_le (by region_omega)
  have hfit_cv := hfit_c vFin col
  refine ⟨by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact hws.of_le (by region_omega), ?_⟩
  unfold selectRowStep
  framed_triple [ha, hc, hguard]

public theorem selectParentsProg_spec {w n ws k : ℕ} (r : Fin n)
    (a : AdjTable n) (c : CostTable ℤ n) (s₀ : Memory.State)
    (hk : k < n) (hws : WsFits w ws n) (hf : ws + wsSize n ≤ s₀.frontier)
    (ha : ∀ u col : Fin n, s₀.mem (curAdjBase ws n + u.val * n + col.val) =
      if a[u.val][col.val] then 1 else 0)
    (hc : ∀ u col : Fin n, s₀.mem (curCostBase ws n + u.val * n + col.val) =
      Signed.encode c[u.val][col.val])
    (hfit_c : ∀ u col : Fin n, Fits w (Signed.encode c[u.val][col.val])) :
    let sa : SelectArgs := ⟨n, r.val, ws, k⟩
    let s' := (Memory.spec 0).clientState s₀ (selectParentsProg sa)
    let sel := selectParents a c r
    (Fits w 1 ∧ iterationSafe selectOuterStep SelectOuterStepSafe w sa n ⟨0, 1⟩ s₀) ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (selectParentsProg sa)) ∧
      memoryCost (selectParentsProg sa) s₀ ≤ (6 * n + 2) * n ∧
      s'.frontier = s₀.frontier ∧
      (∀ x, ¬((candPredBase ws n ≤ x ∧ x < candCostBase ws n + n) ∨
          (frameParentBase ws n k ≤ x ∧ x < frameParentBase ws n k + n)) →
        s'.mem x = s₀.mem x) ∧
      (Memory.spec 0).clientResult s₀ (selectParentsProg sa) = (if sel.feasible then 1 else 0) ∧
      (∀ v : Fin n, s'.mem (frameParentBase ws n k + v.val) = (sel.parents[v.val]).val) := by
  intro sa s' sel
  let optFn : Fin n → Option (Fin n) := fun v =>
    if v = r then some r
    else argMinFin n (fun col => a[v.val][col.val] && col != v) (fun col => c[v.val][col.val])
  let S : Set ℕ :=
    candidateRegion ws n ∪ Set.Ico (frameParentBase ws n k) (frameParentBase ws n k + n)
  let Q (res : ℕ) (t : Memory.State) : Prop := t.frontier = s₀.frontier ∧
    res = (if sel.feasible then 1 else 0) ∧
    ∀ v : Fin n, t.mem (frameParentBase ws n k + v.val) = (sel.parents[v.val]).val
  have h1 : Fits w 1 := hws.of_le (by wram_omega)
  have h2 : Fits w 2 := hws.of_le (by wram_omega)
  have hframe := frame_le_frames hk
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate (w := w) (s := s₀) (c := 6 * n + 2) (S := S)
    (body := selectOuterStep) (safe := SelectOuterStepSafe) (d := sa) (n := n) (a₀ := ⟨0, 1⟩)
    (Q := fun st t => Q st.feas t)
    (fun m st t => st.v = m ∧
      st.feas = (if ((List.finRange n).take m).foldl (fun acc v => acc && (optFn v).isSome) true
        then 1 else 0) ∧
      t.frontier = s₀.frontier ∧
      ∀ j : Fin n, j.val < m → t.mem (frameParentBase ws n k + j.val) = ((optFn j).getD j).val)
    ⟨rfl, rfl, rfl, by simp⟩
    (fun m hm ⟨vIdx, feasBit⟩ t ⟨hv, hfeas, hfr, hpar⟩ hmod => by
      dsimp only at hv hfeas
      subst vIdx
      set vFin : Fin n := ⟨m, hm⟩
      have ha_t (u col : Fin n) := have := List.mul_add_lt_sq u.isLt col.isLt
        (hmod.mem_eq_of_not_mem (by region_omega) (by region_omega)).trans (ha u col)
      have hc_t (u col : Fin n) := have := List.mul_add_lt_sq u.isLt col.isLt
        (hmod.mem_eq_of_not_mem (by region_omega) (by region_omega)).trans (hc u col)
      obtain ⟨hrow_safe, hrow⟩ := fillSelectRowProg_spec vFin a c t hws (hfr ▸ hf) ha_t hc_t hfit_c
      obtain ⟨_, s1, -, hs1, hrow_eq, hrow_mod, hrow_fr, hvalues⟩ := hrow.exists_eq
      obtain ⟨harg_safe, harg_vh, harg_mc, harg_s, harg_r⟩ := argMinArrayProg_spec
        (candPredBase ws n) (candCostBase ws n) (fun col => a[m][col.val] && col != vFin)
        (fun col => c[m][col.val]) s1 h2
        (hws.of_le (by wram_omega)) (hws.of_le (by wram_omega)) (hws.of_le (by wram_omega))
        (by simp only [hrow_fr, hfr]; wram_omega) (by simp only [hrow_fr, hfr]; wram_omega)
        (fun col => (hvalues col).1) (fun col => (hvalues col).2)
      have harg_eq := Memory.FramedTriple.of_readOnly harg_vh harg_s harg_r harg_mc
      refine ⟨⟨hm, hk, hws, hrow_safe, hs1 ▸ harg_safe⟩, ?_⟩
      have hpar_upd (s' : Memory.State) (hs' : Memory.Modifies (candidateRegion ws n) t s') (v : ℕ)
          (hv : v = ((optFn vFin).getD vFin).val) (j : Fin n) (hj : j.val < m + 1) :
          Function.update s'.mem (frameParentBase ws n k + m) v (frameParentBase ws n k + j.val) =
            ((optFn j).getD j).val := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | hjm
        · update_simp using (hs'.mem_eq_of_not_mem (by simp only [hfr]; region_omega)
            (by region_omega)).trans (hpar j hlt)
        · obtain rfl : j = vFin := Fin.ext hjm
          simp [hv, vFin]
      rw [foldl_take_finRange_succ hm]
      unfold selectOuterStep
      dsimp only [sa]
      by_cases hmr : m = r.val
      · have hfit_r : Fits w r.val := hws.of_le (by region_omega)
        have hvr : vFin = r := Fin.ext hmr
        framed_triple [hmr]
        exact ⟨by dsimp only; omega, by simpa [vFin, hvr, optFn] using hfeas, hfr,
          hmr ▸ hpar_upd t (Memory.Modifies.refl _ _) r.val (by simp [hvr, optFn])⟩
      · have hopt_v : optFn vFin =
            argMinFin n (fun col => a[m][col.val] && col != vFin) (fun col => c[m][col.val]) := by
          simp [optFn, show vFin ≠ r from fun h => hmr (congrArg Fin.val h), vFin]
        rw [← hopt_v] at harg_eq
        cases hopt_case : optFn vFin with
        | none =>
          rw [hopt_case, optFinIdx] at harg_eq
          have hfit_m : Fits w m := hws.of_le (by region_omega)
          framed_triple [hmr, lt_irrefl]
          exact ⟨rfl, by simp, hrow_fr.trans hfr,
            hpar_upd s1 hrow_mod m (by simp [hopt_case, vFin])⟩
        | some p =>
          rw [hopt_case, optFinIdx] at harg_eq
          have hfit_p : Fits w p.val := hws.of_le (by region_omega)
          framed_triple [hmr, p.isLt]
          exact ⟨rfl, by simpa [vFin, hopt_case] using hfeas, hrow_fr.trans hfr,
            hpar_upd s1 hrow_mod p.val (by simp [hopt_case])⟩)
    fun st t ⟨_, hfeas, hfr, hpar⟩ _ =>
      ⟨hfr, hfeas.trans (by simp [sel, selectParents, optFn, List.take_of_length_le]),
        fun v => (hpar v v.isLt).trans (by simp [sel, selectParents, optFn])⟩
  obtain ⟨hvh, hmc, hfr, hchg, hres, hpar⟩ :=
    (hft.call (c₂ := 0) (Q := Q) subset_rfl fun _ _ h _ => .pure h).realization_of_frontier_eq
  exact ⟨⟨h1, hsafe⟩, hvh, hmc, hfr, fun x hx => by_contra fun hne => hx (hchg x hne), hres, hpar⟩

private theorem hasCycleFromProg_spec {w n parentBase : ℕ} (x : Fin n) (f : ParentTable n)
    (s₀ : Memory.State) (h1 : Fits w 1) (hfit_p : Fits w (parentBase + n)) (hfit_n : Fits w n)
    (hp_f : parentBase + n ≤ s₀.frontier)
    (hf_mem : ∀ v : Fin n, s₀.mem (parentBase + v.val) = (f[v.val]).val) :
    iterationSafe hasCycleStep HasCycleStepSafe w ⟨n, parentBase, x.val⟩ n ⟨0, x.val, 0⟩ s₀ ∧
      Memory.FramedTriple w s₀ (hasCycleFromProg ⟨n, parentBase, x.val⟩) n ∅ fun r t =>
        r = (if hasCycleFrom x f then 1 else 0) ∧ t = s₀ := by
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate (w := w) (s := s₀) (c := 1) (S := ∅)
    (body := hasCycleStep) (safe := HasCycleStepSafe) (d := ⟨n, parentBase, x.val⟩) (n := n)
    (a₀ := ⟨0, x.val, 0⟩) (Q := fun st t => st.hit = (if hasCycleFrom x f then 1 else 0) ∧ t = s₀)
    (fun m st t => st.step = m ∧ st.cur = ((fun i : Fin n => f[i.val])^[m] x).val ∧
      st.hit = (if (List.range m).any fun k => (fun i : Fin n => f[i.val])^[k + 1] x == x
        then 1 else 0) ∧ t = s₀)
    ⟨rfl, rfl, rfl, rfl⟩
    (fun m hm ⟨step, cur, hit⟩ t ⟨hst, hcur, hhit, ht⟩ _ => by
      dsimp only at hst hcur hhit
      subst step t
      set curFin : Fin n := (fun i : Fin n => f[i.val])^[m] x
      have hcur_lt : cur < n := hcur ▸ curFin.isLt
      have hmem_cur := (congrArg (fun z => s₀.mem (parentBase + z)) hcur).trans (hf_mem curFin)
      refine ⟨⟨h1, by region_omega, by region_omega⟩, ?_⟩
      unfold hasCycleStep
      framed_triple [hmem_cur]
      all_goals
        refine ⟨rfl, by simp [curFin, Function.iterate_succ_apply'], ?_, rfl⟩
        simp_all [List.range_succ, Function.iterate_succ_apply', curFin, Fin.val_inj])
    fun st t ⟨_, _, hhit, ht⟩ _ => ⟨hhit.trans (by rw [hasCycleFrom_eq]), ht⟩
  refine ⟨hsafe, ?_⟩
  simpa only [hasCycleFromProg, one_mul, add_zero] using
    hft.call (c₂ := 0) subset_rfl fun _ _ h _ => .pure h

public theorem findCycleProg_spec {w n parentBase : ℕ} (r : Fin n) (f : ParentTable n)
    (s₀ : Memory.State) (h1 : Fits w 1) (hfit_p : Fits w (parentBase + n)) (hfit_n : Fits w n)
    (hf0 : 0 < s₀.frontier) (hp_f : parentBase + n ≤ s₀.frontier)
    (hf_mem : ∀ v : Fin n, s₀.mem (parentBase + v.val) = (f[v.val]).val) :
    iterationSafe findCycleOuterStep FindCycleOuterStepSafe w ⟨n, r.val, parentBase⟩ n ⟨0, n⟩ s₀ ∧
      (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (findCycleProg ⟨n, r.val, parentBase⟩)) ∧
      memoryCost (findCycleProg ⟨n, r.val, parentBase⟩) s₀ ≤ (n + 1) * n ∧
      (Memory.spec 0).clientState s₀ (findCycleProg ⟨n, r.val, parentBase⟩) = s₀ ∧
      (Memory.spec 0).clientResult s₀ (findCycleProg ⟨n, r.val, parentBase⟩) =
        optFinIdx (findCycleTable r f) := by
  let stepFn (acc : Option (Fin n)) (x : Fin n) := match acc with
    | some x0 => some x0
    | none => if x == r then none else if hasCycleFrom x f then some x else none
  let Q (res : ℕ) (t : Memory.State) : Prop := t = s₀ ∧ res = optFinIdx (findCycleTable r f)
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate (w := w) (s := s₀) (c := n + 1) (S := ∅)
    (body := findCycleOuterStep) (safe := FindCycleOuterStepSafe) (d := ⟨n, r.val, parentBase⟩)
    (n := n) (a₀ := ⟨0, n⟩) (Q := fun st t => Q st.found t)
    (fun m st t => st.v = m ∧
      st.found = optFinIdx (((List.finRange n).take m).foldl stepFn none) ∧ t = s₀)
    ⟨rfl, rfl, rfl⟩
    (fun m hm ⟨vIdx, foundIdx⟩ t ⟨hv, hfd, ht⟩ _ => by
      dsimp only at hv hfd
      subst vIdx t
      obtain ⟨hc_safe, hc_ft⟩ := hasCycleFromProg_spec ⟨m, hm⟩ f s₀ h1 hfit_p hfit_n hp_f hf_mem
      refine ⟨⟨h1, by region_omega, hc_safe⟩, ?_⟩
      rw [foldl_take_finRange_succ hm stepFn none]
      generalize ((List.finRange n).take m).foldl stepFn none = acc at hfd ⊢
      unfold findCycleOuterStep
      dsimp only [stepFn]
      cases acc with
      | some x0 => framed_triple [show foundIdx < n by simp [hfd, optFinIdx]]
      | none =>
        have hfn : ¬foundIdx < n := by simp [hfd, optFinIdx]
        by_cases hmr : m = r.val
        · framed_triple [hfn, hmr]
          exact ⟨by dsimp only; omega,
            by simp [show (⟨m, hm⟩ : Fin n) = r from Fin.ext hmr, optFinIdx], rfl⟩
        · have hne : (⟨m, hm⟩ : Fin n) ≠ r := fun h => hmr (congrArg Fin.val h)
          cases hh : hasCycleFrom ⟨m, hm⟩ f <;>
            simp only [hh, Bool.false_eq_true, ↓reduceIte] at hc_ft
          all_goals
            framed_triple [hfn, hmr]
            simp [hne, optFinIdx])
    fun st t ⟨_, hfd, ht⟩ _ =>
      ⟨ht, hfd.trans <| congrArg (optFinIdx ∘ List.foldl stepFn none)
        (List.take_of_length_le (le_of_eq List.length_finRange))⟩
  obtain ⟨hvh, hmc, -, ht, hr⟩ := framedTriple_iff_realization.mp <|
    hft.call (c₂ := 0) (Q := Q) subset_rfl fun _ _ h _ => .pure h
  exact ⟨hsafe, hvh, hmc, ht, hr⟩

public theorem cycleMaskProg_spec {w n parentBase maskBase : ℕ} (f : ParentTable n)
    (x0 : Fin n) (s₀ : Memory.State)
    (h1 : Fits w 1) (hfit_p : Fits w (parentBase + n)) (hfit_m : Fits w (maskBase + n))
    (hfit_n : Fits w n) (hp_f : parentBase + n ≤ s₀.frontier) (hm_f : maskBase + n ≤ s₀.frontier)
    (hdisj : parentBase + n ≤ maskBase ∨ maskBase + n ≤ parentBase)
    (hf_mem : ∀ v : Fin n, s₀.mem (parentBase + v.val) = (f[v.val]).val) :
    let cm : CycleMaskArgs := ⟨n, parentBase, maskBase, x0.val⟩
    let s0z := (Memory.spec 0).clientState s₀ (zeroWordsProg ⟨maskBase, n⟩)
    let s' := (Memory.spec 0).clientState s₀ (cycleMaskProg cm)
    (iterationSafe zeroStep ZeroStepSafe w ⟨maskBase, n⟩ n 0 s₀ ∧
      iterationSafe cycleMaskStep CycleMaskStepSafe w cm n ⟨0, x0.val⟩ s0z) ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (cycleMaskProg cm)) ∧
      memoryCost (cycleMaskProg cm) s₀ ≤ 3 * n ∧
      s'.frontier = s₀.frontier ∧
      (∀ addr, ¬(maskBase ≤ addr ∧ addr < maskBase + n) → s'.mem addr = s₀.mem addr) ∧
      (∀ y : Fin n, s'.mem (maskBase + y.val) = if (cycleMask f x0)[y.val] then 1 else 0) := by
  intro cm
  let S : Set ℕ := Set.Ico maskBase (maskBase + n)
  obtain ⟨hz_safe, hz_ft⟩ := zeroWordsProg_spec ⟨maskBase, n⟩ s₀ hm_f hfit_m hfit_n
  obtain ⟨_, s0z, -, hs0z, hz_eq, hz_mod, hz_fr, hz_vals⟩ := hz_ft.exists_eq
  obtain ⟨hl_safe, hl_ft⟩ := Memory.FramedTriple.iterate (w := w) (s := s0z) (c := 2) (S := S)
    (body := cycleMaskStep) (safe := CycleMaskStepSafe) (d := cm) (n := n) (a₀ := ⟨0, x0.val⟩)
    (fun m st t => st.step = m ∧ st.cur = ((fun i : Fin n => f[i.val])^[m] x0).val ∧
      t.frontier = s₀.frontier ∧
      ∀ y : Fin n, t.mem (maskBase + y.val) =
        if ∃ j < m, (fun i : Fin n => f[i.val])^[j] x0 = y then 1 else 0)
    ⟨rfl, rfl, hz_fr, fun y => by simp [hz_vals y.val y.isLt]⟩
    (fun m hm ⟨step, cur⟩ t ⟨hst, hcur, hfr, hmask⟩ hmod => by
      dsimp only at hst hcur
      subst step
      set curFin : Fin n := (fun i : Fin n => f[i.val])^[m] x0
      have hcur_lt : cur < n := hcur ▸ curFin.isLt
      have hpar_t :=
        (hmod.mem_eq_of_not_mem (by simp only [hz_fr]; omega) (by region_omega)).trans <|
        (hz_mod.mem_eq_of_not_mem (by omega) (by region_omega)).trans <|
          (congrArg (fun z => s₀.mem (parentBase + z)) hcur).trans (hf_mem curFin)
      refine ⟨⟨h1, by region_omega, by region_omega, by region_omega⟩, ?_⟩
      unfold cycleMaskStep
      dsimp only [cm]
      framed_triple [hpar_t]
      refine ⟨rfl, by simp [curFin, Function.iterate_succ_apply'], hfr, fun y => ?_⟩
      by_cases hcy : y.val = cur
      · obtain rfl : curFin = y := Fin.ext (hcur.symm.trans hcy.symm)
        update_simp
        exact (ite_eq_left ⟨m, Nat.lt_succ_self m, rfl⟩).symm
      · update_simp
        simp [hmask y, Nat.le_iff_lt_or_eq, or_and_right, exists_or,
          show (fun i : Fin n => f[i.val])^[m] x0 ≠ y from
            fun h => hcy (hcur.trans (congrArg Fin.val h)).symm])
    fun _ t ⟨_, _, hfr, hmask⟩ _ => And.intro hfr fun y =>
      (hmask y).trans (if_congr (getElem_cycleMask f x0 y).symm rfl rfl)
  have hprog : Memory.FramedTriple w s₀ (cycleMaskProg cm) (3 * n) S fun _ t =>
      t.frontier = s₀.frontier ∧
        ∀ y : Fin n, t.mem (maskBase + y.val) = if (cycleMask f x0)[y.val] then 1 else 0 :=
    (hz_eq.call_eq subset_rfl (hl_ft.call (c₂ := 0) subset_rfl fun res _ h _ =>
      Memory.FramedTriple.pure (a := res.step) h)).mono (by dsimp only; omega) fun _ _ => id
  obtain ⟨hvh, hmc, hfr, hchg, hmask⟩ := hprog.realization_of_frontier_eq
  exact ⟨⟨hz_safe, hs0z ▸ hl_safe⟩, hvh, hmc, hfr,
    fun addr haddr => by_contra fun hne => haddr (hchg addr hne), hmask⟩

end Cslib.Algorithms.WordRAM.Arborescence.Internal
