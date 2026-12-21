/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Code
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp

/-!
# LP-Free SSG Phase 1: Random-Vertex Collection, Reverse CSR Construction, and Identity Permutation

Realizes and specifies Phase 1 (`initRandAndRevCSR`) of the LP-free permutation-order Simple
Stochastic Game solver over `Cslib.WordRAM.Basis.exact`: collects the random-vertex table
`rand[0..r)`, counts in-degrees, computes reverse-CSR prefix sums, scatters reverse edges into
`revEdge[0..m)`, and initializes the identity permutation `perm[0..r)` in `O(n + m)` operations.

## Main definitions and results

* `initRandAndRevCSR`, `InitRandSafe`.
* `realizes_initRandAndRevCSR`: `Basis.exact` realization certificate with zero local work.
* `initRandAndRevCSR_spec`: functional specification establishing `InputIntact`,
  `RandListIntact`, `RevCSRIntact`, and `PermIntact (List.range r)` in
  `8 * n + 7 * m + r` operations.

## Implementation notes

* `initRandAndRevCSR_spec` is decomposed into its five natural loop specifications
  (`collectRandLoop_spec`, `countInDegLoop_spec`, `prefixRevLoop_spec`, `scatterRevOuterLoop_spec`
  via `scatterRevInner_step_spec`, and `initPermLoop_spec`) over the named invariant structure
  `ScatterInv`.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset
open scoped BigOperators
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

attribute [local wram_arith] ssgScratch memEnd metaBase nextMagBase nextSignBase matMagBase
  matSignBase escBase reachBase queueBase degBase stratBase rankBase permBase revEdgeBase
  revCurBase revOffBase randBase inEnd avgRAddr avgLAddr edgeAddr offAddr vtypeAddr

local macro "ssg_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, ssgScratch, memEnd, metaBase, nextMagBase,
    nextSignBase, matMagBase, matSignBase, escBase, reachBase, queueBase, degBase, stratBase,
    rankBase, permBase, revEdgeBase, revCurBase, revOffBase, randBase, inEnd, avgRAddr, avgLAddr,
    edgeAddr, offAddr, vtypeAddr]
  omega))

local macro "ssg_omega_all" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, ssgScratch, memEnd, metaBase, nextMagBase,
    nextSignBase, matMagBase, matSignBase, escBase, reachBase, queueBase, degBase, stratBase,
    rankBase, permBase, revEdgeBase, revCurBase, revOffBase, randBase, inEnd, avgRAddr, avgLAddr,
    edgeAddr, offAddr, vtypeAddr] at *
  omega))

/-! ## Program definition and `Basis.exact` realization -/

private def collectRandStep (d : SSGParams × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1
  let u := d.2.1
  let cnt := d.2.2
  let vt ← Memory.read (vtypeAddr u)
  if vt = 4 then
    Memory.write (randBase p + cnt) u
    pure (u + 1, cnt + 1)
  else
    pure (u + 1, cnt)

private def countInDegStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let e := d.2
  let v ← Memory.read (edgeAddr p e)
  let c ← Memory.read (revOffBase p + v + 1)
  Memory.write (revOffBase p + v + 1) (c + 1)
  pure (e + 1)

private def prefixRevStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let u := d.2
  let cur ← Memory.read (revOffBase p + u)
  let nxt ← Memory.read (revOffBase p + u + 1)
  Memory.write (revCurBase p + u) cur
  Memory.write (revOffBase p + u + 1) (cur + nxt)
  pure (u + 1)

private def scatterRevInner (d : (SSGParams × ℕ) × ℕ) : Memory.Prog ℕ := do
  let p := d.1.1
  let u := d.1.2
  let e := d.2
  let v ← Memory.read (edgeAddr p e)
  let pos ← Memory.read (revCurBase p + v)
  Memory.write (revEdgeBase p + pos) u
  Memory.write (revCurBase p + v) (pos + 1)
  pure (e + 1)

private def scatterRevOuter (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let u := d.2
  let s0 ← Memory.read (offAddr p u)
  let s1 ← Memory.read (offAddr p (u + 1))
  let _ ← iterate scatterRevInner (p, u) (s1 - s0) s0
  pure (u + 1)

private def initPermStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let i := d.2
  Memory.write (permBase p + i) i
  pure (i + 1)

/-- Phase 1 memory program: collect random vertices into `rand`, initialize the identity permutation
`perm`, and build the reverse CSR `(revOff, revEdge)` in `O(n + m)` operations. -/
def initRandAndRevCSR (p : SSGParams) : Memory.Prog Unit := do
  let _ ← iterate collectRandStep p p.n (0, 0)
  let _ ← iterate countInDegStep p p.m 0
  let _ ← iterate prefixRevStep p p.n 0
  let _ ← iterate scatterRevOuter p p.n 0
  let _ ← iterate initPermStep p p.r 0
  pure ()

private abbrev CollectRandSafe (w : ℕ) (d : SSGParams × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2.1 < d.1.n ∧ d.2.2 ≤ d.1.r

private abbrev CountInDegSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.m ∧
    s.mem (edgeAddr d.1 d.2) < d.1.n ∧
    s.mem (revOffBase d.1 + s.mem (edgeAddr d.1 d.2) + 1) ≤ d.1.m

private abbrev PrefixRevSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
    s.mem (revOffBase d.1 + d.2) + s.mem (revOffBase d.1 + d.2 + 1) ≤ d.1.m

private abbrev ScatterRevInnerSafe (w : ℕ) (d : (SSGParams × ℕ) × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.1.2 < d.1.1.n ∧ d.2 < d.1.1.m ∧
    s.mem (edgeAddr d.1.1 d.2) < d.1.1.n ∧
    s.mem (revCurBase d.1.1 + s.mem (edgeAddr d.1.1 d.2)) < d.1.1.m

private abbrev ScatterRevOuterSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
    s.mem (offAddr d.1 d.2) ≤ s.mem (offAddr d.1 (d.2 + 1)) ∧
    s.mem (offAddr d.1 (d.2 + 1)) ≤ d.1.m ∧
    iterationSafe scatterRevInner ScatterRevInnerSafe w (d.1, d.2)
      (s.mem (offAddr d.1 (d.2 + 1)) - s.mem (offAddr d.1 d.2)) (s.mem (offAddr d.1 d.2)) s

private abbrev InitPermSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.r

/-- Word-width and address safety precondition for `initRandAndRevCSR`. -/
def InitRandSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  let s1 := (Memory.spec 0).clientState s (iterate collectRandStep p p.n (0, 0))
  let s2 := (Memory.spec 0).clientState s1 (iterate countInDegStep p p.m 0)
  let s3 := (Memory.spec 0).clientState s2 (iterate prefixRevStep p p.n 0)
  let s4 := (Memory.spec 0).clientState s3 (iterate scatterRevOuter p p.n 0)
  ssgBaseSafe w p s ∧
    iterationSafe collectRandStep CollectRandSafe w p p.n (0, 0) s ∧
    iterationSafe countInDegStep CountInDegSafe w p p.m 0 s1 ∧
    iterationSafe prefixRevStep PrefixRevSafe w p p.n 0 s2 ∧
    iterationSafe scatterRevOuter ScatterRevOuterSafe w p p.n 0 s3 ∧
    iterationSafe initPermStep InitPermSafe w p p.r 0 s4

private theorem realizes_collectRandStep :
    Realizes .exact collectRandStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2.1 < d.1.n ∧ d.2.2 ≤ d.1.r)
      (fun _ _ => 0) := by
  unfold collectRandStep
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, hu, hcnt⟩ := h
    exact hw.of_le (by ssg_omega)

private theorem realizes_countInDegStep :
    Realizes .exact countInDegStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.m ∧
        s.mem (edgeAddr d.1 d.2) < d.1.n ∧
        s.mem (revOffBase d.1 + s.mem (edgeAddr d.1 d.2) + 1) ≤ d.1.m)
      (fun _ _ => 0) := by
  unfold countInDegStep
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, he, hv, hc⟩ := h
    exact hw.of_le (by ssg_omega_all)

private theorem realizes_prefixRevStep :
    Realizes .exact prefixRevStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
        s.mem (revOffBase d.1 + d.2) + s.mem (revOffBase d.1 + d.2 + 1) ≤ d.1.m)
      (fun _ _ => 0) := by
  unfold prefixRevStep
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, hu, hsum⟩ := h
    exact hw.of_le (by ssg_omega_all)

private theorem realizes_scatterRevInner :
    Realizes .exact scatterRevInner WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧ d.1.2 < d.1.1.n ∧ d.2 < d.1.1.m ∧
        s.mem (edgeAddr d.1.1 d.2) < d.1.1.n ∧
        s.mem (revCurBase d.1.1 + s.mem (edgeAddr d.1.1 d.2)) < d.1.1.m)
      (fun _ _ => 0) := by
  unfold scatterRevInner
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, hu, he, hv, hpos⟩ := h
    exact hw.of_le (by ssg_omega_all)

private theorem realizes_scatterRevOuter :
    Realizes .exact scatterRevOuter WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
        s.mem (offAddr d.1 d.2) ≤ s.mem (offAddr d.1 (d.2 + 1)) ∧
        s.mem (offAddr d.1 (d.2 + 1)) ≤ d.1.m ∧
        iterationSafe scatterRevInner
          (fun w' d' s' => ssgBaseSafe w' d'.1.1 s' ∧ d'.1.2 < d'.1.1.n ∧ d'.2 < d'.1.1.m ∧
            s'.mem (edgeAddr d'.1.1 d'.2) < d'.1.1.n ∧
            s'.mem (revCurBase d'.1.1 + s'.mem (edgeAddr d'.1.1 d'.2)) < d'.1.1.m)
          w (d.1, d.2) (s.mem (offAddr d.1 (d.2 + 1)) - s.mem (offAddr d.1 d.2))
          (s.mem (offAddr d.1 d.2)) s)
      (fun _ _ => 0) := by
  unfold scatterRevOuter
  realize [realizes_scatterRevInner]
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, hu, hle, hlm, hiter⟩ := h
    first
    | exact hle
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by ssg_omega_all)

private theorem realizes_initPermStep :
    Realizes .exact initPermStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.r)
      (fun _ _ => 0) := by
  unfold initPermStep
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, hi⟩ := h
    exact hw.of_le (by ssg_omega)

/-- `Basis.exact` realization certificate for `initRandAndRevCSR`. -/
theorem realizes_initRandAndRevCSR :
    Realizes .exact initRandAndRevCSR WordEncoding.encode WordEncoding.encode
      InitRandSafe (fun _ _ => 0) := by
  unfold initRandAndRevCSR
  realize [realizes_collectRandStep, realizes_countInDegStep, realizes_prefixRevStep,
    realizes_scatterRevOuter, realizes_initPermStep]
  all_goals
    obtain ⟨_, h1, h2, h3, h4, h5⟩ := h
    first
    | exact h1
    | exact iterationSafe_imp h2 (fun _ => rfl) (fun _ _ hx => hx)
    | exact iterationSafe_imp h3 (fun _ => rfl) (fun _ _ hx => hx)
    | exact iterationSafe_imp h4 (fun _ => rfl) (fun _ _ hx => hx)
    | exact iterationSafe_imp h5 (fun _ => rfl) (fun _ _ hx => hx)

/-! ## Reverse-CSR prefix sums and per-loop specifications -/

private def revPref (G : SimpleStochasticGame) (k : ℕ) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin G.n => v.val < k), (revAdj G v).length

private theorem revPref_succ (G : SimpleStochasticGame) {k : ℕ} (hk : k < G.n) :
    revPref G (k + 1) = revPref G k + (revAdj G ⟨k, hk⟩).length := by
  have hfilt : Finset.univ.filter (fun v : Fin G.n => v.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun v : Fin G.n => v.val < k)) := by
    ext v
    simp [Fin.ext_iff, le_iff_lt_or_eq, or_comm]
  dsimp only [revPref]
  rw [hfilt, Finset.sum_insert (by simp), Nat.add_comm]

private theorem revPref_le_m (G : SimpleStochasticGame) (k : ℕ) :
    revPref G k ≤ G.m :=
  (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq (sum_revAdj_length G)

private theorem revPref_mono (G : SimpleStochasticGame) {a b : ℕ} (hab : a ≤ b) :
    revPref G a ≤ revPref G b :=
  Finset.sum_le_sum_of_subset fun _ hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega

private theorem revPref_n (G : SimpleStochasticGame) : revPref G G.n = G.m := by
  simp [revPref, sum_revAdj_length]

private theorem count_edges_eq_revAdj_length {inst : SSGInstance} {s : Memory.State}
    (hin : InputIntact inst s) (v : Fin inst.game.n) :
    ((List.range inst.game.m).map fun e => s.mem (edgeAddr (pInst inst) e)).count v.val =
      (revAdj inst.game v).length := by
  suffices ∀ k ≤ inst.game.n,
      ((List.range (ssgOffset inst.game k)).map fun e =>
          s.mem (edgeAddr (pInst inst) e)).count v.val =
        ∑ u ∈ Finset.univ.filter (fun u : Fin inst.game.n => u.val < k),
          (inst.game.adj u).count v by
    simpa [ssgOffset_n, revAdj_length] using this inst.game.n le_rfl
  intro k hk
  induction k with
  | zero => simp [ssgOffset_zero]
  | succ k ih =>
    have hlt : k < inst.game.n := by omega
    rw [ssgOffset_succ inst.game hlt, List.range_add, List.map_append, List.count_append,
      ih (by omega)]
    have hseg : ((List.range (inst.game.adj ⟨k, hlt⟩).length).map fun d =>
          s.mem (edgeAddr (pInst inst) (ssgOffset inst.game k + d))) =
        (inst.game.adj ⟨k, hlt⟩).map Fin.val :=
      List.ext_getElem (by simp) fun d hd _ => by
        simpa using hin.edge ⟨k, hlt⟩ d (by simpa using hd)
    have hfilt : Finset.univ.filter (fun u : Fin inst.game.n => u.val < k + 1) =
        insert ⟨k, hlt⟩ (Finset.univ.filter (fun u : Fin inst.game.n => u.val < k)) := by
      ext u
      simp [Fin.ext_iff, le_iff_lt_or_eq, or_comm]
    rw [List.map_map, hfilt, Finset.sum_insert (by simp), Nat.add_comm]
    exact congrArg (· + _)
      (by rw [Function.comp_def, hseg, List.count_map_of_injective _ _ Fin.val_injective])

private theorem collectRandLoop_spec {inst : SSGInstance} {w : ℕ} {s₀ : Memory.State}
    (hbase : ssgBaseSafe w (pInst inst) s₀) (hin : InputIntact inst s₀) :
    let p := pInst inst
    iterationSafe collectRandStep CollectRandSafe w p p.n (0, 0) s₀ ∧
      Memory.FramedTriple w s₀ (iterate collectRandStep p p.n (0, 0)) (2 * p.n)
        (Set.Ico (randBase p) (revOffBase p)) fun _ t => RandListIntact inst t := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, _, _, _, hfr⟩ := hbase
  let prefRand (k : ℕ) : List (Fin inst.game.n) :=
    ((List.finRange inst.game.n).take k).filter fun u => inst.game.vtype u == .avg
  have hpref_len (k : ℕ) : (prefRand k).length ≤ inst.game.r :=
    ((List.take_sublist k (List.finRange inst.game.n)).filter _).length_le
  have hpref_succ (k : ℕ) (hk : k < inst.game.n) :
      prefRand (k + 1) =
        if inst.game.vtype ⟨k, hk⟩ == .avg then prefRand k ++ [⟨k, hk⟩] else prefRand k := by
    simp only [prefRand, List.take_add_one,
      List.getElem?_eq_getElem (show k < (List.finRange inst.game.n).length by simpa using hk),
      List.getElem_finRange, Fin.cast_mk, Option.toList_some, List.filter_append, List.filter_cons,
      List.filter_nil]
    split_ifs <;> simp
  exact Memory.FramedTriple.iterate
    (fun k st t => st = (k, (prefRand k).length) ∧
      ∀ j (hj : j < (prefRand k).length), t.mem (randBase p + j) = ((prefRand k)[j]'hj).val)
    ⟨by simp [prefRand], fun _ hj => by simp [prefRand] at hj⟩
    (fun k hk st t ⟨hst, hrand⟩ hmod => by
      subst hst
      have ht_base := ssgBaseSafe_of_modifies hbase hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht_in := hin.of_modifies_Ico hfr hmod (by ssg_omega)
      refine ⟨⟨ht_base, hk, hpref_len k⟩, ?_⟩
      unfold collectRandStep
      have hvt_iff : t.mem (vtypeAddr k) = 4 ↔ (inst.game.vtype ⟨k, hk⟩ == .avg) = true := by
        rw [ht_in.vtype ⟨k, hk⟩, (vtype_tag_eq_iff _).2.2.2.2, beq_iff_eq]
      by_cases h4 : t.mem (vtypeAddr k) = 4
      · have hs : prefRand (k + 1) = prefRand k ++ [⟨k, hk⟩] := by
          simpa [hvt_iff.mp h4] using hpref_succ k hk
        have hlt_r : (prefRand k).length < p.r :=
          Nat.lt_of_succ_le (by simpa [hs] using hpref_len (k + 1))
        have hfit_k : Fits w k := hw.of_le (by ssg_omega)
        framed_triple [h4]
        refine ⟨by simp [hs], fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa [hs] using hj)) with hj' | rfl <;>
          update_simp
        · grind [hrand j hj']
        · grind
      · have hs : prefRand (k + 1) = prefRand k := by
          simpa [mt hvt_iff.mpr h4] using hpref_succ k hk
        framed_triple [h4]
        exact ⟨by rw [hs], fun j hj => by simpa [hs] using hrand j (hs ▸ hj)⟩)
    (fun _ t ⟨_, hrand⟩ _ k => by
      have hfull : prefRand p.n = inst.game.randomVertices := by
        simp [prefRand, SimpleStochasticGame.randomVertices, p, List.take_of_length_le]
      exact (hrand k.val (hfull.symm ▸ k.isLt)).trans
        (congrArg Fin.val (by grind [SimpleStochasticGame.randomVertex])))

private theorem countInDegLoop_spec {inst : SSGInstance} {w : ℕ} {s1 : Memory.State}
    (hs1_base : ssgBaseSafe w (pInst inst) s1) (hs1_in : InputIntact inst s1)
    (hs1_z : ∀ a, revOffBase (pInst inst) ≤ a → a < memEnd (pInst inst) → s1.mem a = 0) :
    let p := pInst inst
    iterationSafe countInDegStep CountInDegSafe w p p.m 0 s1 ∧
      Memory.FramedTriple w s1 (iterate countInDegStep p p.m 0) (3 * p.m)
        (Set.Ico (revOffBase p) (revCurBase p))
        fun _ t => t.mem (revOffBase p) = 0 ∧
          ∀ v : Fin inst.game.n,
            t.mem (revOffBase p + v.val + 1) = (revAdj inst.game v).length := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, _, _, _, hfr1⟩ := hs1_base
  exact Memory.FramedTriple.iterate
    (fun k idx t => idx = k ∧ t.mem (revOffBase p) = 0 ∧
      ∀ v : Fin inst.game.n, t.mem (revOffBase p + v.val + 1) =
        ((List.range k).map fun e => s1.mem (edgeAddr p e)).count v.val)
    ⟨rfl, hs1_z _ le_rfl (by ssg_omega), fun v => by
      have hv := v.isLt
      simpa using hs1_z (revOffBase p + v.val + 1) (by ssg_omega) (by ssg_omega)⟩
    (fun k hk idx t ⟨hidx, hz0, hcnt⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs1_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have hv_lt : t.mem (edgeAddr p k) < p.n :=
        (hs1_in.of_modifies_Ico hfr1 hmod (by ssg_omega)).edge_lt_n hk
      have hcnt_le : t.mem (revOffBase p + t.mem (edgeAddr p k) + 1) ≤ p.m := by
        rw [hcnt ⟨t.mem (edgeAddr p k), hv_lt⟩]
        exact (List.count_le_length ..).trans (by simp; omega)
      refine ⟨⟨ht_base, hk, hv_lt, hcnt_le⟩, ?_⟩
      unfold countInDegStep
      have he_eq : t.mem (edgeAddr p k) = s1.mem (edgeAddr p k) :=
        mem_eq_of_modifies_Ico_lt hfr1 hmod (by ssg_omega) (by ssg_omega)
      have hfit_c : Fits w (t.mem (revOffBase p + t.mem (edgeAddr p k) + 1) + 1) :=
        hw.of_le (by ssg_omega_all)
      framed_triple
      refine ⟨rfl, by update_simp using hz0, fun v => ?_⟩
      rw [List.range_succ, List.map_append, List.count_append, List.map_singleton,
        List.count_singleton, ← he_eq]
      by_cases heqv : v.val = t.mem (edgeAddr p k) <;> update_simp
      · simp [← heqv, hcnt v]
      · simp [hcnt v, Ne.symm heqv])
    (fun _ t ⟨_, hz0, hcnt⟩ _ =>
      ⟨hz0, fun v => (hcnt v).trans (count_edges_eq_revAdj_length hs1_in v)⟩)

private theorem prefixRevLoop_spec {inst : SSGInstance} {w : ℕ} {s2 : Memory.State}
    (hs2_base : ssgBaseSafe w (pInst inst) s2)
    (hs2_z0 : s2.mem (revOffBase (pInst inst)) = 0)
    (hs2_deg : ∀ v : Fin inst.game.n,
      s2.mem (revOffBase (pInst inst) + v.val + 1) = (revAdj inst.game v).length) :
    let p := pInst inst
    iterationSafe prefixRevStep PrefixRevSafe w p p.n 0 s2 ∧
      Memory.FramedTriple w s2 (iterate prefixRevStep p p.n 0) (4 * p.n)
        (Set.Ico (revOffBase p) (revEdgeBase p))
        fun _ t => (∀ u ≤ p.n, t.mem (revOffBase p + u) = revPref inst.game u) ∧
          (∀ u < p.n, t.mem (revCurBase p + u) = revPref inst.game u) := by
  set p := pInst inst
  have hw : Fits w (memEnd p + 8) := hs2_base.1
  exact Memory.FramedTriple.iterate
    (fun k idx t => idx = k ∧
      (∀ u ≤ k, t.mem (revOffBase p + u) = revPref inst.game u) ∧
      (∀ v : Fin inst.game.n, k ≤ v.val →
        t.mem (revOffBase p + v.val + 1) = (revAdj inst.game v).length) ∧
      (∀ u < k, t.mem (revCurBase p + u) = revPref inst.game u))
    ⟨rfl, fun u hu => by simpa [revPref, Nat.eq_zero_of_le_zero hu] using hs2_z0,
      fun v _ => hs2_deg v, fun _ hu => by omega⟩
    (fun k hk idx t ⟨hidx, hoff, hrem, hcur⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs2_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have h1 : t.mem (revOffBase p + k) = revPref inst.game k := hoff k le_rfl
      have h2 : t.mem (revOffBase p + k + 1) = (revAdj inst.game ⟨k, hk⟩).length :=
        hrem ⟨k, hk⟩ le_rfl
      have hsum_le : t.mem (revOffBase p + k) + t.mem (revOffBase p + k + 1) ≤ p.m := by
        rw [h1, h2, ← revPref_succ inst.game hk]
        exact revPref_le_m inst.game (k + 1)
      refine ⟨⟨ht_base, hk, hsum_le⟩, ?_⟩
      unfold prefixRevStep
      have hfit1 : Fits w (t.mem (revOffBase p + k)) := hw.of_le (by ssg_omega_all)
      have hfit2 : Fits w (t.mem (revOffBase p + k) + t.mem (revOffBase p + k + 1)) :=
        hw.of_le (by ssg_omega_all)
      framed_triple
      refine ⟨rfl, fun u hu => ?_, fun v hv => ?_, fun u hu => ?_⟩
      · rcases Nat.le_succ_iff.mp hu with hu' | rfl <;> update_simp
        · exact hoff u hu'
        · rw [h1, h2, revPref_succ inst.game hk]
      · have := v.isLt
        update_simp using hrem v (by omega)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl <;> update_simp
        · exact hcur u hu'
        · exact h1)
    (fun _ t ⟨_, hoff, _, hcur⟩ _ => ⟨hoff, hcur⟩)

private def writtenBefore (G : SimpleStochasticGame) (u k : ℕ) (v : Fin G.n) : ℕ :=
  (∑ w ∈ Finset.univ.filter (fun w : Fin G.n => w.val < u), (G.adj w).count v) +
    if hu : u < G.n then ((G.adj ⟨u, hu⟩).take k).count v else 0

private structure ScatterInv (inst : SSGInstance) (u k : ℕ) (t : Memory.State) : Prop where
  cur_eq : ∀ v : Fin inst.game.n,
    t.mem (revCurBase (pInst inst) + v.val) =
      revPref inst.game v.val + writtenBefore inst.game u k v
  edge_lt : ∀ v : Fin inst.game.n, ∀ d < writtenBefore inst.game u k v,
    t.mem (revEdgeBase (pInst inst) + (revPref inst.game v.val + d)) < (pInst inst).n
  edge_count : ∀ v w : Fin inst.game.n,
    ((List.range (writtenBefore inst.game u k v)).map fun d =>
      t.mem (revEdgeBase (pInst inst) + (revPref inst.game v.val + d))).count w.val =
    if w.val < u then (inst.game.adj w).count v
    else if _ : w.val = u then ((inst.game.adj w).take k).count v else 0

private theorem writtenBefore_le (G : SimpleStochasticGame) (u k : ℕ) (v : Fin G.n) :
    writtenBefore G u k v ≤ (revAdj G v).length := by
  rw [revAdj_length]
  dsimp only [writtenBefore]
  split_ifs with hlt
  · have htake_le : ((G.adj ⟨u, hlt⟩).take k).count v ≤ (G.adj ⟨u, hlt⟩).count v :=
      (List.take_sublist k _).count_le v
    have hle := Finset.sum_le_univ_sum_of_nonneg (f := fun w : Fin G.n => (G.adj w).count v)
      (fun _ => Nat.zero_le _)
      (s := insert ⟨u, hlt⟩ (Finset.univ.filter fun w : Fin G.n => w.val < u))
    rw [Finset.sum_insert (by simp)] at hle
    omega
  · simpa using Finset.sum_le_univ_sum_of_nonneg (f := fun w : Fin G.n => (G.adj w).count v)
      (fun _ => Nat.zero_le _)

private theorem writtenBefore_step (G : SimpleStochasticGame) {u k : ℕ} (hu : u < G.n)
    (hk : k < (G.adj ⟨u, hu⟩).length) (v' : Fin G.n) :
    writtenBefore G u (k + 1) v' =
      writtenBefore G u k v' + if v' = (G.adj ⟨u, hu⟩)[k]'hk then 1 else 0 := by
  simp only [writtenBefore, dite_eq_left hu, List.take_add_one, List.getElem?_eq_getElem hk,
    Option.toList_some, List.count_append, List.count_singleton]
  by_cases hvv : v' = (G.adj ⟨u, hu⟩)[k]'hk <;> simp [hvv, Ne.symm, Nat.add_assoc]

private theorem writtenBefore_shift (G : SimpleStochasticGame) {u : ℕ} (hu : u < G.n)
    (v : Fin G.n) :
    writtenBefore G (u + 1) 0 v = writtenBefore G u (G.adj ⟨u, hu⟩).length v := by
  have hfilt : Finset.univ.filter (fun w : Fin G.n => w.val < u + 1) =
      insert ⟨u, hu⟩ (Finset.univ.filter (fun w : Fin G.n => w.val < u)) := by
    ext w
    simp [Fin.ext_iff, le_iff_lt_or_eq, or_comm]
  simp only [writtenBefore, hfilt, dite_eq_left hu, List.take_length, List.take_zero,
    List.count_nil]
  rw [Finset.sum_insert (by simp)]
  split_ifs <;> simp [Nat.add_comm]

private theorem ScatterInv.shift {inst : SSGInstance} {u : ℕ} (hu : u < inst.game.n)
    {t' : Memory.State} (h : ScatterInv inst u (inst.game.adj ⟨u, hu⟩).length t') :
    ScatterInv inst (u + 1) 0 t' := by
  refine ⟨fun v => (h.cur_eq v).trans (by rw [writtenBefore_shift inst.game hu v]),
    fun v d hd => h.edge_lt v d (by rwa [← writtenBefore_shift inst.game hu v]), fun v w => ?_⟩
  rw [writtenBefore_shift inst.game hu v, h.edge_count v w]
  by_cases hw_lt : w.val < u
  · simp [hw_lt, show w.val < u + 1 by omega]
  · by_cases hw_eq : w.val = u
    · simp [show w = ⟨u, hu⟩ from Fin.ext hw_eq]
    · simp [hw_lt, hw_eq, show ¬w.val < u + 1 by omega]

private theorem scatterRevInner_step_spec {inst : SSGInstance} {w u k : ℕ} {t' : Memory.State}
    (hu : u < inst.game.n) (hk : k < (inst.game.adj ⟨u, hu⟩).length)
    (ht'_base : ssgBaseSafe w (pInst inst) t') (ht'_in : InputIntact inst t')
    (hsc : ScatterInv inst u k t') :
    let p := pInst inst
    let e := ssgOffset inst.game u + k
    ScatterRevInnerSafe w ((p, u), e) t' ∧
      Memory.FramedTriple w t' (scatterRevInner ((p, u), e)) 4
        (Set.Ico (revCurBase p) (permBase p))
        fun e' t'' => e' = ssgOffset inst.game u + (k + 1) ∧ ScatterInv inst u (k + 1) t'' := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, _, _, _, hfr_t'⟩ := ht'_base
  have he_lt_m : ssgOffset inst.game u + k < p.m := (Nat.add_lt_add_left hk _).trans_le <|
    (ssgOffset_succ inst.game hu).symm.trans_le (ssgOffset_le_m hu)
  let v : Fin inst.game.n := (inst.game.adj ⟨u, hu⟩)[k]'hk
  have hv_eq : t'.mem (edgeAddr p (ssgOffset inst.game u + k)) = v.val := ht'_in.edge ⟨u, hu⟩ k hk
  have hwb_lt : writtenBefore inst.game u k v < (revAdj inst.game v).length := Nat.lt_of_succ_le <|
    by simpa [v, writtenBefore_step inst.game hu hk v] using writtenBefore_le inst.game u (k + 1) v
  have hslot_lt (x : Fin inst.game.n) {d : ℕ} (hd : d < (revAdj inst.game x).length) :
      revPref inst.game x.val + d < revPref inst.game (x.val + 1) :=
    (Nat.add_lt_add_left hd _).trans_eq (Fin.eta x x.isLt ▸ revPref_succ inst.game x.isLt).symm
  have hpos_eq : t'.mem (revCurBase p + v.val) = _ := hsc.cur_eq v
  have hpos_lt_m := (hslot_lt v hwb_lt).trans_le (revPref_le_m inst.game _)
  refine ⟨⟨ht'_base, hu, he_lt_m, hv_eq.symm ▸ v.isLt, hv_eq.symm ▸ hpos_eq.symm ▸ hpos_lt_m⟩, ?_⟩
  unfold scatterRevInner
  have hdisj_slot (v' : Fin inst.game.n) {d : ℕ} (hd : d < writtenBefore inst.game u k v') :
      revEdgeBase p + (revPref inst.game v'.val + d) ≠
        revEdgeBase p + (revPref inst.game v.val + writtenBefore inst.game u k v) := by
    rcases lt_trichotomy v'.val v.val with hlt | heq | hlt
    · have := (hslot_lt v' (hd.trans_le (writtenBefore_le ..))).trans_le (revPref_mono _ hlt)
      omega
    · rw [Fin.ext heq] at hd ⊢
      omega
    · have := (hslot_lt v hwb_lt).trans_le (revPref_mono _ hlt)
      omega
  have ⟨_, _⟩ : Fits w u ∧ Fits w (revPref inst.game v.val + writtenBefore inst.game u k v + 1) :=
    ⟨hw.of_le (by ssg_omega), hw.of_le (by ssg_omega)⟩
  framed_triple [hv_eq, hpos_eq]
  refine ⟨by omega, fun v' => ?_, fun v' d hd => ?_, fun v' w' => ?_⟩
  · rw [writtenBefore_step inst.game hu hk v']
    obtain rfl | hvv := eq_or_ne v' v
    · update_simp
    · have := Fin.val_ne_of_ne hvv
      update_simp using (hsc.cur_eq v').trans (Nat.add_zero _).symm
  · rw [writtenBefore_step inst.game hu hk v'] at hd
    by_cases hlt : d < writtenBefore inst.game u k v'
    · update_simp [hdisj_slot v' hlt] using hsc.edge_lt v' d hlt
    · obtain ⟨rfl, rfl⟩ : v' = v ∧ d = writtenBefore inst.game u k v' := by grind
      update_simp using hu
  · rw [writtenBefore_step inst.game hu hk v']
    trans (((List.range (writtenBefore inst.game u k v')).map fun d =>
        t'.mem (revEdgeBase p + (revPref inst.game v'.val + d))).count w'.val +
      if v' = v ∧ w'.val = u then 1 else 0)
    · obtain rfl | hvv := eq_or_ne v' v
      · simp only [v, ite_true, true_and, List.range_succ, List.map_append, List.count_append,
          List.map_singleton, List.count_singleton]
        rw [List.map_congr_left fun d hd => by update_simp [hdisj_slot v (List.mem_range.mp hd)]]
        update_simp
        by_cases hw_eq : w'.val = u <;> simp [hw_eq, Ne.symm, p]
      · simp only [v, hvv, ite_false, false_and, Nat.add_zero]
        congr 1
        exact List.map_congr_left fun d hd => by update_simp [hdisj_slot v' (List.mem_range.mp hd)]
    · rw [hsc.edge_count v' w']
      by_cases hw_eq : w'.val = u
      · obtain rfl : w' = ⟨u, hu⟩ := Fin.ext hw_eq
        simp only [lt_irrefl, ite_false, dite_true, List.take_add_one, List.getElem?_eq_getElem hk,
          Option.toList_some, List.count_append, List.count_singleton]
        grind
      · simp [hw_eq]

private theorem scatterRevOuterLoop_spec {inst : SSGInstance} {w : ℕ} {s3 : Memory.State}
    (hs3_base : ssgBaseSafe w (pInst inst) s3) (hs3_in : InputIntact inst s3)
    (hs3_off : ∀ u ≤ (pInst inst).n, s3.mem (revOffBase (pInst inst) + u) = revPref inst.game u)
    (hs3_cur : ∀ u < (pInst inst).n, s3.mem (revCurBase (pInst inst) + u) = revPref inst.game u) :
    let p := pInst inst
    iterationSafe scatterRevOuter ScatterRevOuterSafe w p p.n 0 s3 ∧
      Memory.FramedTriple w s3 (iterate scatterRevOuter p p.n 0) (2 * p.n + 4 * p.m)
        (Set.Ico (revCurBase p) (permBase p)) fun _ t => RevCSRIntact inst t := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have hfr3 : memEnd p ≤ s3.frontier := hs3_base.2.2.2.2
  let cost (u : ℕ) : ℕ :=
    if hu : u < inst.game.n then 2 + 4 * (inst.game.adj ⟨u, hu⟩).length else 2
  have hsum_L4 : (∑ u ∈ Finset.range p.n, cost u) = 2 * p.n + 4 * p.m := by
    rw [← Fin.sum_univ_eq_sum_range cost inst.game.n]
    simp [cost, Finset.sum_add_distrib, ← Finset.mul_sum, SimpleStochasticGame.m, p, Nat.mul_comm]
  dsimp only
  rw [← hsum_L4]
  exact Memory.FramedTriple.iterate_sum cost (fun u idx t => idx = u ∧ ScatterInv inst u 0 t)
    ⟨rfl, fun v => by simpa [writtenBefore] using hs3_cur v.val v.isLt,
      fun _ _ hd => by simp [writtenBefore] at hd, fun _ _ => by simp [writtenBefore]⟩
    (fun u hu idx t ⟨hidx, hsc⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs3_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht_in := hs3_in.of_modifies_Ico hfr3 hmod (by ssg_omega)
      have hs0_eq : t.mem (offAddr p u) = ssgOffset inst.game u := ht_in.off ⟨u, by omega⟩
      have hs1_eq : t.mem (offAddr p (u + 1)) = ssgOffset inst.game (u + 1) :=
        ht_in.off ⟨u + 1, by omega⟩
      have hdiff : ssgOffset inst.game (u + 1) - ssgOffset inst.game u =
          (inst.game.adj ⟨u, hu⟩).length := by
        simp [ssgOffset_succ inst.game hu]
      have hinner := Memory.FramedTriple.iterate
        (n := (inst.game.adj ⟨u, hu⟩).length) (a₀ := ssgOffset inst.game u)
        (fun k e t' => e = ssgOffset inst.game u + k ∧ ScatterInv inst u k t')
        ⟨by omega, hsc⟩
        (fun k hk e t' ⟨he, hsc'⟩ hmod' => by
          subst e
          exact scatterRevInner_step_spec hu hk (ssgBaseSafe_of_modifies ht_base hmod')
            (ht_in.of_modifies_Ico hfr_t hmod' (by ssg_omega)) hsc')
        fun _ _ h _ => h.2
      obtain ⟨_, t', _, _, hft_in, -, hsc'⟩ := hinner.2.exists_eq
      refine ⟨⟨ht_base, hu, hs0_eq.symm ▸ hs1_eq.symm ▸ ssgOffset_mono (by omega),
        hs1_eq.symm ▸ ssgOffset_le_m hu, by rw [hs0_eq, hs1_eq, hdiff]; exact hinner.1⟩, ?_⟩
      unfold scatterRevOuter
      dsimp only [cost]
      rw [dite_eq_left hu]
      framed_triple [hs0_eq, hs1_eq, hdiff]
      exact ⟨rfl, hsc'.shift hu⟩)
    (fun _ t ⟨_, hsc⟩ hmod => by
      have hoff (u : ℕ) (hu : u ≤ p.n) : t.mem (revOffBase p + u) = revPref inst.game u :=
        (mem_eq_of_modifies_Ico_lt hfr3 hmod (by ssg_omega) (by ssg_omega)).trans (hs3_off u hu)
      have hwb_full (v : Fin inst.game.n) :
          writtenBefore inst.game p.n 0 v = (revAdj inst.game v).length := by
        simp [writtenBefore, revAdj_length, p]
      refine ⟨by simpa [revPref] using hoff 0 (Nat.zero_le _),
        fun v => by
          rw [hoff (v.val + 1) v.isLt, hoff v.val v.isLt.le, revPref_succ inst.game v.isLt],
        by rw [hoff p.n le_rfl, revPref_n inst.game],
        fun e he => by
          obtain ⟨v, d, hd, rfl⟩ := exists_prefix_slot (by simp [revPref])
            (fun v => revPref_succ inst.game v.isLt) (revPref_n inst.game ▸ he)
          exact hsc.edge_lt v d (hwb_full v ▸ hd),
        fun v u => by
          dsimp only
          rw [hoff v.val v.isLt.le, hoff (v.val + 1) v.isLt,
            revPref_succ inst.game v.isLt, Nat.add_sub_cancel_left]
          simpa [hwb_full v, p, u.isLt] using hsc.edge_count v u⟩)

private theorem initPermLoop_spec {inst : SSGInstance} {w : ℕ} {s4 : Memory.State}
    (hs4_base : ssgBaseSafe w (pInst inst) s4) :
    let p := pInst inst
    iterationSafe initPermStep InitPermSafe w p p.r 0 s4 ∧
      Memory.FramedTriple w s4 (iterate initPermStep p p.r 0) (1 * p.r)
        (Set.Ico (permBase p) (rankBase p))
        fun _ t => PermIntact inst (List.range inst.game.r) t := by
  set p := pInst inst
  have hw : Fits w (memEnd p + 8) := hs4_base.1
  exact Memory.FramedTriple.iterate
    (fun k idx t => idx = k ∧ ∀ i < k, t.mem (permBase p + i) = i)
    ⟨rfl, fun _ h => by omega⟩
    (fun k hk idx t ⟨hidx, hdone⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs4_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      refine ⟨⟨ht_base, hk⟩, ?_⟩
      unfold initPermStep
      have hfit_k : Fits w k := hw.of_le (by ssg_omega)
      framed_triple
      refine ⟨rfl, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;> update_simp
      exact hdone i hi')
    (fun _ t ⟨_, hdone⟩ _ => ⟨List.Perm.refl _, fun i hi => by
      have hi' := hdone i hi
      simpa [p, List.getElem?_eq_getElem (show i < (List.range inst.game.r).length by
        simpa using hi)] using hi'⟩)

/-- Functional and `O(n + m)` cost specification for `initRandAndRevCSR`. -/
theorem initRandAndRevCSR_spec {inst : SSGInstance} {w : ℕ} {s₀ : Memory.State}
    (hbase : ssgBaseSafe w (pInst inst) s₀) (hin : InputIntact inst s₀)
    (hzero : ∀ a, inEnd (pInst inst) ≤ a → a < memEnd (pInst inst) → s₀.mem a = 0) :
    InitRandSafe w (pInst inst) s₀ ∧
      Memory.FramedTriple w s₀ (initRandAndRevCSR (pInst inst))
        (8 * inst.game.n + 7 * inst.game.m + inst.game.r)
        (Set.Ico (inEnd (pInst inst)) (rankBase (pInst inst)))
        fun _ t =>
          InputIntact inst t ∧ RandListIntact inst t ∧ RevCSRIntact inst t ∧
            PermIntact inst (List.range inst.game.r) t := by
  set p := pInst inst
  have hfr := hbase.2.2.2.2
  have hL1 := collectRandLoop_spec hbase hin
  obtain ⟨_, s1, _, hs1_st, hft1, hmod1, hpost1⟩ := hL1.2.exists_eq
  have hs1_base := ssgBaseSafe_of_modifies hbase hmod1
  have hfr1 := hs1_base.2.2.2.2
  have hs1_in := hin.of_modifies_Ico hfr hmod1 (by ssg_omega)
  have hs1_z : ∀ a, revOffBase p ≤ a → a < memEnd p → s1.mem a = 0 := fun a h1 h2 => by
    rw [mem_eq_of_modifies_Ico_ge hfr hmod1 h2 h1]
    exact hzero a (le_trans (by ssg_omega) h1) h2
  have hL2 := countInDegLoop_spec hs1_base hs1_in hs1_z
  obtain ⟨_, s2, _, hs2_st, hft2, hmod2, hs2_z0, hs2_deg⟩ := hL2.2.exists_eq
  have hs2_base := ssgBaseSafe_of_modifies hs1_base hmod2
  have hfr2 := hs2_base.2.2.2.2
  have hs2_in := hs1_in.of_modifies_Ico hfr1 hmod2 (by ssg_omega)
  have hL3 := prefixRevLoop_spec hs2_base hs2_z0 hs2_deg
  obtain ⟨_, s3, _, hs3_st, hft3, hmod3, hs3_off, hs3_cur⟩ := hL3.2.exists_eq
  have hs3_base := ssgBaseSafe_of_modifies hs2_base hmod3
  have hfr3 := hs3_base.2.2.2.2
  have hs3_in := hs2_in.of_modifies_Ico hfr2 hmod3 (by ssg_omega)
  have hL4 := scatterRevOuterLoop_spec hs3_base hs3_in hs3_off hs3_cur
  obtain ⟨_, s4, _, hs4_st, hft4, hmod4, hpost4⟩ := hL4.2.exists_eq
  have hs4_base := ssgBaseSafe_of_modifies hs3_base hmod4
  have hfr4 := hs4_base.2.2.2.2
  have hL5 := initPermLoop_spec hs4_base
  obtain ⟨_, s5, _, _, hft5, hmod5, hpost5⟩ := hL5.2.exists_eq
  refine ⟨?_, ?_⟩
  · dsimp only [InitRandSafe, p]
    rw [hs1_st, hs2_st, hs3_st, hs4_st]
    exact ⟨hbase, hL1.1, hL2.1, hL3.1, hL4.1, hL5.1⟩
  unfold initRandAndRevCSR
  framed_triple
  exact ⟨(hs3_in.of_modifies_Ico hfr3 hmod4 (by ssg_omega)).of_modifies_Ico hfr4 hmod5
      (by ssg_omega),
    (((hpost1.of_modifies_Ico hfr1 hmod2 le_rfl).of_modifies_Ico hfr2 hmod3
      le_rfl).of_modifies_Ico hfr3 hmod4 (by ssg_omega)).of_modifies_Ico hfr4 hmod5 (by ssg_omega),
    hpost4.of_modifies_Ico hfr4 hmod5 le_rfl, hpost5⟩

end Cslib.Algorithms.WordRAM.StochasticGame
