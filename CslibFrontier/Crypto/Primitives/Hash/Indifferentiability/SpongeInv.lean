/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeSim

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.SuppCases

/-!
# Sponge Indifferentiability: Structural Invariants and Good-Execution Consistency

This module defines the structural capacity-tree and partial-bijection invariant `SpongeGoodInv`,
the pending cached-block counter `spongePending`, and pointwise consistency `spongeConsistent` for
`SpongeCoupledState`, and proves that every good final state of `spongeCoupledRun` satisfies
`SpongeGoodInv` and is consistent with every forward-agreeing primitive evaluation
(`spongeCoupledRun_good_inv_and_done`).

It is imported privately by
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Sponge` alongside `SpongeSim`.

## Scope

* **Citation status (unregistered helper module):** `[BertoniDaemenPeetersVanAssche2008]` is
  cited as background from bibliographic metadata in `references.bib` only; the primary PDF was not
  inspected locally, so no internal section, theorem, or page locators or `CslibFrontierResults/`
  registrations are claimed here.

## Main definitions

* `Cslib.Crypto.SpongeGoodInv`, `Cslib.Crypto.spongePending`, `Cslib.Crypto.spongeConsistent`:
  structural invariants and consistency.

## Main results

* `Cslib.Crypto.spongeGoodInv_init`, `Cslib.Crypto.spongeCoupled_run_mono`,
  `Cslib.Crypto.spongeFwdStep_preserves_goodInv`, `Cslib.Crypto.spongeCoupledRun_good_inv_and_done`:
  invariant preservation, monotonicity, and final consistency on good coupled runs.

## References

* [G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.Sponge Cslib.RandomPermutation
open scoped ENNReal

private theorem spongeWalk_eq_some_absorb {R C : Type} [AddGroup R]
    [DecidableEq R] [DecidableEq C] {f : R × C → R × C} {T : List ((R × C) × (R × C))}
    (hf : ∀ p ∈ T, f p.1 = p.2) {st v : R × C} {bs : List R} (hw : spongeWalk T st bs = some v) :
    bs.foldl (absorbStep f) st = v := by
  induction bs generalizing st with
  | nil => exact Option.some.inj hw
  | cons b bs ih =>
    simp only [spongeWalk, Option.bind_eq_some_iff] at hw
    obtain ⟨st', hl, hrest⟩ := hw
    simp only [List.foldl_cons, absorbStep, hf _ (List.mem_of_lookup_eq_some hl)]
    exact ih hrest

/-- Structural invariant maintained on good sponge executions (`bad = false`). Tracks both domain
and range uniqueness so that `table` is always a partial bijection. -/
structure SpongeGoodInv {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ}
    (pad : M → List R) (st : SpongeCoupledState M R C k) : Prop where
  /-- Recorded table has no duplicate inputs. -/
  table_nodup_dom : st.table.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Recorded table has no duplicate outputs (partial bijection). -/
  table_nodup_rng : st.table.Pairwise (fun a b => a.2 ≠ b.2)
  /-- Per-block `F`-cache has no duplicate `(m, j)` keys. -/
  cacheF_nodup : st.cacheF.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Initial capacity `0` maps to `(0, [])`. -/
  capTree_zero : st.capTree 0 = some (0, [])
  /-- Every capacity in `capTree` is `0` or a table output capacity. -/
  capTree_dom : ∀ c, (st.capTree c).isSome →
    c = 0 ∨ ∃ p ∈ st.table, let (_, (_, outC)) := p; outC = c
  /-- Every `capTree` entry walks from `(0, 0)` in `table`. -/
  capTree_walk : ∀ c r blks, st.capTree c = some (r, blks) →
    spongeWalk st.table (0, 0) blks = some (r, c)
  /-- Every table transition from a `capTree` node extends `capTree`. -/
  capTree_step : ∀ c r blks b y, st.capTree c = some (r, blks) →
    st.table.lookup (r + b, c) = some y → st.capTree y.2 = some (y.1, blks ++ [b])
  /-- Every completed `(m, j)` sponge position matches `cacheF`. -/
  completed_eq_cache : ∀ m (j : Fin (k + 1)) v,
    spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) = some v →
    st.cacheF.lookup (m, j) = some v.1
  /-- Every cached `(m, j)` not yet completed in `table` has `m ∈ hQueries`. -/
  pending_in_hQueries : ∀ m (j : Fin (k + 1)), (st.cacheF.lookup (m, j)).isSome →
    (spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0)).isNone → m ∈ st.hQueries
  /-- Every message in `hQueries` has all `k + 1` output blocks cached in `cacheF`. -/
  hQueries_in_cache : ∀ m ∈ st.hQueries, ∀ j : Fin (k + 1), (st.cacheF.lookup (m, j)).isSome

/-- Number of cached `(m, j)` blocks whose sponge path is not yet completed in `table`. -/
@[expose] def spongePending {M R C : Type} [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C]
    {k : ℕ} (pad : M → List R) (st : SpongeCoupledState M R C k) : ℕ :=
  (st.cacheF.filter fun ((m, j), _) =>
    (spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0)).isNone).length

/-- Pointwise consistency of coupled state `st` with a deterministic primitive `eval`. -/
@[expose] def spongeConsistent {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} (pad : M → List R)
    (eval : PermQuery (R × C) → R × C) (st : SpongeCoupledState M R C k) : Prop :=
  st.bad = false ∧
  SpongeGoodInv pad st ∧
  (∀ p ∈ st.table, eval (.forward p.1) = p.2) ∧
  (∀ p ∈ st.cacheF, let ((m, j), r) := p; spongeEval (fun x => eval (.forward x)) pad k m j = r)

theorem spongeGoodInv_init {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} (pad : M → List R) (hpad : IsSpongePadding pad) :
    SpongeGoodInv pad (spongeCoupledInit (M := M) (R := R) (C := C) (k := k)) where
  table_nodup_dom := List.Pairwise.nil
  table_nodup_rng := List.Pairwise.nil
  cacheF_nodup := List.Pairwise.nil
  capTree_zero := by simp [spongeCoupledInit]
  capTree_dom c hc := by
    by_cases h : c = 0
    · exact Or.inl h
    · simp [spongeCoupledInit, h] at hc
  capTree_walk c r blks hc := by
    simp only [spongeCoupledInit] at hc
    split_ifs at hc with h
    · cases hc; subst h; rfl
  capTree_step _ _ _ _ _ _ hl := by simp [spongeCoupledInit] at hl
  completed_eq_cache m j v hw := by
    cases h : pad m with
    | nil => exact absurd h (hpad.ne_nil m)
    | cons b bs => simp [spongeCoupledInit, h, spongeWalk] at hw
  pending_in_hQueries _ _ hc _ := by simp [spongeCoupledInit] at hc
  hQueries_in_cache _ hm := by simp [spongeCoupledInit] at hm

private theorem spongeGoodInv_walk_capTree {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {blks : List R} {v : R × C} (hw : spongeWalk st.table (0, 0) blks = some v) :
    st.capTree v.2 = some (v.1, blks) := by
  induction blks using List.reverseRecOn generalizing v with
  | nil =>
    cases hw
    exact hinv.capTree_zero
  | append_singleton a b ih =>
    rw [spongeWalk_concat, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    exact hinv.capTree_step u.2 u.1 a b v (ih hu) hl

private theorem spongeFresh_capTree_none {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {c : C} (hfresh : ¬spongeTouchedCap st.table c) : st.capTree c = none := by
  cases h : st.capTree c with
  | none => rfl
  | some _ =>
    rcases hinv.capTree_dom c (by simp [h]) with rfl | ⟨q, hq, hqeq⟩
    · exact absurd (Or.inl rfl) hfresh
    · exact absurd (Or.inr ⟨q, hq, Or.inr hqeq⟩) hfresh

theorem spongeWalk_cons_fwd {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hfresh : ¬spongeTouchedCap st.table y.2)
    {blks : List R} {v : R × C} (hw : spongeWalk ((x, y) :: st.table) (0, 0) blks = some v) :
    spongeWalk st.table (0, 0) blks = some v ∨
      (∃ prevR pref, st.capTree x.2 = some (prevR, pref) ∧
        blks = pref ++ [-prevR + x.1] ∧ v = y) := by
  have hy_tree := spongeFresh_capTree_none hinv hfresh
  induction blks using List.reverseRecOn generalizing v with
  | nil => exact Or.inl hw
  | append_singleton a b ih =>
    rw [spongeWalk_concat, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    rcases ih hu with huold | ⟨prevR, pref, htx, rfl, rfl⟩
    · by_cases heq : (u.1 + b, u.2) = x
      · obtain ⟨hr, hc⟩ := Prod.mk.inj heq
        have hb : b = -u.1 + x.1 := by rw [← hr, neg_add_cancel_left]
        simp only [heq, List.lookup_cons_self, Option.some.injEq] at hl
        exact Or.inr ⟨u.1, a, hc ▸ spongeGoodInv_walk_capTree hinv huold, by rw [hb], hl.symm⟩
      · rw [List.lookup_cons_of_ne heq] at hl
        exact Or.inl (by rw [spongeWalk_concat, huold]; exact hl)
    · by_cases heq : (u.1 + b, u.2) = x
      · rw [← (Prod.mk.inj heq).2, hy_tree] at htx
        cases htx
      · rw [List.lookup_cons_of_ne heq] at hl
        exact absurd (Or.inr ⟨_, List.mem_of_lookup_eq_some hl, Or.inl rfl⟩) hfresh

theorem spongeWalk_cons_inv {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hfresh : ¬spongeTouchedCap st.table x.2) (blks : List R) :
    spongeWalk ((x, y) :: st.table) (0, 0) blks = spongeWalk st.table (0, 0) blks := by
  induction blks using List.reverseRecOn with
  | nil => rfl
  | append_singleton a b ih =>
    rw [spongeWalk_concat, spongeWalk_concat, ih]
    cases hw : spongeWalk st.table (0, 0) a with
    | none => rfl
    | some u =>
      have hne : (u.1 + b, u.2) ≠ x := fun heq => by
        have hc : u.2 = x.2 := (Prod.mk.inj heq).2
        have hct := spongeGoodInv_walk_capTree hinv hw
        rcases hinv.capTree_dom u.2 (by simp [hct]) with h0 | ⟨q, hq, hqc⟩
        · exact hfresh (Or.inl (hc.symm.trans h0))
        · exact hfresh (Or.inr ⟨q, hq, Or.inr (hqc.trans hc)⟩)
      simp only [Option.bind_some, List.lookup_cons_of_ne hne]

private theorem spongeNextCapTree_eq_some_iff {R C : Type} [AddGroup R] [DecidableEq C]
    {capTree : C → Option (R × List R)} {x y : R × C} (hy : capTree y.2 = none)
    {c : C} {r : R} {blks : List R} :
    (match capTree x.2 with
      | some (prevR, pref) => spongeUpdateCapTree capTree y (pref ++ [-prevR + x.1])
      | none => capTree) c = some (r, blks) ↔
      capTree c = some (r, blks) ∨
        (c = y.2 ∧ r = y.1 ∧ ∃ prevR pref, capTree x.2 = some (prevR, pref) ∧
          blks = pref ++ [-prevR + x.1]) := by
  cases hct : capTree x.2 with
  | none => simp
  | some pair =>
    rcases pair with ⟨prevR, pref⟩
    simp only [spongeUpdateCapTree, hy]
    by_cases hcy : c = y.2 <;> simp [hcy, Function.update_of_ne, hy, eq_comm]

private theorem spongeGoodInv_cons_fwd {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    (cf' : List ((M × Fin (k + 1)) × R)) (b' : Bool)
    (hcf_nodup : cf'.Pairwise (fun a b => a.1 ≠ b.1))
    (hcf_old : ∀ mj v, st.cacheF.lookup mj = some v → cf'.lookup mj = some v)
    (hcf_match : ∀ prevR pref m (j : Fin (k + 1)), st.capTree x.2 = some (prevR, pref) →
      spongeDecodePos k padInv (pref ++ [-prevR + x.1]) = some (m, j) →
      cf'.lookup (m, j) = some y.1)
    (hcf_new : ∀ m (j : Fin (k + 1)), (cf'.lookup (m, j)).isSome →
      (st.cacheF.lookup (m, j)).isSome ∨
        ∃ prevR pref, st.capTree x.2 = some (prevR, pref) ∧
          pad m ++ List.replicate j.val 0 = pref ++ [-prevR + x.1]) :
    SpongeGoodInv pad
      { st with
        cacheF := cf'
        table := (x, y) :: st.table
        capTree := match st.capTree x.2 with
          | some (prevR, pref) => spongeUpdateCapTree st.capTree y (pref ++ [-prevR + x.1])
          | none => st.capTree
        bad := b' } := by
  have hy_tree := spongeFresh_capTree_none hinv hfresh
  have hupd := @spongeNextCapTree_eq_some_iff R C _ _ st.capTree x y hy_tree
  refine {
    table_nodup_dom := List.pairwise_cons.mpr
      ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hx q hq), hinv.table_nodup_dom⟩
    table_nodup_rng := List.pairwise_cons.mpr
      ⟨fun q hq heq => hfresh (Or.inr ⟨q, hq, Or.inr (congrArg Prod.snd heq).symm⟩),
        hinv.table_nodup_rng⟩
    cacheF_nodup := hcf_nodup
    capTree_zero := hupd.mpr (Or.inl hinv.capTree_zero)
    capTree_dom := fun c hc => by
      obtain ⟨⟨r, blks⟩, h⟩ := Option.isSome_iff_exists.mp hc
      rcases hupd.mp h with h0 | ⟨rfl, _⟩
      · exact (hinv.capTree_dom c (by simp [h0])).imp id fun ⟨q, hq, hq'⟩ =>
          ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
      · exact Or.inr ⟨(x, y), List.mem_cons_self, rfl⟩
    capTree_walk := fun c r blks htr => by
      rcases hupd.mp htr with h0 | ⟨rfl, rfl, prevR, pref, hct, rfl⟩
      · exact spongeWalk_cons_preserve hx (hinv.capTree_walk c r blks h0)
      · rw [spongeWalk_concat, spongeWalk_cons_preserve hx (hinv.capTree_walk x.2 prevR pref hct)]
        simp [add_neg_cancel_left]
    capTree_step := fun c r blks b w htr hl => by
      have htr0 : st.capTree c = some (r, blks) := by
        rcases hupd.mp htr with h0 | ⟨rfl, rfl, prevR, pref, hct, rfl⟩
        · exact h0
        · by_cases heq : (y.1 + b, y.2) = x
          · rw [← (Prod.mk.inj heq).2, hy_tree] at hct
            cases hct
          · rw [List.lookup_cons_of_ne heq] at hl
            exact absurd (Or.inr ⟨_, List.mem_of_lookup_eq_some hl, Or.inl rfl⟩) hfresh
      by_cases heq : (r + b, c) = x
      · obtain ⟨hr, hc⟩ := Prod.mk.inj heq
        have hb : b = -r + x.1 := by rw [← hr, neg_add_cancel_left]
        simp only [heq, List.lookup_cons_self, Option.some.injEq] at hl
        subst hl
        exact hupd.mpr (Or.inr ⟨rfl, rfl, r, blks, hc ▸ htr0, by rw [hb]⟩)
      · rw [List.lookup_cons_of_ne heq] at hl
        exact hupd.mpr (Or.inl (hinv.capTree_step c r blks b w htr0 hl))
    completed_eq_cache := fun m j v hw => by
      rcases spongeWalk_cons_fwd hinv hfresh hw with hold | ⟨prevR, pref, htx, hblks, rfl⟩
      · exact hcf_old (m, j) v.1 (hinv.completed_eq_cache m j v hold)
      · exact hcf_match prevR pref m j htx
          ((spongeDecodePos_eq_some_iff hpad hpadInv k _ m j).mpr hblks.symm)
    pending_in_hQueries := fun m j hlu hnone => by
      rcases hcf_new m j hlu with hold_cf | ⟨prevR, pref, htx, hblks⟩
      · have hold_none : (spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0)).isNone := by
          cases hw : spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) with
          | none => rfl
          | some v => simp [spongeWalk_cons_preserve hx hw] at hnone
        exact hinv.pending_in_hQueries m j hold_cf hold_none
      · have hdone : spongeWalk ((x, y) :: st.table) (0, 0) (pad m ++ List.replicate j.val 0) =
            some y := by
          rw [hblks, spongeWalk_concat,
            spongeWalk_cons_preserve hx (hinv.capTree_walk x.2 prevR pref htx)]
          simp [add_neg_cancel_left]
        simp [hdone] at hnone
    hQueries_in_cache := fun m hm j => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hinv.hQueries_in_cache m hm j)
      simp [hcf_old (m, j) v hv]
  }

private theorem spongeGoodInv_cons_inv {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hy : invLookup st.table y = none) (hfresh : ¬spongeTouchedCap st.table x.2)
    (b' : Bool) :
    SpongeGoodInv pad { st with table := (x, y) :: st.table, bad := b' } := by
  have hx : st.table.lookup x = none :=
    List.lookup_eq_none_of_forall_ne fun q hq heq =>
      hfresh (Or.inr ⟨q, hq, Or.inl (congrArg Prod.snd heq)⟩)
  have hwalk := spongeWalk_cons_inv hinv (y := y) hfresh
  exact {
    table_nodup_dom := List.pairwise_cons.mpr
      ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hx q hq), hinv.table_nodup_dom⟩
    table_nodup_rng := List.pairwise_cons.mpr
      ⟨fun q hq => (invLookup_eq_none_iff.mp hy q hq).symm, hinv.table_nodup_rng⟩
    cacheF_nodup := hinv.cacheF_nodup, capTree_zero := hinv.capTree_zero
    capTree_dom := fun c hc => (hinv.capTree_dom c hc).imp id fun ⟨q, hq, h⟩ =>
      ⟨q, List.mem_cons_of_mem _ hq, h⟩
    capTree_walk := fun c r blks htr => (hwalk blks).trans (hinv.capTree_walk c r blks htr)
    capTree_step := fun c r blks b w htr hl => by
      have hne : (r + b, c) ≠ x := fun heq => by
        have hc : c = x.2 := (Prod.mk.inj heq).2
        rcases hinv.capTree_dom c (Option.isSome_iff_exists.mpr ⟨_, htr⟩) with h0 | ⟨q, hq, hqc⟩
        · exact hfresh (Or.inl (hc.symm.trans h0))
        · exact hfresh (Or.inr ⟨q, hq, Or.inr (hqc.trans hc)⟩)
      rw [List.lookup_cons_of_ne hne] at hl
      exact hinv.capTree_step c r blks b w htr hl
    completed_eq_cache := fun m j v hw => hinv.completed_eq_cache m j v (by rwa [hwalk] at hw)
    pending_in_hQueries := fun m j hc hn => hinv.pending_in_hQueries m j hc (by rwa [hwalk] at hn)
    hQueries_in_cache := hinv.hQueries_in_cache
  }

private theorem spongeInsertMissing_nodup {M R : Type} [DecidableEq M] {k : ℕ}
    (m : M) (d : Fin (k + 1) → R) {c : List ((M × Fin (k + 1)) × R)}
    (hnd : c.Pairwise (fun a b => a.1 ≠ b.1)) :
    (spongeInsertMissing m d c).Pairwise (fun a b => a.1 ≠ b.1) := by
  have hfold : ∀ (js : List (Fin (k + 1))) (acc : List ((M × Fin (k + 1)) × R)),
      acc.Pairwise (fun a b => a.1 ≠ b.1) →
        (js.foldl (fun a j => match a.lookup (m, j) with
          | some _ => a | none => ((m, j), d j) :: a) acc).Pairwise (fun a b => a.1 ≠ b.1) := by
    intro js
    induction js with
    | nil => intro _ h; exact h
    | cons j₀ js ih =>
      intro acc hacc
      rw [List.foldl_cons]
      apply ih
      cases hlu : acc.lookup (m, j₀) with
      | some _ => exact hacc
      | none =>
        exact List.pairwise_cons.mpr
          ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hlu q hq), hacc⟩
  exact hfold (List.finRange (k + 1)) c hnd

private theorem spongePhase1_preserves_goodInv_H {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M} (m : M)
    (st : SpongeCoupledState M R C k) (hinv : SpongeGoodInv pad st)
    (d : Fin (k + 1) → R) (st' : SpongeCoupledState M R C k)
    (hmem : (d, st') ∈ (spongePhase1Handler k padInv (.inr (.inl m)) st).support) :
    SpongeGoodInv pad st' := by
  supp_cases hmem [spongePhase1Handler] with ⟨d', hd', rfl, rfl⟩
  have hagree : ∀ j r, st.cacheF.lookup (m, j) = some r → d' j = r := fun j r hl => by
    simpa [hl] using (Probability.PMF.mem_support_pi_iff _ _).mp hd' j
  obtain ⟨hall, hother, _, _⟩ := spongeInsertMissing_lookup m d' st.cacheF hagree
  exact { hinv with
    cacheF_nodup := spongeInsertMissing_nodup m d' hinv.cacheF_nodup
    completed_eq_cache := fun m' j v hw => by
      dsimp only [spongeStepH] at hw ⊢
      have hold := hinv.completed_eq_cache m' j v hw
      by_cases hmm : m' = m
      · rw [hmm, hall j, hagree j v.1 (hmm ▸ hold)]
      · rw [hother m' j hmm, hold]
    pending_in_hQueries := fun m' j hlu hn => by
      dsimp only [spongeStepH] at hlu hn ⊢
      by_cases hmm : m' = m
      · exact hmm ▸ List.mem_cons_self
      · rw [hother m' j hmm] at hlu
        exact List.mem_cons_of_mem _ (hinv.pending_in_hQueries m' j hlu hn)
    hQueries_in_cache := fun m' hm' j => by
      dsimp only [spongeStepH] at hm' ⊢
      by_cases hmm : m' = m
      · simp [hmm, hall j]
      · rw [hother m' j hmm]
        exact hinv.hQueries_in_cache m' ((List.mem_cons.mp hm').resolve_left hmm) j }

theorem spongeFwdStep_preserves_goodInv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (x : R × C) (st : SpongeCoupledState M R C k) (hs : st.bad = false)
    (hinv : SpongeGoodInv pad st) (y : R × C) (st' : SpongeCoupledState M R C k)
    (hmem : (y, st') ∈ (spongeCoupledFwdStep k padInv x st).support) (hs' : st'.bad = false) :
    SpongeGoodInv pad st' := by
  have hfr_of : (st.bad || spongeTouchedCapBool st.table y.2) = false →
      ¬spongeTouchedCap st.table y.2 := fun hb => by
    rw [← spongeTouchedCapBool_eq_true_iff]
    simp only [hs, Bool.false_or] at hb
    simp [hb]
  rcases spongeFwdStep_support_cases hmem with
    ⟨_, rfl⟩ | ⟨hl, hnl, rfl⟩ | ⟨hl, prevR, pref, m, j, hct, hdec, hc, rfl⟩ |
    ⟨hl, prevR, pref, m, j, hct, hdec, hc, rfl⟩
  · exact hinv
  · exact spongeGoodInv_cons_fwd hpad hpadInv hinv hl (hfr_of hs') st.cacheF _ hinv.cacheF_nodup
      (fun _ _ h => h) (fun pR pr _ _ h1 h2 => by cases (hnl pR pr h1).symm.trans h2)
      (fun _ _ h => Or.inl h)
  · exact spongeGoodInv_cons_fwd hpad hpadInv hinv hl (hfr_of hs') st.cacheF _ hinv.cacheF_nodup
      (fun _ _ h => h)
      (fun _ _ _ _ h1 h2 => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hct.symm.trans h1))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hdec.symm.trans h2))
        exact hc)
      (fun _ _ h => Or.inl h)
  · exact spongeGoodInv_cons_fwd hpad hpadInv hinv hl (hfr_of hs') (((m, j), y.1) :: st.cacheF) _
      (List.pairwise_cons.mpr
        ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hc q hq), hinv.cacheF_nodup⟩)
      (fun mj' _ hlu => by
        have hne : mj' ≠ (m, j) := fun heq => by cases hc.symm.trans (heq ▸ hlu)
        rw [List.lookup_cons_of_ne hne, hlu])
      (fun _ _ _ _ h1 h2 => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hct.symm.trans h1))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hdec.symm.trans h2))
        simp)
      (fun m' j' hlu => by
        by_cases hmj : (m', j') = (m, j)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmj
          exact Or.inr ⟨prevR, pref, hct,
            ((spongeDecodePos_eq_some_iff hpad hpadInv k _ m' j').mp hdec).symm⟩
        · rw [List.lookup_cons_of_ne hmj] at hlu
          exact Or.inl hlu)

private theorem spongePhase1_step_mono {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (q : ℕ ⊕ (M ⊕ PermQuery (R × C)))
    (st : SpongeCoupledState M R C k)
    (a : probOracleSpec (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) q)
    (st' : SpongeCoupledState M R C k)
    (hp : (a, st') ∈ (spongePhase1Handler k padInv q st).support) :
    (st.bad = true → st'.bad = true) ∧
      (∀ e ∈ st.table, e ∈ st'.table) ∧ (∀ e ∈ st.cacheF, e ∈ st'.cacheF) := by
  rcases q with n | (m | (x | y))
  · supp_cases hp [spongePhase1Handler, StateT.lift]
    exact ⟨id, fun _ h => h, fun _ h => h⟩
  · supp_cases hp [spongePhase1Handler] with ⟨d, hd, rfl, rfl⟩
    have hagree : ∀ j r, st.cacheF.lookup (m, j) = some r → d j = r := fun j r hl => by
      simpa [hl] using (Probability.PMF.mem_support_pi_iff _ _).mp hd j
    exact ⟨id, fun _ h => h, (spongeInsertMissing_lookup m d st.cacheF hagree).2.2.1⟩
  · have hg := spongeFwdStep_grow k padInv x st (a, st') hp
    exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2.2.1⟩
  · unfold spongePhase1Handler at hp
    cases hi : invLookup st.table y <;> simp only [hi] at hp
    · supp_cases hp
      exact ⟨fun h => by simp [spongeStepInv, h], fun _ h => List.mem_cons_of_mem _ h,
        fun _ h => h⟩
    · supp_cases hp
      exact ⟨id, fun _ h => h, fun _ h => h⟩

theorem spongeCoupled_run_mono {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (s0 st' : SpongeCoupledState M R C k) (b : Bool)
    (hmem : (b, st') ∈ (spongeCoupledFrom pad k padInv D s0).support) :
    (s0.bad = true → st'.bad = true) ∧
      (∀ e ∈ s0.table, e ∈ st'.table) ∧ (∀ e ∈ s0.cacheF, e ∈ st'.cacheF) :=
  indiffCoupledFrom_mono (spongePhase1Handler k padInv)
    (fun s => (spongePhase2All pad k padInv s.hQueries).run s)
    (·.bad) (·.table) (·.cacheF)
    (spongePhase1_step_mono k padInv)
    (fun s x hx =>
      let hm := spongePhase2All_mono pad k padInv s.hQueries s x hx
      ⟨hm.1, hm.2.1, hm.2.2.1⟩)
    D s0 st' b hmem

theorem spongePhase1_preserves_goodInv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (q : ℕ ⊕ (M ⊕ PermQuery (R × C))) (st : SpongeCoupledState M R C k) (hs : st.bad = false)
    (hinv : SpongeGoodInv pad st)
    (a : probOracleSpec (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) q)
    (st' : SpongeCoupledState M R C k)
    (hmem : (a, st') ∈ (spongePhase1Handler k padInv q st).support) (hs' : st'.bad = false) :
    SpongeGoodInv pad st' := by
  rcases q with n | (m | (x | y))
  · supp_cases hmem [spongePhase1Handler, StateT.lift]
    exact hinv
  · exact spongePhase1_preserves_goodInv_H m st hinv a st' hmem
  · exact spongeFwdStep_preserves_goodInv hpad hpadInv x st hs hinv a st' hmem hs'
  · unfold spongePhase1Handler at hmem
    cases hi : invLookup st.table y <;> simp only [hi] at hmem
    · supp_cases hmem
      rename_i xr xc
      have hfr : ¬spongeTouchedCap st.table xc := by
        rw [← spongeTouchedCapBool_eq_true_iff]
        simp only [spongeStepInv, hs, Bool.false_or] at hs'
        simp [hs']
      exact spongeGoodInv_cons_inv hinv hi hfr _
    · supp_cases hmem
      exact hinv

theorem spongePhase2Blocks_preserves_goodInv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    {pref suf : List R} {cur : R × C} {st : SpongeCoupledState M R C k}
    (hs : st.bad = false) (hinv : SpongeGoodInv pad st)
    (hpref : spongeWalk st.table (0, 0) pref = some cur)
    {x : (R × C) × SpongeCoupledState M R C k}
    (hx : x ∈ ((spongePhase2Blocks k padInv cur suf).run st).support) (hxbad : x.2.bad = false) :
    SpongeGoodInv pad x.2 ∧
      ∀ p, p <+: pref ++ suf → (spongeWalk x.2.table (0, 0) p).isSome := by
  induction suf generalizing pref cur st with
  | nil =>
    supp_cases hx [spongePhase2Blocks, StateT.run_pure]
    refine ⟨hinv, fun p hp => ?_⟩
    obtain ⟨t, ht⟩ := hp
    rw [List.append_nil] at ht
    rw [← ht, spongeWalk_append] at hpref
    cases hw : spongeWalk st.table (0, 0) p <;> simp [hw] at hpref ⊢
  | cons b bs ih =>
    supp_cases hx [spongePhase2Blocks, StateT.run_bind] with ⟨y, hy1, hy2⟩
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
      Bool.noConfusion (((spongePhase2Blocks_grow k padInv y.1 bs y.2 x hy2).2.1 hb).symm.trans
        hxbad)
    have hyinv := spongeFwdStep_preserves_goodInv hpad hpadInv (cur.1 + b, cur.2) st hs hinv
      y.1 y.2 hy1 hybad
    have hgrow := spongeFwdStep_grow k padInv (cur.1 + b, cur.2) st y hy1
    have hywalk : spongeWalk y.2.table (0, 0) (pref ++ [b]) = some y.1 := by
      rw [spongeWalk_concat, spongeWalk_mono_of_sub hgrow.2.2.1 hyinv.table_nodup_dom hpref]
      exact (List.lookup_eq_some_iff_mem
        (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hyinv.table_nodup_dom))).mpr
        hgrow.2.2.2.1
    obtain ⟨hxinv, hxpre⟩ := ih hybad hyinv hywalk hy2
    exact ⟨hxinv, fun p hp => hxpre p (by simpa [List.append_assoc] using hp)⟩

private theorem spongePhase2All_preserves_goodInv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (ms : List M) (st : SpongeCoupledState M R C k) (hs : st.bad = false)
    (hinv : SpongeGoodInv pad st) {x : Unit × SpongeCoupledState M R C k}
    (hx : x ∈ ((spongePhase2All pad k padInv ms).run st).support) (hxbad : x.2.bad = false) :
    SpongeGoodInv pad x.2 ∧
      ∀ m ∈ ms, ∀ j : Fin (k + 1),
        (spongeWalk x.2.table (0, 0) (pad m ++ List.replicate j.val 0)).isSome := by
  induction ms generalizing st with
  | nil =>
    supp_cases hx [spongePhase2All, StateT.run_pure]
    exact ⟨hinv, fun _ hm => absurd hm List.not_mem_nil⟩
  | cons m ms ih =>
    supp_cases hx [spongePhase2All, StateT.run_bind] with ⟨y, hy1, hy2⟩
    have hmon := spongePhase2All_mono pad k padInv ms y.2 x hy2
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
      Bool.noConfusion ((hmon.1 hb).symm.trans hxbad)
    obtain ⟨hyinv, hypre⟩ := spongePhase2Blocks_preserves_goodInv hpad hpadInv
      (pref := []) (suf := pad m ++ List.replicate k 0) hs hinv rfl hy1 hybad
    obtain ⟨hxinv, hxms⟩ := ih y.2 hybad hyinv hy2
    refine ⟨hxinv, fun m' hm' j => (List.mem_cons.mp hm').elim (fun h => ?_) (hxms m' · j)⟩
    subst h
    have hpre : pad m' ++ List.replicate j.val 0 <+: [] ++ (pad m' ++ List.replicate k 0) :=
      ⟨List.replicate (k - j.val) 0, by
        rw [List.nil_append, List.append_assoc, ← List.replicate_add,
          Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hypre _ hpre)
    simp [spongeWalk_mono_of_sub hmon.2.1 hxinv.table_nodup_dom hv]

/-- Every good final state of `spongeCoupledRun` satisfies `SpongeGoodInv` (so its table is a
partial bijection) and is consistent with every `eval` agreeing with its recorded table on forward
queries. -/
theorem spongeCoupledRun_good_inv_and_done {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    {b : Bool} {st : SpongeCoupledState M R C k}
    (hmem : (b, st) ∈ (spongeCoupledRun pad k padInv D).support) (hbad : st.bad = false) :
    SpongeGoodInv pad st ∧
      ∀ eval : PermQuery (R × C) → R × C,
        (∀ p ∈ st.table, eval (.forward p.1) = p.2) → spongeConsistent pad eval st := by
  obtain ⟨st₁, _, h2, hb1, hinv1⟩ := indiffCoupledFrom_good_phase1
    (spongePhase1Handler k padInv) (fun s => (spongePhase2All pad k padInv s.hQueries).run s)
    (·.bad) (SpongeGoodInv pad)
    (fun q s a s' hp => (spongePhase1_step_mono k padInv q s a s' hp).1)
    (fun s x hx => (spongePhase2All_mono pad k padInv s.hQueries s x hx).1)
    (fun q s a s' hp hsb hinv hs' =>
      spongePhase1_preserves_goodInv hpad hpadInv q s hsb hinv a s' hp hs')
    D (spongeGoodInv_init pad hpad) hmem hbad
  have hmon2 := spongePhase2All_mono pad k padInv st₁.hQueries st₁ ((), st) h2
  obtain ⟨hinv2, hdone⟩ := spongePhase2All_preserves_goodInv hpad hpadInv st₁.hQueries st₁
    hb1 hinv1 h2 hbad
  refine ⟨hinv2, fun eval heval => ⟨hbad, hinv2, heval, fun ⟨⟨m, j⟩, r⟩ hp => ?_⟩⟩
  have hlu := (List.lookup_eq_some_iff_mem
    (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hinv2.cacheF_nodup))).mpr hp
  cases hw : spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) with
  | some v =>
    have hv1 : v.1 = r := Option.some.inj ((hinv2.completed_eq_cache m j v hw).symm.trans hlu)
    have h0 : (0 : R × C) = (0, 0) := rfl
    dsimp only
    rw [spongeEval_eq_absorb_fst, absorb, h0, spongeWalk_eq_some_absorb heval hw, hv1]
  | none =>
    have hdone_m := hdone m (hmon2.2.2.2 ▸ hinv2.pending_in_hQueries m j (by simp [hlu])
      (by simp [hw])) j
    simp [hw] at hdone_m

end Cslib.Crypto
