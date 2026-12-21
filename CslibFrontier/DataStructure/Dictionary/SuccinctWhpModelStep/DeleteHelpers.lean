/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelStep.Invariants
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelStep.MapRel
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Tactic.UpdateSimp

/-!
# Shared Deletion, Relocation, and Pre-Tick Stage Helpers for `SuccinctWhpModelStep`

This internal helper module (imported privately by `DeleteLast` and `DeleteReloc`, so none of its
declarations enter the public export closure of `SuccinctWhpModelStep`) factors the shared
combinators for `fastDelete`:
* `SliceMapRel` and `BufMapRel` last-slot deletion, swap-with-last relocation, and conditional
  `ValidWhpSlice` deletion;
* slice-projection lemmas for `fastDeleteRemove` and `fastDeleteMoveLast` at live, Overmars,
  rebuild, and off-bucket slice indices;
* `deleteOrig`, the `FastDeleteFrame` transition bundle (with constructors `of_last` and `of_reloc`
  plus `stage2_unchanged`), and shared post-delete invariant assembly
  (`fastDelete_afterDel_of_slices`) covering `CoreFastInv`, off-bucket `OvermarsBucketInv`,
  `PreOvermarsBucketInv`, and `ValidEpochStagePreTick`.
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp.ModelStepAux

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.Tactic
open Finset
open scoped BigOperators

private theorem keyHashes_of_quotient_match {c U n_max loc : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {u : Fin U}
    (hq : fs.quotArr (fs.physSlot n_max
      (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val) loc) =
        keyQuotient (bWhp n_max) u.val) :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    fs.rKeyAt c U n_max θ b loc = fpReducedKey c U n_max θ.fp u ∧
      ∀ salt, fs.fpAt c U n_max θ salt b loc = fpOfSalt c U n_max θ.fp salt u := by
  have hkey : fs.keyValAt c U n_max θ.bkt
      (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val) loc = u.val := by
    rw [FastState.keyValAt, hq]
    exact feistelReconstruct_feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
  exact ⟨by simp [FastState.rKeyAt, hkey, u.isLt],
    fun salt => by simp [FastState.fpAt, fpOfSalt, hkey, u.isLt]⟩

/-- Coordinate in `fs` whose item occupies `(b', l)` after deleting `(b, loc_del)` and (when
`loc_del < loc_last`) relocating `(b, loc_last)` into `(b, loc_del)`. When `loc_del = loc_last`,
every active coordinate satisfies `l < loc_last` on bucket `b`, so this equals `l` identically. -/
abbrev deleteOrig (b loc_del loc_last b' l : ℕ) : ℕ :=
  if b' = b ∧ l = loc_del then loc_last else l

private theorem deleteOrig_lt {cnt : ℕ → ℕ} {b loc_del loc_last b' l : ℕ}
    (hcnt : cnt b = loc_last + 1)
    (hl : l < Function.update cnt b loc_last b') :
    deleteOrig b loc_del loc_last b' l < cnt b' := by
  simp only [deleteOrig, Function.update_apply] at hl ⊢
  split_ifs at hl ⊢ <;> grind

private theorem deleteOrig_ne_del {b loc_del loc_last l : ℕ}
    (hl : l < loc_last) :
    deleteOrig b loc_del loc_last b l ≠ loc_del := by
  simp only [deleteOrig, true_and]
  split_ifs <;> omega

private theorem deleteOrig_inj {cnt : ℕ → ℕ} {b loc_del loc_last b' l₁ l₂ : ℕ}
    (h₁ : l₁ < Function.update cnt b loc_last b')
    (h₂ : l₂ < Function.update cnt b loc_last b')
    (heq : deleteOrig b loc_del loc_last b' l₁ = deleteOrig b loc_del loc_last b' l₂) :
    l₁ = l₂ := by
  simp only [deleteOrig, Function.update_apply] at h₁ h₂ heq
  split_ifs at h₁ h₂ heq <;> omega

private theorem deleteOrig_bwd {cnt : ℕ → ℕ} {b loc_del loc_last b' loc : ℕ}
    (hcnt : cnt b = loc_last + 1) (hld_lt : loc_del < loc_last + 1)
    (hloc : loc < cnt b') (hne : ¬(b' = b ∧ loc = loc_del)) :
    ∃ loc' < Function.update cnt b loc_last b', deleteOrig b loc_del loc_last b' loc' = loc := by
  refine ⟨if b' = b ∧ loc = loc_last then loc_del else loc, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> grind
  · simp only [deleteOrig]
    split_ifs <;> grind

private theorem sliceMapRel_of_some_iff {f : ℕ → ℕ} {P : ℕ → Prop} {X : ℕ} {m : ℕ → Option ℕ}
    (hsome : ∀ fp loc, m fp = some loc ↔ loc < X ∧ P loc ∧ f loc = fp) :
    SliceMapRel f P X m :=
  ⟨fun fp => (Option.eq_none_iff_forall_ne_some).trans <|
    ⟨fun h loc hlt hp heq => h loc ((hsome fp loc).mpr ⟨hlt, hp, heq⟩),
     fun h loc hs => let ⟨hlt, hp, heq⟩ := (hsome fp loc).mp hs; h loc hlt hp heq⟩, hsome⟩

theorem sliceMapRel_delete_last {f : ℕ → ℕ} {P : ℕ → Prop} {X : ℕ} {m : ℕ → Option ℕ}
    (hrel : SliceMapRel f P (X + 1) m) (hp : P X) :
    SliceMapRel f P X (Function.update m (f X) none) :=
  sliceMapRel_of_some_iff fun fp loc => by
    by_cases hfp : fp = f X
    · subst hfp
      simp only [Function.update_self, reduceCtorEq, false_iff]
      exact fun ⟨hlt, hpl, heq⟩ =>
        Nat.ne_of_lt hlt (hrel.inj (Nat.lt_succ_of_lt hlt) (Nat.lt_succ_self X) hpl hp heq)
    · rw [Function.update_of_ne hfp, hrel.2]
      exact ⟨fun ⟨hlt, hpl, heq⟩ => ⟨by grind, hpl, heq⟩,
        fun ⟨hlt, hpl, heq⟩ => ⟨Nat.lt_succ_of_lt hlt, hpl, heq⟩⟩

theorem sliceMapRel_skip_last {f : ℕ → ℕ} {P : ℕ → Prop} {X : ℕ} {m : ℕ → Option ℕ}
    (hrel : SliceMapRel f P (X + 1) m) (hnp : ¬P X) :
    SliceMapRel f P X m :=
  sliceMapRel_of_some_iff fun fp loc => by
    rw [hrel.2]
    exact ⟨fun ⟨hlt, hpl, heq⟩ => ⟨by grind, hpl, heq⟩,
      fun ⟨hlt, hpl, heq⟩ => ⟨Nat.lt_succ_of_lt hlt, hpl, heq⟩⟩

/-- Relocating `loc_last` into `loc_del < cur ≤ loc_last` across a prefix `0 .. cur - 1`, assuming
no collision between `f loc_last` and any remaining active item `< cur \ {loc_del}`. -/
theorem sliceMapRel_relocate_prefix {f f' : ℕ → ℕ} {P P' : ℕ → Prop} [DecidablePred P]
    {loc_del cur loc_last : ℕ} {m0 : ℕ → Option ℕ}
    (hrel : SliceMapRel f P cur m0)
    (hlt_cur : loc_del < cur)
    (hno_coll : P loc_last → ∀ l < cur, l ≠ loc_del → P l → f l ≠ f loc_last)
    (hf_pres : ∀ loc < cur, loc ≠ loc_del → f' loc = f loc)
    (hf_del : f' loc_del = f loc_last)
    (hP_pres : ∀ loc < cur, loc ≠ loc_del → (P' loc ↔ P loc))
    (hP_del : P' loc_del ↔ P loc_last) :
    let m1 := if P loc_del then Function.update m0 (f loc_del) none else m0
    SliceMapRel f' P' cur
      (if P loc_last then Function.update m1 (f loc_last) (some loc_del) else m1) := by
  intro m1
  refine sliceMapRel_of_some_iff fun fp loc => ?_
  by_cases h1 : P loc_last ∧ fp = f loc_last
  · rw [ite_eq_left h1.1, h1.2, Function.update_self, Option.some.injEq, eq_comm]
    exact ⟨fun h => h ▸ ⟨hlt_cur, hP_del.mpr h1.1, hf_del⟩, fun ⟨hlt_c, hp', hf'⟩ =>
      by_contra fun hne => hno_coll h1.1 loc hlt_c hne ((hP_pres loc hlt_c hne).mp hp')
        ((hf_pres loc hlt_c hne).symm.trans hf')⟩
  · rw [UpdateSimp.ite_update_of_ne _ _ _ _ fun hp he => h1 ⟨hp, he⟩]
    dsimp only [m1]
    by_cases h2 : P loc_del ∧ fp = f loc_del
    · simp only [ite_eq_left h2.1, h2.2, Function.update_self, reduceCtorEq, false_iff]
      rintro ⟨hlt_c, hp', hf'⟩
      by_cases hld : loc = loc_del
      · exact h1 ⟨hP_del.mp (hld ▸ hp'), h2.2.trans (hf'.symm.trans (hld ▸ hf_del))⟩
      · exact hld (hrel.inj hlt_c hlt_cur ((hP_pres loc hlt_c hld).mp hp') h2.1
          ((hf_pres loc hlt_c hld).symm.trans hf'))
    · rw [UpdateSimp.ite_update_of_ne _ _ _ _ fun hp he => h2 ⟨hp, he⟩, hrel.2]
      refine ⟨fun ⟨hlt_c, hpl, hfl⟩ => ?_, fun ⟨hlt_c, hp', hf'⟩ => ?_⟩
      · have hne : loc ≠ loc_del := fun h => h2 ⟨h ▸ hpl, (h ▸ hfl).symm⟩
        exact ⟨hlt_c, (hP_pres loc hlt_c hne).mpr hpl, (hf_pres loc hlt_c hne).trans hfl⟩
      · have hne : loc ≠ loc_del := fun h => h1 ⟨hP_del.mp (h ▸ hp'), hf'.symm.trans (h ▸ hf_del)⟩
        exact ⟨hlt_c, (hP_pres loc hlt_c hne).mp hp', (hf_pres loc hlt_c hne).symm.trans hf'⟩

/-- Relocating `loc_last` into `loc_del < loc_last` across a full slice `0 .. loc_last`
(`loc_last + 1 → loc_last`). -/
theorem sliceMapRel_relocate_full {f f' : ℕ → ℕ} {P P' : ℕ → Prop} [DecidablePred P]
    {loc_del loc_last : ℕ} {m0 : ℕ → Option ℕ}
    (hrel : SliceMapRel f P (loc_last + 1) m0)
    (hlt_del : loc_del < loc_last)
    (hf_pres : ∀ loc < loc_last, loc ≠ loc_del → f' loc = f loc)
    (hf_del : f' loc_del = f loc_last)
    (hP_pres : ∀ loc < loc_last, loc ≠ loc_del → (P' loc ↔ P loc))
    (hP_del : P' loc_del ↔ P loc_last) :
    let m1 := if P loc_del then Function.update m0 (f loc_del) none else m0
    (P loc_last → (m1 (f loc_last)).isSome = true) ∧
    SliceMapRel f' P' loc_last
      (if P loc_last then Function.update m1 (f loc_last) (some loc_del) else m1) := by
  intro m1
  have hno_coll : P loc_last → ∀ l < loc_last, l ≠ loc_del → P l → f l ≠ f loc_last :=
    fun hpl l hl _ hpl_l heq =>
      Nat.ne_of_lt hl (hrel.inj (Nat.lt_succ_of_lt hl) (Nat.lt_succ_self _) hpl_l hpl heq)
  refine ⟨fun hpl => by
    have h : m1 (f loc_last) = some loc_last :=
      (UpdateSimp.ite_update_of_ne _ _ _ _ fun hpd heq => Nat.ne_of_gt hlt_del
        (hrel.inj (Nat.lt_succ_self _) (by omega) hpl hpd heq)).trans
        ((hrel.2 (f loc_last) loc_last).mpr ⟨Nat.lt_succ_self _, hpl, rfl⟩)
    simp only [h, Option.isSome_some], ?_⟩
  by_cases hpl : P loc_last
  · have h := sliceMapRel_relocate_prefix (sliceMapRel_delete_last hrel hpl) hlt_del hno_coll
      hf_pres hf_del hP_pres hP_del
    have hm_eq : Function.update (if P loc_del then
          Function.update (Function.update m0 (f loc_last) none) (f loc_del) none
        else Function.update m0 (f loc_last) none) (f loc_last) (some loc_del) =
        Function.update m1 (f loc_last) (some loc_del) := by
      funext fp
      dsimp only [m1]
      split_ifs <;> simp only [Function.update_apply] <;> split_ifs <;> rfl
    simpa only [hpl, ↓reduceIte, hm_eq] using h
  · exact sliceMapRel_relocate_prefix (sliceMapRel_skip_last hrel hpl) hlt_del hno_coll
      hf_pres hf_del hP_pres hP_del

/-- Conditional deletion of a single fingerprint from a valid WHP B+-tree slice. -/
theorem validWhpSlice_delete_if {c n_max ins fp : ℕ} {sl : BTreeSlice} {m : ℕ → Option ℕ}
    {P : Prop} [Decidable P]
    (hv : ValidWhpSlice n_max ins sl m) (hth : whpThreshold c ≤ n_max)
    (hins : ins ≤ 8 * (slabScale n_max) ^ 12) (hfp : fp < 2 ^ fpBitsWhp n_max) :
    ValidWhpSlice n_max ins
      (if P then btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) sl fp
       else sl)
      (if P then Function.update m fp none else m) := by
  split_ifs
  · exact hv.delete_spec hth hins hfp
  · exact hv

/-- Unified `BufMapRel` transport across deleting `(b₀, loc_del)` and (when `loc_del < loc_last`)
relocating `(b₀, loc_last)` into `(b₀, loc_del)`. -/
private theorem bufMapRel_relocate_last {M tag b₀ loc_del loc_last : ℕ} {bktCnt : ℕ → ℕ}
    {locSt locSt' rKeyOf rKeyOf' : ℕ → ℕ → ℕ} {m0 : ℕ → Option (ℕ × ℕ)}
    (hrel : BufMapRel M tag bktCnt locSt rKeyOf m0)
    (hb₀ : b₀ < M) (hcnt₀ : bktCnt b₀ = loc_last + 1) (hld_le : loc_del ≤ loc_last)
    (hst : ∀ b < M, ∀ loc < (Function.update bktCnt b₀ loc_last) b,
      locSt' b loc = locSt b (deleteOrig b₀ loc_del loc_last b loc))
    (hrk : ∀ b < M, ∀ loc < (Function.update bktCnt b₀ loc_last) b,
      rKeyOf' b loc = rKeyOf b (deleteOrig b₀ loc_del loc_last b loc)) :
    let m1 := if locSt b₀ loc_del = tag then Function.update m0 (rKeyOf b₀ loc_del) none else m0
    (loc_del < loc_last → locSt b₀ loc_last = tag →
      m1 (rKeyOf b₀ loc_last) = some (b₀, loc_last)) ∧
    BufMapRel M tag (Function.update bktCnt b₀ loc_last) locSt' rKeyOf'
      (if loc_del < loc_last ∧ locSt b₀ loc_last = tag then
        Function.update m1 (rKeyOf b₀ loc_last) (some (b₀, loc_del))
      else m1) := by
  intro m1
  have hm_del (h : locSt b₀ loc_del = tag) := (hrel.2 _ b₀ loc_del).mpr ⟨hb₀, by omega, h, rfl⟩
  have hm_last (h : locSt b₀ loc_last = tag) := (hrel.2 _ b₀ loc_last).mpr ⟨hb₀, by omega, h, rfl⟩
  refine ⟨fun hlt htl => by
      simp only [m1]
      split_ifs <;> grind,
    BufMapRel.of_some_iff fun rk b loc => ?_⟩
  have hrhs : (b < M ∧ loc < Function.update bktCnt b₀ loc_last b ∧
      locSt' b loc = tag ∧ rKeyOf' b loc = rk) ↔
      b < M ∧ loc < Function.update bktCnt b₀ loc_last b ∧
        m0 rk = some (b, deleteOrig b₀ loc_del loc_last b loc) :=
    ⟨fun ⟨hb, hl, hs, hr⟩ => ⟨hb, hl, (hrel.2 _ _ _).mpr
       ⟨hb, deleteOrig_lt hcnt₀ hl, hst b hb loc hl ▸ hs, hrk b hb loc hl ▸ hr⟩⟩,
     fun ⟨hb, hl, hm⟩ => let ⟨_, _, hs, hr⟩ := (hrel.2 _ _ _).mp hm
       ⟨hb, hl, (hst b hb loc hl).trans hs, (hrk b hb loc hl).trans hr⟩⟩
  rw [hrhs]
  have hmp (b' l') := (hrel.2 rk b' l').mp
  by_cases h1 : (loc_del < loc_last ∧ locSt b₀ loc_last = tag) ∧ rk = rKeyOf b₀ loc_last
  · simp only [ite_eq_left h1.1, h1.2, Function.update_self, Function.update_apply, deleteOrig]
    grind
  · rw [UpdateSimp.ite_update_of_ne _ _ _ _ fun hp he => h1 ⟨hp, he⟩]
    by_cases h2 : locSt b₀ loc_del = tag ∧ rk = rKeyOf b₀ loc_del
    · simp only [m1, ite_eq_left h2.1, h2.2, Function.update_self, Function.update_apply,
        deleteOrig]
      grind
    · rw [show m1 rk = m0 rk from UpdateSimp.ite_update_of_ne _ _ _ _ fun hp he => h2 ⟨hp, he⟩]
      simp only [Function.update_apply, deleteOrig]; grind

private theorem buf_del_at_ep {c n_max st rKey ep : ℕ} (buf : ℕ → BufTrie)
    (hep : ep = 0 ∨ ep = 1) :
    (if st = 2 then
        Function.update buf 0 (bufDelete (cTabWhp c) (bCharWhp n_max) (buf 0) rKey)
      else if st = 3 then
        Function.update buf 1 (bufDelete (cTabWhp c) (bCharWhp n_max) (buf 1) rKey)
      else buf) ep =
      if st = 2 + ep then bufDelete (cTabWhp c) (bCharWhp n_max) (buf ep) rKey else buf ep := by
  rcases hep with rfl | rfl <;> split_ifs <;> simp_all

private theorem buf_ins_at_ep {c n_max st rKey b loc ep : ℕ} (buf : ℕ → BufTrie)
    (hep : ep = 0 ∨ ep = 1) :
    (if st = 2 then
        Function.update buf 0 (bufInsert (cTabWhp c) (bCharWhp n_max) (buf 0) rKey b loc)
      else if st = 3 then
        Function.update buf 1 (bufInsert (cTabWhp c) (bCharWhp n_max) (buf 1) rKey b loc)
      else buf) ep =
      if st = 2 + ep then bufInsert (cTabWhp c) (bCharWhp n_max) (buf ep) rKey b loc
      else buf ep := by
  rcases hep with rfl | rfl <;> split_ifs <;> simp_all

/-! ### Slice-projection API for `fastDeleteRemove` and `fastDeleteMoveLast` -/

private theorem fastDeleteMoveSlices_fst_of_ne {n_max b loc_del loc_last fp idx : ℕ}
    {fs : FastState} (h : idx ≠ fs.overmarsSliceIdx b) :
    (fastDeleteMoveSlices n_max b loc_del loc_last fp fs).1 idx =
      fastDeleteMoveLiveSlice n_max b loc_del loc_last fp fs idx := by
  dsimp only [fastDeleteMoveSlices]
  split_ifs <;> first | rfl | exact Function.update_of_ne h _ _

private theorem fastDeleteMoveRebuild_slices_of_ne {n_max b loc_del loc_last tag fp idx : ℕ}
    {fs : FastState} {rebActive : Bool} {slices : ℕ → BTreeSlice} (h : idx ≠ fs.rebSliceIdx b) :
    (fastDeleteMoveRebuild n_max b loc_del loc_last tag fp fs rebActive slices).slices idx =
      slices idx := by
  dsimp only [fastDeleteMoveRebuild]
  split_ifs
  · exact Function.update_of_ne h _ _
  · cases btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      (slices (fs.rebSliceIdx b)) fp <;> exact Function.update_of_ne h _ _
  · rfl
  · rfl

private theorem sliceIdx_disjoint_of_roles {fs : FastState} {b : ℕ}
    (hroles : fs.liveRole b < 3 ∧ fs.overmarsRole b < 3 ∧ fs.liveRole b ≠ fs.overmarsRole b) :
    fs.liveSliceIdx b ≠ fs.overmarsSliceIdx b ∧
    fs.liveSliceIdx b ≠ fs.rebSliceIdx b ∧
    fs.overmarsSliceIdx b ≠ fs.rebSliceIdx b := by
  dsimp only [FastState.liveSliceIdx, FastState.overmarsSliceIdx, FastState.rebSliceIdx,
    FastState.rebRole]
  omega

private theorem sliceIdx_ne_of_ne_bucket {fs : FastState} {b b' r : ℕ}
    (hroles : fs.liveRole b < 3 ∧ fs.overmarsRole b < 3 ∧ fs.liveRole b ≠ fs.overmarsRole b)
    (hbb : b' ≠ b) (hr : r < 3) :
    3 * b' + r ≠ fs.liveSliceIdx b ∧
    3 * b' + r ≠ fs.overmarsSliceIdx b ∧
    3 * b' + r ≠ fs.rebSliceIdx b := by
  dsimp only [FastState.liveSliceIdx, FastState.overmarsSliceIdx, FastState.rebSliceIdx,
    FastState.rebRole]
  omega

/-- Live, Overmars, and Stage-2 rebuild slice projections of `fastDeleteRemove` on bucket `b`,
with `fpOfSalt` rewritten to `fs.fpAt` via `hq_del`. -/
theorem fastDeleteRemove_slices {c U n_max b loc_del : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {u : Fin U}
    (hb_eq : feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b)
    (hq_del : fs.quotArr (fs.physSlot n_max b loc_del) = keyQuotient (bWhp n_max) u.val)
    (hroles : fs.liveRole b < 3 ∧ fs.overmarsRole b < 3 ∧ fs.liveRole b ≠ fs.overmarsRole b) :
    let fs1 := fastDeleteRemove c U n_max θ fs u b loc_del
    fs1.slices (fs.liveSliceIdx b) =
      (if inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc_del) = true then
        btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (fs.slices (fs.liveSliceIdx b)) (fs.fpAt c U n_max θ (fs.bktSalt b) b loc_del)
      else fs.slices (fs.liveSliceIdx b)) ∧
    fs1.slices (fs.overmarsSliceIdx b) =
      (if fs.overmarsActive b = 1 ∧ loc_del < fs.overmarsCursor b ∧
          inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc_del) = true then
        btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (fs.slices (fs.overmarsSliceIdx b)) (fs.fpAt c U n_max θ (fs.bktSalt b) b loc_del)
      else fs.slices (fs.overmarsSliceIdx b)) ∧
    fs1.slices (fs.rebSliceIdx b) =
      (if decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
            fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
            fs.rebCollision = 0) &&
          decide (loc_del < fs.rebScanCursor ∧
            (fs.locState b loc_del = 1 ∨ fs.locState b loc_del = 2 + fs.oldEp)) then
        btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (fs.slices (fs.rebSliceIdx b)) (fs.fpAt c U n_max θ fs.rebCandSalt b loc_del)
      else fs.slices (fs.rebSliceIdx b)) := by
  intro fs1
  have hfp := (hb_eq ▸ keyHashes_of_quotient_match (θ := θ) (hb_eq.symm ▸ hq_del)).2
  obtain ⟨hl_om, hl_r, hom_r⟩ := sliceIdx_disjoint_of_roles hroles
  dsimp only [fs1, fastDeleteRemove, fastDeleteRebuildSlice, fastDeleteOvermarsSlice,
    fastDeleteLiveSlice]
  update_simp
  exact ⟨by rw [hfp], by rw [hfp], by rw [hfp]⟩

private theorem fastDeleteRemove_slices_other {c U n_max b loc_del b' r : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {u : Fin U}
    (hroles : fs.liveRole b < 3 ∧ fs.overmarsRole b < 3 ∧ fs.liveRole b ≠ fs.overmarsRole b)
    (hbb : b' ≠ b) (hr : r < 3) :
    (fastDeleteRemove c U n_max θ fs u b loc_del).slices (3 * b' + r) = fs.slices (3 * b' + r) := by
  obtain ⟨h1, h2, h3⟩ := sliceIdx_ne_of_ne_bucket hroles hbb hr
  dsimp only [fastDeleteRemove, fastDeleteRebuildSlice, fastDeleteOvermarsSlice,
    fastDeleteLiveSlice]
  update_simp

/-- `fastDeleteMoveLiveSlice` leaves bucket `b`'s Overmars slice unchanged. -/
theorem fastDeleteMoveLiveSlice_overmars {n_max b loc_del loc_last fp : ℕ} {fs1 : FastState}
    (hroles : fs1.liveRole b < 3 ∧ fs1.overmarsRole b < 3 ∧ fs1.liveRole b ≠ fs1.overmarsRole b) :
    fastDeleteMoveLiveSlice n_max b loc_del loc_last fp fs1 (fs1.overmarsSliceIdx b) =
      fs1.slices (fs1.overmarsSliceIdx b) :=
  UpdateSimp.ite_update_of_ne _ _ _ _ fun _ => (sliceIdx_disjoint_of_roles hroles).1.symm

/-- Live, Overmars, and Stage-2 rebuild slice projections of `fastDeleteMoveLast` on bucket `b`. -/
theorem fastDeleteMoveLast_slices {c U n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs1 : FastState} {rebActiveB : Bool}
    (hroles : fs1.liveRole b < 3 ∧ fs1.overmarsRole b < 3 ∧ fs1.liveRole b ≠ fs1.overmarsRole b) :
    let fs2 := fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB fs1
    let fp_live := fs1.fpAt c U n_max θ (fs1.bktSalt b) b loc_last
    fs2.slices (fs1.liveSliceIdx b) =
      (if inLiveTree fs1.rebStage fs1.oldEp (fs1.rebDoneFlag b) (fs1.locState b loc_last) = true
       then btreeUpdate (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
         (fs1.slices (fs1.liveSliceIdx b)) fp_live loc_del
       else fs1.slices (fs1.liveSliceIdx b)) ∧
    fs2.slices (fs1.overmarsSliceIdx b) =
      (fastDeleteMoveSlices n_max b loc_del loc_last fp_live fs1).1 (fs1.overmarsSliceIdx b) ∧
    (fastDeleteMoveSlices n_max b loc_del loc_last fp_live fs1).1 (fs1.rebSliceIdx b) =
      fs1.slices (fs1.rebSliceIdx b) := by
  obtain ⟨hl_om, hl_r, hom_r⟩ := sliceIdx_disjoint_of_roles hroles
  refine ⟨?_, fastDeleteMoveRebuild_slices_of_ne hom_r, ?_⟩
  · dsimp only [fastDeleteMoveLast]
    rw [fastDeleteMoveRebuild_slices_of_ne hl_r, fastDeleteMoveSlices_fst_of_ne hl_om]
    exact UpdateSimp.ite_update_then_of_eq _ _ _ _ _ fun _ => rfl
  · rw [fastDeleteMoveSlices_fst_of_ne hom_r.symm]
    exact UpdateSimp.ite_update_of_ne _ _ _ _ fun _ => hl_r.symm

private theorem fastDeleteMoveLast_slices_other {c U n_max b loc_del loc_last b' r : ℕ}
    {θ : SeedWhp c U n_max} {fs1 : FastState} {rebActiveB : Bool}
    (hroles : fs1.liveRole b < 3 ∧ fs1.overmarsRole b < 3 ∧ fs1.liveRole b ≠ fs1.overmarsRole b)
    (hbb : b' ≠ b) (hr : r < 3) :
    (fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB fs1).slices (3 * b' + r) =
      fs1.slices (3 * b' + r) := by
  obtain ⟨h1, h2, h3⟩ := sliceIdx_ne_of_ne_bucket hroles hbb hr
  dsimp only [fastDeleteMoveLast]
  rw [fastDeleteMoveRebuild_slices_of_ne h3, fastDeleteMoveSlices_fst_of_ne h2]
  exact UpdateSimp.ite_update_of_ne _ _ _ _ fun _ => h1

private theorem fastDeleteMoveLast_overmarsInsCount_of_ne {c U n_max b loc_del loc_last b' : ℕ}
    {θ : SeedWhp c U n_max} {fs1 : FastState} {rebActiveB : Bool} (hbb : b' ≠ b) :
    (fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB fs1).overmarsInsCount b' =
      fs1.overmarsInsCount b' := by
  dsimp only [fastDeleteMoveLast, fastDeleteMoveSlices]
  split_ifs <;> first | rfl | exact Function.update_of_ne hbb _ _

/-! ### `FastDeleteFrame`: structural frame shared by terminal and swap-last deletion -/

/-- Structural transition frame shared by terminal deletion (`fastDeleteShrink ∘ fastDeleteRemove`)
and swap-last relocation (`fastDeleteShrink ∘ fastDeleteMoveLast ∘ fastDeleteRemove`), bundling
the preserved metadata fields, backyard-pool release, global `(quotArr, valArr)` bounds, inactive
`locState` zeros, `deleteOrig` item transport, off-bucket slice/Overmars preservation, and
epoch-buffer updates. -/
structure FastDeleteFrame (c U V n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs fs' : FastState) (u : Fin U) (b loc_del loc_last : ℕ) : Prop where
  curEp : fs'.curEp = fs.curEp := by rfl
  epochClock : fs'.epochClock = fs.epochClock := by rfl
  rebStage : fs'.rebStage = fs.rebStage := by rfl
  rebCollision : fs'.rebCollision = fs.rebCollision := by rfl
  bktCount : fs'.bktCount = Function.update fs.bktCount b loc_last := by rfl
  backPtr : fs'.backPtr = fs.backPtr := by rfl
  poolOwner : fs'.poolOwner = fs.poolOwner := by rfl
  poolFreeTop : fs'.poolFreeTop =
    if capFrontWhp n_max ≤ loc_last then fs.poolFreeTop + 1 else fs.poolFreeTop
  poolFreeStack : fs'.poolFreeStack =
    if capFrontWhp n_max ≤ loc_last then
      Function.update fs.poolFreeStack fs.poolFreeTop
        (fs.backPtr b (loc_last - capFrontWhp n_max))
    else fs.poolFreeStack
  liveRole : fs'.liveRole = fs.liveRole := by rfl
  overmarsRole : fs'.overmarsRole = fs.overmarsRole := by rfl
  bktSalt : fs'.bktSalt = fs.bktSalt := by rfl
  liveInsCount : fs'.liveInsCount = fs.liveInsCount := by rfl
  overmarsActive : fs'.overmarsActive = fs.overmarsActive := by rfl
  overmarsCursor : fs'.overmarsCursor = fs.overmarsCursor := by rfl
  stageCursor : fs'.stageCursor = fs.stageCursor := by rfl
  dirtyCount : fs'.dirtyCount = fs.dirtyCount := by rfl
  dirtyBuckets : fs'.dirtyBuckets = fs.dirtyBuckets := by rfl
  dirtyIdx : fs'.dirtyIdx = fs.dirtyIdx := by rfl
  rebQueued : fs'.rebQueued = fs.rebQueued := by rfl
  rebDoneFlag : fs'.rebDoneFlag = fs.rebDoneFlag := by rfl
  qv_global : ∀ p, fs'.quotArr p < 2 ^ quotBitsWhp U n_max ∧ fs'.valArr p < max V 1
  locState_inactive : ∀ b' loc, ¬(b' < numBucketsWhp n_max ∧ loc < fs'.bktCount b') →
    fs'.locState b' loc = 0
  orig : ∀ b' < numBucketsWhp n_max, ∀ l < fs'.bktCount b',
    let o := deleteOrig b loc_del loc_last b' l
    fs'.locState b' l = fs.locState b' o ∧
    fs'.quotArr (fs.physSlot n_max b' l) = fs.quotArr (fs.physSlot n_max b' o) ∧
    fs'.valArr (fs.physSlot n_max b' l) = fs.valArr (fs.physSlot n_max b' o)
  slices_other : ∀ b' < numBucketsWhp n_max, b' ≠ b → ∀ r < 3,
    fs'.slices (3 * b' + r) = fs.slices (3 * b' + r)
  overmarsInsCount_other : ∀ b' < numBucketsWhp n_max, b' ≠ b →
    fs'.overmarsInsCount b' = fs.overmarsInsCount b'
  buf_ep : ∀ {ep : ℕ}, ep = 0 ∨ ep = 1 →
    fs'.buf ep =
      let tr1 :=
        if fs.locState b loc_del = 2 + ep then
          bufDelete (cTabWhp c) (bCharWhp n_max) (fs.buf ep) (fpReducedKey c U n_max θ.fp u)
        else fs.buf ep
      if loc_del < loc_last then
        if fs.locState b loc_last = 2 + ep then
          bufInsert (cTabWhp c) (bCharWhp n_max) tr1
            (fs.rKeyAt c U n_max θ b loc_last) b loc_del
        else tr1
      else tr1

theorem FastDeleteFrame.bktCount_self {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last) :
    fs'.bktCount b = loc_last :=
  hf.bktCount ▸ Function.update_self _ _ _

private theorem FastDeleteFrame.bktCount_le {c U V n_max b loc_del loc_last b' : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hcnt : fs.bktCount b = loc_last + 1) :
    fs'.bktCount b' ≤ fs.bktCount b' := by
  rw [hf.bktCount, Function.update_apply]
  split_ifs <;> grind

private theorem FastDeleteFrame.physSlot_eq {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last) :
    fs'.physSlot n_max = fs.physSlot n_max :=
  funext fun _ => funext fun _ => by simp only [FastState.physSlot, hf.backPtr]

private theorem FastDeleteFrame.oldEp {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last) :
    fs'.oldEp = fs.oldEp :=
  congrArg (1 - ·) hf.curEp

private theorem FastDeleteFrame.orig_lt {c U V n_max b loc_del loc_last b' l : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hcnt : fs.bktCount b = loc_last + 1) (hl : l < fs'.bktCount b') :
    deleteOrig b loc_del loc_last b' l < fs.bktCount b' :=
  deleteOrig_lt hcnt (hf.bktCount ▸ hl)

private theorem FastDeleteFrame.orig_inj {c U V n_max b loc_del loc_last b' l₁ l₂ : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (h₁ : l₁ < fs'.bktCount b') (h₂ : l₂ < fs'.bktCount b')
    (heq : deleteOrig b loc_del loc_last b' l₁ = deleteOrig b loc_del loc_last b' l₂) :
    l₁ = l₂ :=
  deleteOrig_inj (hf.bktCount ▸ h₁) (hf.bktCount ▸ h₂) heq

private theorem FastDeleteFrame.keyValAt_orig {c U V n_max b loc_del loc_last b' l : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hb' : b' < numBucketsWhp n_max) (hl : l < fs'.bktCount b') :
    fs'.keyValAt c U n_max θ.bkt b' l =
      fs.keyValAt c U n_max θ.bkt b' (deleteOrig b loc_del loc_last b' l) := by
  dsimp only [FastState.keyValAt, FastState.physSlot]
  rw [hf.backPtr]
  exact congrArg _ (hf.orig b' hb' l hl).2.1

private theorem FastDeleteFrame.rKeyAt_orig {c U V n_max b loc_del loc_last b' l : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hb' : b' < numBucketsWhp n_max) (hl : l < fs'.bktCount b') :
    fs'.rKeyAt c U n_max θ b' l =
      fs.rKeyAt c U n_max θ b' (deleteOrig b loc_del loc_last b' l) := by
  dsimp only [FastState.rKeyAt]
  rw [hf.keyValAt_orig hb' hl]

/-- Unmoved coordinates retain their `locState` and salted fingerprints across a
`FastDeleteFrame`. -/
theorem FastDeleteFrame.orig_of_ne {c U V n_max b loc_del loc_last b' l : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hb' : b' < numBucketsWhp n_max) (hl : l < fs'.bktCount b')
    (hne : ¬(b' = b ∧ l = loc_del)) :
    fs'.locState b' l = fs.locState b' l ∧
    ∀ salt, fs'.fpAt c U n_max θ salt b' l = fs.fpAt c U n_max θ salt b' l := by
  have ho : deleteOrig b loc_del loc_last b' l = l := ite_eq_right hne
  exact ⟨(hf.orig b' hb' l hl).1.trans (congrArg _ ho), fun salt => by
    dsimp only [FastState.fpAt]; rw [hf.keyValAt_orig hb' hl, ho]⟩

/-- Prefix fingerprint and predicate transport on bucket `b` for swap-last relocation. -/
theorem FastDeleteFrame.reloc_view {c U V n_max b loc_del loc_last stop : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hb : b < numBucketsWhp n_max) (hlt : loc_del < loc_last)
    (P : ℕ → Prop) (salt : ℕ) (hstop : stop ≤ loc_last) :
    (∀ l < stop, l ≠ loc_del → fs'.fpAt c U n_max θ salt b l = fs.fpAt c U n_max θ salt b l) ∧
    fs'.fpAt c U n_max θ salt b loc_del = fs.fpAt c U n_max θ salt b loc_last ∧
    (∀ l < stop, l ≠ loc_del → (P (fs'.locState b l) ↔ P (fs.locState b l))) ∧
    (P (fs'.locState b loc_del) ↔ P (fs.locState b loc_last)) := by
  have hstay {l : ℕ} (hl : l < stop) (hne : l ≠ loc_del) :=
    hf.orig_of_ne hb (hf.bktCount_self.symm ▸ hl.trans_le hstop) fun ⟨_, he⟩ => hne he
  have hl_del : loc_del < fs'.bktCount b := hf.bktCount_self.symm ▸ hlt
  have ho_del : deleteOrig b loc_del loc_last b loc_del = loc_last := ite_eq_left ⟨rfl, rfl⟩
  exact ⟨fun l hl hne => (hstay hl hne).2 salt,
    by dsimp only [FastState.fpAt]; rw [hf.keyValAt_orig hb hl_del, ho_del],
    fun l hl hne => Eq.to_iff (congrArg P (hstay hl hne).1),
    Eq.to_iff (congrArg P ((hf.orig b hb loc_del hl_del).1.trans (congrArg _ ho_del)))⟩

/-- Off-bucket rebuild slice is preserved across a `FastDeleteFrame`. -/
theorem FastDeleteFrame.slices_reb_of_ne {c U V n_max b loc_del loc_last bc : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hroles_bc : fs.liveRole bc < 3 ∧ fs.overmarsRole bc < 3 ∧
      fs.liveRole bc ≠ fs.overmarsRole bc)
    (hbc : bc < numBucketsWhp n_max) (hbb : bc ≠ b) :
    fs'.slices (fs'.rebSliceIdx bc) = fs.slices (fs.rebSliceIdx bc) := by
  dsimp only [FastState.rebSliceIdx, FastState.rebRole]
  rw [hf.liveRole, hf.overmarsRole]
  exact hf.slices_other bc hbc hbb _ (by omega)

/-- Shared Stage-2 rebuild preservation when the active rebuild bucket's candidate slice and
counters are unchanged (covering both all buckets in terminal deletion and `bc ≠ b` in swap-last
relocation). -/
theorem FastDeleteFrame.stage2_unchanged {c U V n_max b loc_del loc_last bc : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hf : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hcnt : fs.bktCount b = loc_last + 1) (hbc : bc < numBucketsWhp n_max)
    (hsalt : fs'.rebCandSalt = fs.rebCandSalt)
    (hcur : fs'.rebScanCursor = fs.rebScanCursor)
    (hins : fs'.rebInsCount = fs.rebInsCount)
    (hsl : fs'.slices (fs'.rebSliceIdx bc) = fs.slices (fs.rebSliceIdx bc))
    (hskip : bc = b → ¬(loc_del < fs.rebScanCursor))
    (hreb : ((fs.rebScanCursor = 0 ∧ fs.rebInsCount = 0) ∨
      (16 ≤ fs.rebScanCursor ∧ fs.rebScanCursor < fs.bktCount bc ∧
        16 * fs.rebInsCount + 16 ≤ 17 * fs.rebScanCursor)) ∧
      ∃ rm0, ValidWhpSlice n_max fs.rebInsCount (fs.slices (fs.rebSliceIdx bc)) rm0 ∧
        SliceMapRel (fs.fpAt c U n_max θ fs.rebCandSalt bc)
          (fun loc => fs.locState bc loc = 1 ∨ fs.locState bc loc = 2 + fs.oldEp)
          (min (fs.bktCount bc) fs.rebScanCursor) rm0) :
    ((fs'.rebScanCursor = 0 ∧ fs'.rebInsCount = 0) ∨
     (16 ≤ fs'.rebScanCursor ∧ fs'.rebScanCursor ≤ fs'.bktCount bc ∧
      16 * fs'.rebInsCount ≤ 17 * fs'.rebScanCursor)) ∧
    ∃ rebMap,
      ValidWhpSlice n_max fs'.rebInsCount (fs'.slices (fs'.rebSliceIdx bc)) rebMap ∧
      SliceMapRel (fs'.fpAt c U n_max θ fs'.rebCandSalt bc)
        (fun loc => fs'.locState bc loc = 1 ∨ fs'.locState bc loc = 2 + fs.oldEp)
        (min (fs'.bktCount bc) fs'.rebScanCursor) rebMap := by
  obtain ⟨hcur_r, rm0, hvr0, hrr0⟩ := hreb
  have hcur_le : fs.rebScanCursor ≤ fs'.bktCount bc := by
    rw [hf.bktCount, Function.update_apply]
    split_ifs <;> rcases hcur_r with ⟨_, _⟩ | ⟨_, _, _⟩ <;> grind
  rw [hsalt, hcur, hins, hsl, Nat.min_eq_right hcur_le]
  rw [Nat.min_eq_right (hcur_le.trans (hf.bktCount_le hcnt))] at hrr0
  have hst {l : ℕ} (hl : l < fs.rebScanCursor) :=
    hf.orig_of_ne hbc (hl.trans_le hcur_le) fun ⟨h1, h2⟩ => hskip h1 (h2 ▸ hl)
  exact ⟨hcur_r.imp id fun ⟨h16, _, hle⟩ => ⟨h16, hcur_le, by omega⟩, rm0, hvr0,
    hrr0.congr (fun l hl => (hst hl).2 _) fun l hl => by rw [(hst hl).1]⟩

private theorem fastDeleteShrink_pool {n_max b loc_last : ℕ} {fs : FastState} :
    (fastDeleteShrink n_max b loc_last fs).poolFreeTop =
      (if capFrontWhp n_max ≤ loc_last then fs.poolFreeTop + 1 else fs.poolFreeTop) ∧
    (fastDeleteShrink n_max b loc_last fs).poolFreeStack =
      (if capFrontWhp n_max ≤ loc_last then
        Function.update fs.poolFreeStack fs.poolFreeTop
          (fs.backPtr b (loc_last - capFrontWhp n_max))
      else fs.poolFreeStack) := by
  dsimp only [fastDeleteShrink]
  split_ifs <;> exact ⟨rfl, rfl⟩

private theorem fastDeleteShrink_locState_props {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs fs_pre : FastState} {dict : State U}
    (hv : ValidFastState c U V n_max θ fs dict) (hb : b < numBucketsWhp n_max)
    (hcnt : fs.bktCount b = loc_last + 1) (hld_le : loc_del ≤ loc_last)
    (hbc : fs_pre.bktCount = fs.bktCount)
    (hloc_pre : ∀ b' l, ¬(b' = b ∧ l = loc_last) →
      fs_pre.locState b' l = fs.locState b' (deleteOrig b loc_del loc_last b' l)) :
    let fsA := fastDeleteShrink n_max b loc_last fs_pre
    (∀ b' loc, ¬(b' < numBucketsWhp n_max ∧ loc < fsA.bktCount b') → fsA.locState b' loc = 0) ∧
    (∀ b' < numBucketsWhp n_max, ∀ l < fsA.bktCount b',
      fsA.locState b' l = fs.locState b' (deleteOrig b loc_del loc_last b' l)) := by
  intro fsA
  have hls (b' l : ℕ) : fsA.locState b' l =
      if b' = b ∧ l = loc_last then 0 else fs.locState b' (deleteOrig b loc_del loc_last b' l) := by
    dsimp only [fsA, fastDeleteShrink]
    rcases eq_or_ne b' b with rfl | hbb
    · simp only [Function.update_self, Function.update_apply, true_and]
      split_ifs <;> first | rfl | exact hloc_pre _ _ (by grind)
    · simpa only [Function.update_of_ne hbb, hbb, false_and, ↓reduceIte] using
        hloc_pre b' l (by grind)
  refine ⟨fun b' loc hna => ?_, fun b' _ l hl => ?_⟩
  · simp only [fsA, fastDeleteShrink, hbc, Function.update_apply] at hna
    rw [hls]
    split_ifs with hbl
    · rfl
    · have hnd : ¬(b' = b ∧ loc = loc_del) := by split_ifs at hna <;> grind
      simp only [deleteOrig, hnd, ↓reduceIte]
      exact hv.locState_inactive b' loc (by split_ifs at hna <;> grind)
  · simp only [fsA, fastDeleteShrink, hbc, Function.update_apply] at hl
    exact (hls b' l).trans (ite_eq_right (by split_ifs at hl <;> omega))

/-- `FastDeleteFrame` constructor for terminal deletion (`loc_del = loc_last`). -/
theorem FastDeleteFrame.of_last {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U}
    (hv : ValidFastState c U V n_max θ fs dict) (u : Fin U) (hb : b < numBucketsWhp n_max)
    (hcnt : fs.bktCount b = loc_last + 1) (heq_ll : loc_del = loc_last) :
    FastDeleteFrame c U V n_max θ fs
      (fastDeleteShrink n_max b loc_last (fastDeleteRemove c U n_max θ fs u b loc_del))
      u b loc_del loc_last := by
  let fs1 := fastDeleteRemove c U n_max θ fs u b loc_del
  obtain ⟨hinact, horig_ls⟩ := fastDeleteShrink_locState_props (fs_pre := fs1) hv hb hcnt
    (le_of_eq heq_ll) rfl fun _ _ h => congrArg _ (ite_eq_right (heq_ll ▸ h)).symm
  have ho_id {b' l : ℕ} (hl : l < Function.update fs.bktCount b loc_last b') :
      deleteOrig b loc_del loc_last b' l = l := by
    simp only [deleteOrig, Function.update_apply] at hl ⊢
    split_ifs at hl ⊢ <;> omega
  exact
    { poolFreeTop := fastDeleteShrink_pool (fs := fs1).1
      poolFreeStack := fastDeleteShrink_pool (fs := fs1).2
      qv_global := hv.qv_global
      locState_inactive := hinact
      orig := fun b' hb' l hl =>
        ⟨horig_ls b' hb' l hl, by rw [ho_id hl]; rfl, by rw [ho_id hl]; rfl⟩
      slices_other := fun _ _ hbb _ hr => fastDeleteRemove_slices_other (hv.roles_valid b hb) hbb hr
      overmarsInsCount_other := fun _ _ _ => rfl
      buf_ep := fun hep => by
        rw [ite_eq_right (by omega : ¬(loc_del < loc_last))]
        exact buf_del_at_ep fs.buf hep }

/-- `FastDeleteFrame` constructor for interior deletion with swap-last relocation
(`loc_del < loc_last`). -/
theorem FastDeleteFrame.of_reloc {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U}
    (hv : ValidFastState c U V n_max θ fs dict) (u : Fin U) (rebActiveB : Bool)
    (hb : b < numBucketsWhp n_max)
    (hcnt : fs.bktCount b = loc_last + 1) (hlt_ll : loc_del < loc_last) :
    FastDeleteFrame c U V n_max θ fs
      (fastDeleteShrink n_max b loc_last
        (fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB
          (fastDeleteRemove c U n_max θ fs u b loc_del)))
      u b loc_del loc_last := by
  let fs1 := fastDeleteRemove c U n_max θ fs u b loc_del
  let fs2 := fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB fs1
  obtain ⟨hinact, horig_ls⟩ := fastDeleteShrink_locState_props (fs_pre := fs2) hv hb hcnt hlt_ll.le
    rfl fun b' l _ => by
      change Function.update fs.locState b
        (Function.update (fs.locState b) loc_del (fs.locState b loc_last)) b' l = _
      simp only [deleteOrig, Function.update_apply]
      split_ifs <;> grind
  exact
    { poolFreeTop := fastDeleteShrink_pool (fs := fs2).1
      poolFreeStack := fastDeleteShrink_pool (fs := fs2).2
      qv_global := fun p => by
        dsimp only [fastDeleteShrink, fastDeleteMoveLast, fastDeleteRemove]
        simp only [Function.update_apply]
        split_ifs <;> exact hv.qv_global _
      locState_inactive := hinact
      orig := fun b' hb' l hl => by
        refine ⟨horig_ls b' hb' l hl, ?_⟩
        change l < Function.update fs.bktCount b loc_last b' at hl
        have hlt : l < fs.bktCount b' := by
          simp only [Function.update_apply] at hl
          split_ifs at hl <;> grind
        have hps_iff :
            fs.physSlot n_max b' l = fs.physSlot n_max b loc_del ↔ b' = b ∧ l = loc_del :=
          ⟨fun h => hv.physSlot_lt_and_inj.2 b' hb' l hlt b hb loc_del (by omega) h,
           fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
        change Function.update fs.quotArr (fs.physSlot n_max b loc_del) _ _ = _ ∧
          Function.update fs.valArr (fs.physSlot n_max b loc_del) _ _ = _
        simp only [deleteOrig, Function.update_apply, hps_iff]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      slices_other := fun _ _ hbb _ hr =>
        (fastDeleteMoveLast_slices_other (fs1 := fs1) (rebActiveB := rebActiveB)
          (hv.roles_valid b hb) hbb hr).trans
          (fastDeleteRemove_slices_other (hv.roles_valid b hb) hbb hr)
      overmarsInsCount_other := fun _ _ hbb =>
        fastDeleteMoveLast_overmarsInsCount_of_ne (fs1 := fs1) (rebActiveB := rebActiveB) hbb
      buf_ep := fun hep =>
        (buf_ins_at_ep fs1.buf hep).trans <| by
          rw [ite_eq_left hlt_ll, show fs1.buf _ = _ from buf_del_at_ep fs.buf hep]
          rfl }

/-- Releasing `loc_last` (`fs.bktCount b = loc_last + 1`) preserves all backyard-pool invariants. -/
private theorem pool_release_last {c U V n_max b loc_del loc_last : ℕ} {θ : SeedWhp c U n_max}
    {fs fs' : FastState} {dict : State U} {u : Fin U}
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hb : b < numBucketsWhp n_max) (hcnt : fs.bktCount b = loc_last + 1)
    (hframe : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last) :
    fs'.poolFreeTop ≤ poolSizeWhp n_max ∧
    (∀ b' < numBucketsWhp n_max, ∀ k < fs'.bktCount b' - capFrontWhp n_max,
      fs'.backPtr b' k < poolSizeWhp n_max ∧
      fs'.poolOwner (fs'.backPtr b' k) = b' * capBackWhp n_max + k) ∧
    (∀ j < fs'.poolFreeTop, fs'.poolFreeStack j < poolSizeWhp n_max) ∧
    (∀ b₁ < numBucketsWhp n_max, ∀ k₁ < fs'.bktCount b₁ - capFrontWhp n_max,
     ∀ b₂ < numBucketsWhp n_max, ∀ k₂ < fs'.bktCount b₂ - capFrontWhp n_max,
       fs'.backPtr b₁ k₁ = fs'.backPtr b₂ k₂ → b₁ = b₂ ∧ k₁ = k₂) ∧
    (∀ j₁ < fs'.poolFreeTop, ∀ j₂ < fs'.poolFreeTop,
      fs'.poolFreeStack j₁ = fs'.poolFreeStack j₂ → j₁ = j₂) ∧
    (∀ b' < numBucketsWhp n_max, ∀ k < fs'.bktCount b' - capFrontWhp n_max,
     ∀ j < fs'.poolFreeTop, fs'.backPtr b' k ≠ fs'.poolFreeStack j) ∧
    fs'.poolFreeTop +
      ∑ b' ∈ range (numBucketsWhp n_max), (fs'.bktCount b' - capFrontWhp n_max) =
      poolSizeWhp n_max := by
  have hsub_le {b' : ℕ} :=
    Nat.sub_le_sub_right (hframe.bktCount_le (b' := b') hcnt) (capFrontWhp n_max)
  have hcons : fs'.poolFreeTop +
      ∑ b' ∈ range (numBucketsWhp n_max), (fs'.bktCount b' - capFrontWhp n_max) =
      poolSizeWhp n_max := by
    have hpc := hc.pool_conservation
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hb), hcnt] at hpc
    rw [hframe.bktCount, Finset.sum_apply_update_of_mem (Finset.mem_range.mpr hb)
      (fun _ count => count - capFrontWhp n_max), hframe.poolFreeTop]
    split_ifs <;> omega
  have hfree : (∀ j < fs'.poolFreeTop, fs'.poolFreeStack j < poolSizeWhp n_max) ∧
      (∀ j₁ < fs'.poolFreeTop, ∀ j₂ < fs'.poolFreeTop,
        fs'.poolFreeStack j₁ = fs'.poolFreeStack j₂ → j₁ = j₂) ∧
      (∀ b' < numBucketsWhp n_max, ∀ k < fs'.bktCount b' - capFrontWhp n_max,
        ∀ j < fs'.poolFreeTop, fs'.backPtr b' k ≠ fs'.poolFreeStack j) := by
    rw [hframe.poolFreeTop, hframe.poolFreeStack, hframe.backPtr]
    split_ifs with hcf
    · refine ⟨fun j hj => ?_, fun j₁ hj₁ j₂ hj₂ heq => ?_, fun b' hb' k hk j hj => ?_⟩
      · simp only [Function.update_apply]
        split_ifs <;> first
          | exact (hc.backPtr_valid b hb _ (by omega)).1
          | exact hc.freeStack_lt j (by omega)
      · simp only [Function.update_apply] at heq
        split_ifs at heq <;> first
          | grind
          | exact hc.freeStack_inj j₁ (by omega) j₂ (by omega) heq
          | exact absurd heq (hc.back_free_disj b hb _ (by omega) _ (by omega))
          | exact absurd heq.symm (hc.back_free_disj b hb _ (by omega) _ (by omega))
      · simp only [Function.update_apply]
        split_ifs
        · intro heq
          obtain ⟨rfl, _⟩ := hc.backPtr_inj b' hb' k (hk.trans_le hsub_le) b hb _ (by omega) heq
          rw [hframe.bktCount_self] at hk
          omega
        · exact hc.back_free_disj b' hb' k (hk.trans_le hsub_le) j (by omega)
    · exact ⟨hc.freeStack_lt, hc.freeStack_inj,
        fun b' hb' k hk => hc.back_free_disj b' hb' k (hk.trans_le hsub_le)⟩
  exact ⟨by omega, fun b' hb' k hk => hframe.backPtr.symm ▸ hframe.poolOwner.symm ▸
      hc.backPtr_valid b' hb' k (hk.trans_le hsub_le), hfree.1,
    fun b₁ hb₁ k₁ hk₁ b₂ hb₂ k₂ hk₂ heq => hc.backPtr_inj b₁ hb₁ k₁ (hk₁.trans_le hsub_le)
      b₂ hb₂ k₂ (hk₂.trans_le hsub_le) (hframe.backPtr ▸ heq), hfree.2.1, hfree.2.2, hcons⟩

/-- Dictionary-map and quotient-injectivity preservation under deleting `(b, loc_del)` and
relocating `(b, loc_last)` via `deleteOrig` (which is the identity when `loc_del = loc_last`). -/
private theorem dict_map_after_delete {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {dict : State U} {u : Fin U}
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hb_eq : feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b)
    (hcnt : fs.bktCount b = loc_last + 1) (hld_lt : loc_del < loc_last + 1)
    (hq_del : fs.quotArr (fs.physSlot n_max b loc_del) = keyQuotient (bWhp n_max) u.val)
    (hframe : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last) :
    (∀ b' < numBucketsWhp n_max, ∀ l₁ < fs'.bktCount b', ∀ l₂ < fs'.bktCount b',
      fs'.quotArr (fs'.physSlot n_max b' l₁) = fs'.quotArr (fs'.physSlot n_max b' l₂) →
      l₁ = l₂) ∧
    (∀ u' : Fin U,
      let b' := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u'.val
      let q' := keyQuotient (bWhp n_max) u'.val
      ((Function.update dict u none) u' = none ↔
        ∀ loc < fs'.bktCount b', fs'.quotArr (fs'.physSlot n_max b' loc) ≠ q') ∧
      (∀ v, (Function.update dict u none) u' = some v ↔
        ∃ loc < fs'.bktCount b',
          fs'.quotArr (fs'.physSlot n_max b' loc) = q' ∧
          fs'.valArr (fs'.physSlot n_max b' loc) = v)) := by
  have hb : b < numBucketsWhp n_max := hb_eq ▸ feistelBucket_lt _ _ _
  rw [hframe.physSlot_eq]
  refine ⟨fun b' hb' l₁ hl₁ l₂ hl₂ heq => ?_, fun u' => ?_⟩
  · rw [(hframe.orig b' hb' l₁ hl₁).2.1, (hframe.orig b' hb' l₂ hl₂).2.1] at heq
    exact hframe.orig_inj hl₁ hl₂ <|
      hc.quot_inj b' hb' _ (hframe.orig_lt hcnt hl₁) _ (hframe.orig_lt hcnt hl₂) heq
  · set b' := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u'.val
    set q' := keyQuotient (bWhp n_max) u'.val
    have hb' : b' < numBucketsWhp n_max := feistelBucket_lt _ _ _
    have hsome (v : ℕ) : (Function.update dict u none) u' = some v ↔
        ∃ loc < fs'.bktCount b',
          fs'.quotArr (fs.physSlot n_max b' loc) = q' ∧
          fs'.valArr (fs.physSlot n_max b' loc) = v := by
      by_cases hu_eq : u' = u
      · subst hu_eq
        simp only [Function.update_self, hframe.bktCount, show b' = b from hb_eq, reduceCtorEq,
          false_iff, not_exists, not_and]
        exact fun loc' hloc' hq' _ =>
          let hl' : loc' < fs'.bktCount b := hframe.bktCount_self.symm ▸ hloc'
          deleteOrig_ne_del hloc' (hc.quot_inj b hb _ (hframe.orig_lt hcnt hl') loc_del
            (hcnt ▸ hld_lt) ((hframe.orig b hb loc' hl').2.1.symm.trans (hq'.trans hq_del.symm)))
      · rw [Function.update_of_ne hu_eq, (hc.dict_map u').2 v]
        refine ⟨fun ⟨loc, hloc, hqe, hve⟩ => ?_, fun ⟨loc', hloc', hqe', hve'⟩ =>
          let ⟨_, hq1, hv1⟩ := hframe.orig b' hb' loc' hloc'
          ⟨_, hframe.orig_lt hcnt hloc', hq1.symm.trans hqe', hv1.symm.trans hve'⟩⟩
        have hne : ¬(b' = b ∧ loc = loc_del) := fun ⟨hbb, hld⟩ => by
          have hqe' : fs.quotArr (fs.physSlot n_max b' loc) = q' := hqe
          exact hu_eq (Fin.ext (eq_of_feistelBucket_eq_of_keyQuotient_eq
            (hbb.trans hb_eq.symm) ((hbb ▸ hld ▸ hqe').symm.trans hq_del)))
        obtain ⟨loc', hloc', ho⟩ := deleteOrig_bwd hcnt hld_lt hloc hne
        obtain ⟨_, hq1, hv1⟩ := hframe.orig b' hb' loc' (hframe.bktCount.symm ▸ hloc')
        exact ⟨loc', hframe.bktCount.symm ▸ hloc', (ho ▸ hq1).trans hqe, (ho ▸ hv1).trans hve⟩
    exact ⟨Option.eq_none_iff_forall_ne_some.trans
      ⟨fun h loc hloc hq => h _ ((hsome _).mpr ⟨loc, hloc, hq, rfl⟩),
       fun h v hv => let ⟨loc, hloc, hq, _⟩ := (hsome v).mp hv; h loc hloc hq⟩, hsome⟩

private theorem bufEnsurePath_allocations (bChar rKey : ℕ) :
    ∀ (rem off : ℕ) (tr : BufTrie) (cur : ℕ),
      (bufEnsurePath bChar rKey rem off tr cur).1.itemAlloc = tr.itemAlloc ∧
      tr.nodeAlloc ≤ (bufEnsurePath bChar rKey rem off tr cur).1.nodeAlloc ∧
      ((bufEnsurePath bChar rKey rem off tr cur).1.nodeAlloc = tr.nodeAlloc →
        (bufEnsurePath bChar rKey rem off tr cur).1 = tr ∧
        bufWalk bChar tr.trieChild rKey rem off cur =
          some (bufEnsurePath bChar rKey rem off tr cur).2)
  | 0, _, tr, cur => ⟨rfl, le_rfl, fun _ => ⟨rfl, rfl⟩⟩
  | rem + 1, off, tr, cur => by
    dsimp only [bufEnsurePath, bufWalk]
    split_ifs with h0
    · obtain ⟨items, hle, _⟩ := bufEnsurePath_allocations bChar rKey rem (off + 1) _ tr.nodeAlloc
      exact ⟨items, Nat.le_of_succ_le hle, fun heq => (Nat.lt_irrefl _ (heq ▸ hle)).elim⟩
    · exact bufEnsurePath_allocations bChar rKey rem (off + 1) tr _

private theorem bufDelete_checkSlot_some {cTab bChar rKey id b' loc' : ℕ} {tr : BufTrie}
    (h : bufCheckSlot (bufDelete cTab bChar tr rKey) id = some (b', loc')) :
    bufCheckSlot tr id = some (b', loc') := by
  dsimp only [bufDelete] at h
  cases hw : bufWalk bChar tr.trieChild rKey cTab 0 0 with
  | none => simpa only [hw] using h
  | some leaf =>
    simp only [hw] at h
    split_ifs at h
    · exact h
    · dsimp only [bufCheckSlot] at h ⊢
      simp only [Function.update_apply] at h
      split_ifs at h ⊢ <;> grind

private theorem insert_same_bucket_checkSlot_some {cTab bChar rKey b loc_old loc_new
    id b' loc' : ℕ} {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)}
    (hv : ValidBufTrie cTab bChar tr mapFn) (hk : rKey < 2 ^ (cTab * bChar))
    (hm : mapFn rKey = some (b, loc_old))
    (hchk : bufCheckSlot (bufInsert cTab bChar tr rKey b loc_new) id = some (b', loc')) :
    ∃ loc₁, bufCheckSlot tr id = some (b', loc₁) := by
  obtain ⟨hna_eq, hia_eq, hnone_pres⟩ :=
    (hv.insert_spec (b := b) (loc := loc_new) hk).2.2.2.2.2.2 (by rw [hm]; simp)
  obtain ⟨⟨b₁, loc₁⟩, hchk1⟩ := Option.ne_none_iff_exists'.mp fun hn =>
    Option.some_ne_none _ (hchk.symm.trans (hnone_pres id hn))
  have bucket_of_hit {t : BufTrie} {bucket loc : ℕ} (h : bufCheckSlot t id = some (bucket, loc)) :
      t.itemBucket id = bucket := by
    dsimp only [bufCheckSlot] at h
    split_ifs at h
    exact (Prod.mk.inj (Option.some.inj h)).1
  obtain ⟨hp_ia, _, heq_fn⟩ := bufEnsurePath_allocations bChar rKey cTab 0 tr 0
  set p := bufEnsurePath bChar rKey cTab 0 tr 0 with hp
  simp only [bufInsert, ← hp] at hna_eq hia_eq hchk
  split_ifs at hna_eq hia_eq hchk with hz
  · dsimp only at hia_eq; omega
  · obtain ⟨htr_eq, hwalk⟩ := heq_fn hna_eq
    have hlk := (hv.lookup_eq hk).trans hm
    simp only [bufLookup, hwalk] at hlk
    split_ifs at hlk
    have heq : b₁ = b' := (bucket_of_hit hchk1).symm.trans <| by
      simpa only [htr_eq, ← (Prod.mk.inj (Option.some.inj hlk)).1, Function.update_eq_self] using
        bucket_of_hit hchk
    exact ⟨loc₁, heq ▸ hchk1⟩

/-- Parametric epoch-buffer preservation across `fastDelete` (applicable to both `curEp` and
`oldEp` when `rebStage ≤ 3`). -/
private theorem buf_valid_after_delete {c U V n_max b loc_del loc_last ep : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {u : Fin U}
    (hb : b < numBucketsWhp n_max) (hcnt : fs.bktCount b = loc_last + 1)
    (hld_lt : loc_del < loc_last + 1)
    (hrk_del : fs.rKeyAt c U n_max θ b loc_del = fpReducedKey c U n_max θ.fp u)
    (hep : ep = 0 ∨ ep = 1)
    (hbuf0 :
      (fs.buf ep).itemAlloc ≤ 2 * sMaxWhp c n_max ∧
      (fs.buf ep).nodeAlloc ≤ 1 + cTabWhp c * (fs.buf ep).itemAlloc ∧
      ∃ m0,
        ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf ep) m0 ∧
        BufMapRel (numBucketsWhp n_max) (2 + ep) fs.bktCount fs.locState
          (fs.rKeyAt c U n_max θ) m0)
    (hframe : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last) :
    ((fs'.buf ep).itemAlloc ≤ 2 * sMaxWhp c n_max ∧
      (fs'.buf ep).nodeAlloc ≤ 1 + cTabWhp c * (fs'.buf ep).itemAlloc ∧
      ∃ m',
        ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs'.buf ep) m' ∧
        BufMapRel (numBucketsWhp n_max) (2 + ep) fs'.bktCount fs'.locState
          (fs'.rKeyAt c U n_max θ) m') ∧
    (fs'.buf ep).itemAlloc = (fs.buf ep).itemAlloc ∧
    (∀ id, bufCheckSlot (fs.buf ep) id = none → bufCheckSlot (fs'.buf ep) id = none) ∧
    (∀ id b' loc', bufCheckSlot (fs'.buf ep) id = some (b', loc') →
      ∃ loc₀, bufCheckSlot (fs.buf ep) id = some (b', loc₀)) := by
  rw [hframe.buf_ep hep, ← ite_and]
  obtain ⟨hia_le, hna_le, m0, hv0, hrel0⟩ := hbuf0
  set tr1 :=
    if fs.locState b loc_del = 2 + ep then
      bufDelete (cTabWhp c) (bCharWhp n_max) (fs.buf ep) (fpReducedKey c U n_max θ.fp u)
    else fs.buf ep
  let m1 :=
    if fs.locState b loc_del = 2 + ep then
      Function.update m0 (fs.rKeyAt c U n_max θ b loc_del) none
    else m0
  obtain ⟨hv1, hna1, hia1, hnone1, hsome1⟩ : ValidBufTrie (cTabWhp c) (bCharWhp n_max) tr1 m1 ∧
      tr1.nodeAlloc = (fs.buf ep).nodeAlloc ∧ tr1.itemAlloc = (fs.buf ep).itemAlloc ∧
      (∀ id, bufCheckSlot (fs.buf ep) id = none → bufCheckSlot tr1 id = none) ∧
      (∀ id b' loc', bufCheckSlot tr1 id = some (b', loc') →
        bufCheckSlot (fs.buf ep) id = some (b', loc')) := by
    dsimp only [tr1, m1]
    split_ifs
    · rw [hrk_del]
      obtain ⟨hv1, hna1, hia1, _, hnone1⟩ := hv0.delete_spec (hrk_del ▸ rKeyAt_lt θ fs b loc_del)
      exact ⟨hv1, hna1, hia1, hnone1, fun _ _ _ => bufDelete_checkSlot_some⟩
    · exact ⟨hv0, rfl, rfl, fun _ => id, fun _ _ _ => id⟩
  obtain ⟨hm1_last, hrel2⟩ := bufMapRel_relocate_last (rKeyOf' := fs'.rKeyAt c U n_max θ)
    hrel0 hb hcnt (Nat.le_of_lt_succ hld_lt)
    (fun b' hb' loc hloc => (hframe.orig b' hb' loc (hframe.bktCount ▸ hloc)).1)
    (fun b' hb' loc hloc => hframe.rKeyAt_orig hb' (hframe.bktCount ▸ hloc))
  rw [← hframe.bktCount] at hrel2
  by_cases hins : loc_del < loc_last ∧ fs.locState b loc_last = 2 + ep
  · rw [ite_eq_left hins] at hrel2 ⊢
    have hm1_some : m1 (fs.rKeyAt c U n_max θ b loc_last) = some (b, loc_last) :=
      hm1_last hins.1 hins.2
    have hrk_l_lt := rKeyAt_lt θ fs b loc_last
    obtain ⟨hv2, _, _, _, _, _, hupd2⟩ := hv1.insert_spec (b := b) (loc := loc_del) hrk_l_lt
    obtain ⟨hna2, hia2, hnone2⟩ := hupd2 (by rw [hm1_some]; simp)
    have hia := hia2.trans hia1
    exact ⟨⟨hia ▸ hia_le, (hna2.trans hna1) ▸ hia ▸ hna_le, _, hv2, hrel2⟩, hia,
      fun id h => hnone2 id (hnone1 id h), fun id b' loc' hchk =>
        let ⟨loc₁, h1⟩ := insert_same_bucket_checkSlot_some hv1 hrk_l_lt hm1_some hchk
        ⟨loc₁, hsome1 id b' loc₁ h1⟩⟩
  · rw [ite_eq_right hins] at hrel2 ⊢
    exact ⟨⟨hia1 ▸ hia_le, hna1 ▸ hia1 ▸ hna_le, m1, hv1, hrel2⟩, hia1, hnone1,
      fun id b' loc' h => ⟨loc', hsome1 id b' loc' h⟩⟩

/-- Unified preservation of `CoreFastInv.bufOld_valid` (together with `rebStage ≤ 3` slot-transport
facts) across both `loc_del = loc_last` and `loc_del < loc_last` deletion cases. -/
private theorem bufOld_valid_after_delete {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {dict : State U} {u : Fin U}
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hb : b < numBucketsWhp n_max) (hcnt : fs.bktCount b = loc_last + 1)
    (hld_lt : loc_del < loc_last + 1)
    (hrk_del : fs.rKeyAt c U n_max θ b loc_del = fpReducedKey c U n_max θ.fp u)
    (hframe : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last) :
    (if fs'.rebStage ≤ 3 then
      (fs'.buf fs'.oldEp).itemAlloc ≤ 2 * sMaxWhp c n_max ∧
      (fs'.buf fs'.oldEp).nodeAlloc ≤ 1 + cTabWhp c * (fs'.buf fs'.oldEp).itemAlloc ∧
      ∃ oldMap,
        ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs'.buf fs'.oldEp) oldMap ∧
        BufMapRel (numBucketsWhp n_max) (2 + fs'.oldEp) fs'.bktCount fs'.locState
          (fs'.rKeyAt c U n_max θ) oldMap
    else if fs'.rebStage = 4 then
      (∀ b' < numBucketsWhp n_max, ∀ loc < fs'.bktCount b', fs'.locState b' loc ≠ 2 + fs'.oldEp) ∧
      ClearableBufTrie (fs'.buf fs'.oldEp) ∧
      (fs'.buf fs'.oldEp).nodeAlloc ≤ 1 + cTabWhp c * (2 * sMaxWhp c n_max)
    else
      (∀ b' < numBucketsWhp n_max, ∀ loc < fs'.bktCount b', fs'.locState b' loc ≠ 2 + fs'.oldEp) ∧
      ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs'.buf fs'.oldEp) (fun _ => none) ∧
      (fs'.buf fs'.oldEp).nodeAlloc = 1 ∧
      (fs'.buf fs'.oldEp).itemAlloc = 0) ∧
    (fs.rebStage ≤ 3 →
      (fs'.buf fs.oldEp).itemAlloc = (fs.buf fs.oldEp).itemAlloc ∧
      (∀ id, bufCheckSlot (fs.buf fs.oldEp) id = none →
        bufCheckSlot (fs'.buf fs.oldEp) id = none) ∧
      (∀ id b' loc', bufCheckSlot (fs'.buf fs.oldEp) id = some (b', loc') →
        ∃ loc₀, bufCheckSlot (fs.buf fs.oldEp) id = some (b', loc₀))) := by
  have hbo := hc.bufOld_valid
  have hold_or := FastState.oldEp_or hc.curEp_or
  rw [hframe.oldEp, hframe.rebStage]
  have hno_old_lift :
      (∀ b' < numBucketsWhp n_max, ∀ loc < fs.bktCount b', fs.locState b' loc ≠ 2 + fs.oldEp) →
      fs'.buf fs.oldEp = fs.buf fs.oldEp ∧
      ∀ b' < numBucketsWhp n_max, ∀ loc < fs'.bktCount b',
        fs'.locState b' loc ≠ 2 + fs.oldEp := fun hno =>
    ⟨by have hne_d := hno b hb loc_del (hcnt ▸ hld_lt)
        have hne_l := hno b hb loc_last (by omega)
        simp only [hframe.buf_ep hold_or, hne_d, hne_l, ↓reduceIte, ite_self],
     fun b' hb' loc hloc => (hframe.orig b' hb' loc hloc).1.symm ▸
       hno b' hb' _ (hframe.orig_lt hcnt hloc)⟩
  split_ifs at hbo ⊢ with hs3 hs4
  · obtain ⟨hvalid, hprops⟩ := buf_valid_after_delete hb hcnt hld_lt hrk_del hold_or hbo hframe
    exact ⟨hvalid, fun _ => hprops⟩
  · obtain ⟨hbe, hno'⟩ := hno_old_lift hbo.1
    exact ⟨hbe.symm ▸ ⟨hno', hbo.2.1, hbo.2.2⟩, fun h => absurd h hs3⟩
  · obtain ⟨hbe, hno'⟩ := hno_old_lift hbo.1
    exact ⟨hbe.symm ▸ ⟨hno', hbo.2.1, hbo.2.2.1, hbo.2.2.2⟩, fun h => absurd h hs3⟩

/-- Shared post-delete invariant assembly across both `fastDelete` branches (`loc_del = loc_last`
and `loc_del < loc_last`), unified via `FastDeleteFrame`: establishes `CoreFastInv`, off-bucket
`OvermarsBucketInv`, `PreOvermarsBucketInv` on `b` (given the `overmarsActive b = 1` branch), and
`ValidEpochStagePreTick` (given only the Stage-2 rebuild slice preservation). -/
theorem fastDelete_afterDel_of_slices {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {dict : State U} {u : Fin U}
    (hv : ValidFastState c U V n_max θ fs dict)
    (hb_eq : feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b)
    (hcnt : fs.bktCount b = loc_last + 1) (hld_lt : loc_del < fs.bktCount b)
    (hq_del : fs.quotArr (fs.physSlot n_max b loc_del) = keyQuotient (bWhp n_max) u.val)
    (hframe : FastDeleteFrame c U V n_max θ fs fs' u b loc_del loc_last)
    (hlive_b : ∃ liveMap',
      ValidWhpSlice n_max (fs'.liveInsCount b) (fs'.slices (fs'.liveSliceIdx b)) liveMap' ∧
      SliceMapRel (fs'.fpAt c U n_max θ (fs'.bktSalt b) b)
        (fun loc => inLiveTree fs'.rebStage fs'.oldEp (fs'.rebDoneFlag b) (fs'.locState b loc) =
          true) (fs'.bktCount b) liveMap')
    (hom_b : fs.overmarsActive b = 1 →
      16 ≤ fs.overmarsCursor b → fs.overmarsCursor b < fs.bktCount b →
      16 * (fs.liveInsCount b - 5 * (slabScale n_max) ^ 12) ≤ fs.overmarsCursor b →
      16 * fs.overmarsInsCount b + 16 ≤ 17 * fs.overmarsCursor b →
      (∃ omM, ValidWhpSlice n_max (fs.overmarsInsCount b) (fs.slices (fs.overmarsSliceIdx b)) omM ∧
        SliceMapRel (fs.fpAt c U n_max θ (fs.bktSalt b) b)
          (fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true)
          (fs.overmarsCursor b) omM) →
      16 * fs'.overmarsInsCount b ≤ 17 * fs.overmarsCursor b ∧
      ∃ omMap, ValidWhpSlice n_max (fs'.overmarsInsCount b)
          (fs'.slices (fs'.overmarsSliceIdx b)) omMap ∧
        SliceMapRel (fs'.fpAt c U n_max θ (fs.bktSalt b) b)
          (fun loc =>
            inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs'.locState b loc) = true)
          (fs.overmarsCursor b) omMap)
    (hstage2_reb : fs.rebStage = 2 →
      fs.dirtyIdx < fs.dirtyCount →
      (∀ j < fs.dirtyCount, fs.dirtyBuckets j < numBucketsWhp n_max) →
      (fs.rebCandSalt < sMaxWhp c n_max →
        let bc := fs.dirtyBuckets fs.dirtyIdx
        ((fs.rebScanCursor = 0 ∧ fs.rebInsCount = 0) ∨
         (16 ≤ fs.rebScanCursor ∧ fs.rebScanCursor < fs.bktCount bc ∧
          16 * fs.rebInsCount + 16 ≤ 17 * fs.rebScanCursor)) ∧
        ∃ rm0, ValidWhpSlice n_max fs.rebInsCount (fs.slices (fs.rebSliceIdx bc)) rm0 ∧
          SliceMapRel (fs.fpAt c U n_max θ fs.rebCandSalt bc)
            (fun loc => fs.locState bc loc = 1 ∨ fs.locState bc loc = 2 + fs.oldEp)
            (min (fs.bktCount bc) fs.rebScanCursor) rm0) →
      fs'.rebCandSalt < sMaxWhp c n_max →
      let bc := fs.dirtyBuckets fs.dirtyIdx
      ((fs'.rebScanCursor = 0 ∧ fs'.rebInsCount = 0) ∨
       (16 ≤ fs'.rebScanCursor ∧ fs'.rebScanCursor ≤ fs'.bktCount bc ∧
        16 * fs'.rebInsCount ≤ 17 * fs'.rebScanCursor)) ∧
      ∃ rebMap,
        ValidWhpSlice n_max fs'.rebInsCount (fs'.slices (fs'.rebSliceIdx bc)) rebMap ∧
        SliceMapRel (fs'.fpAt c U n_max θ fs'.rebCandSalt bc)
          (fun loc => fs'.locState bc loc = 1 ∨ fs'.locState bc loc = 2 + fs.oldEp)
          (min (fs'.bktCount bc) fs'.rebScanCursor) rebMap) :
    CoreFastInv c U V n_max θ fs' (Function.update dict u none) ∧
    (∀ b' < numBucketsWhp n_max, b' ≠ b → OvermarsBucketInv c U n_max θ fs' b') ∧
    PreOvermarsBucketInv c U n_max θ fs' b ∧
    ValidEpochStagePreTick c U n_max θ fs' := by
  have hb : b < numBucketsWhp n_max := hb_eq ▸ feistelBucket_lt _ _ _
  have hcnt'_other {b' : ℕ} (hbb : b' ≠ b) := hframe.bktCount ▸ Function.update_of_ne hbb _ _
  have hrk_del := (hb_eq ▸ keyHashes_of_quotient_match (θ := θ) (hb_eq.symm ▸ hq_del)).1
  have hother_loc {b' loc} (hb' : b' < numBucketsWhp n_max) (hbb : b' ≠ b)
      (hl : loc < fs.bktCount b') :=
    hframe.orig_of_ne hb' (hcnt'_other hbb ▸ hl) fun h => hbb h.1
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := pool_release_last hv.toCore hb hcnt hframe
  obtain ⟨hqi, hdm⟩ := dict_map_after_delete hv.toCore hb_eq hcnt (hcnt ▸ hld_lt) hq_del hframe
  obtain ⟨hbufOld', hold_props⟩ :=
    bufOld_valid_after_delete hv.toCore hb hcnt (hcnt ▸ hld_lt) hrk_del hframe
  have hlive' (b' : ℕ) (hb' : b' < numBucketsWhp n_max) :=
    (eq_or_ne b' b).elim (fun h => h ▸ hlive_b) fun hbb =>
      let ⟨lm, hvl, hrl⟩ := hv.live_valid b' hb'
      ⟨lm, by simpa only [FastState.liveSliceIdx, hframe.liveInsCount, hframe.liveRole,
          hframe.slices_other b' hb' hbb _ (hv.roles_valid b' hb').1] using hvl,
        by simpa only [hcnt'_other hbb, hframe.bktSalt, hframe.rebStage, hframe.oldEp,
            hframe.rebDoneFlag] using
          hrl.congr (fun _ h => (hother_loc hb' hbb h).2 _)
            fun _ h => by rw [(hother_loc hb' hbb h).1]⟩
  refine ⟨⟨hv.hth, hframe.curEp ▸ hv.curEp_or, hframe.epochClock ▸ hv.epochClock_lt,
      hframe.rebStage ▸ hv.rebStage_le, hframe.rebCollision ▸ hv.rebCollision_zero,
      hframe.qv_global,
      fun b' hb' => (hframe.bktCount_le hcnt).trans (hv.bktCount_le b' hb'),
      fun b' hge => hcnt'_other (hb.trans_le hge).ne' ▸ hv.bktCount_ge_zero b' hge,
      fun b' hb' loc h =>
        (hframe.orig b' hb' loc h).1.symm ▸ hv.locState_active b' hb' _ (hframe.orig_lt hcnt h),
      hframe.locState_inactive,
      fun b' hb' loc h => (hframe.keyValAt_orig hb' h).symm ▸ hframe.physSlot_eq.symm ▸
        (hframe.orig b' hb' loc h).2.1.symm ▸ (hframe.orig b' hb' loc h).2.2.symm ▸
        hv.active_item b' hb' _ (hframe.orig_lt hcnt h),
      hqi, hdm, hp1, hp2, hp3, hp4, hp5, hp6, hp7,
      hframe.liveRole.symm ▸ hframe.overmarsRole.symm ▸ hv.roles_valid,
      hframe.bktSalt ▸ hv.bktSalt_lt,
      fun b' hb' _ hl₁ _ hl₂ => (hlive' b' hb').choose_spec.2.inj hl₁ hl₂, hlive',
      fun b₁ hb₁ l₁ hl₁ b₂ hb₂ l₂ hl₂ h₁ h₂ hrk =>
        let ⟨rfl, ho⟩ := hv.rKey_buf_inj b₁ hb₁ _ (hframe.orig_lt hcnt hl₁)
          b₂ hb₂ _ (hframe.orig_lt hcnt hl₂) ((hframe.orig b₁ hb₁ l₁ hl₁).1 ▸ h₁)
          ((hframe.orig b₂ hb₂ l₂ hl₂).1 ▸ h₂)
          (hframe.rKeyAt_orig hb₁ hl₁ ▸ hframe.rKeyAt_orig hb₂ hl₂ ▸ hrk)
        ⟨rfl, hframe.orig_inj hl₁ hl₂ ho⟩,
      hframe.curEp.symm ▸
        (buf_valid_after_delete hb hcnt (hcnt ▸ hld_lt) hrk_del
          hv.curEp_or hv.bufCur_valid hframe).1,
      hbufOld'⟩,
    fun b' hb' hbb => OvermarsBucketInv.of_eq_lt (hv.overmars_valid b' hb')
      (congrFun hframe.bktSalt b') (fun _ h => (hother_loc hb' hbb h).2 _) hframe.rebStage
      hframe.curEp (congrFun hframe.rebDoneFlag b') (fun _ h => (hother_loc hb' hbb h).1)
      (hcnt'_other hbb).ge (congrFun hframe.liveInsCount b') (congrFun hframe.overmarsActive b')
      (congrFun hframe.overmarsCursor b') (hframe.overmarsInsCount_other b' hb' hbb)
      (by simp only [FastState.overmarsSliceIdx, hframe.overmarsRole,
            hframe.slices_other b' hb' hbb _ (hv.roles_valid b' hb').2.1]),
    ?_, ?_⟩
  · simpa only [PreOvermarsBucketInv, hframe.overmarsActive, hframe.overmarsCursor,
      hframe.liveInsCount, hframe.bktCount_self, hframe.bktSalt, hframe.rebStage, hframe.oldEp,
      hframe.rebDoneFlag] using
      (hv.overmars_valid b hb).imp (fun ⟨ha0, hlic⟩ => ⟨ha0, hlic.le⟩)
        fun ⟨ha1, h16, hcur_lt, hlin, hins, omM, hv_om, hr_om⟩ =>
          let ⟨hins', omMap, hv', hr'⟩ := hom_b ha1 h16 hcur_lt hlin hins ⟨omM, hv_om, hr_om⟩
          ⟨ha1, h16, by omega, by omega, hins', omMap, hv', by rwa [Nat.min_eq_right (by omega)]⟩
  · have hstg0 := hv.stage_valid
    simp only [ValidEpochStage, ValidEpochStagePreTick, hframe.rebStage, hframe.oldEp,
      hframe.stageCursor, hframe.dirtyCount, hframe.dirtyBuckets, hframe.dirtyIdx,
      hframe.rebQueued, hframe.rebDoneFlag] at hstg0 ⊢
    split_ifs at hstg0 ⊢ with hs0 hs1 hs2 hs3
    · obtain ⟨hia, _, hso⟩ := hold_props (by omega)
      exact ⟨hia ▸ hstg0.1,
        fun id hid b' l' h => (hso id b' l' h).elim fun l₀ => hstg0.2 id hid b' l₀⟩
    · obtain ⟨hia, _, hso⟩ := hold_props (by omega)
      exact ⟨hia ▸ hstg0.1, hstg0.2.1, hstg0.2.2.1, hstg0.2.2.2.1,
        fun id hid b' l' h =>
          (hso id b' l' h).elim fun l₀ => hstg0.2.2.2.2.1 id (hia ▸ hid) b' l₀,
        fun id hid b' l' h =>
          (hso id b' l' h).elim fun l₀ => hstg0.2.2.2.2.2 id hid b' l₀⟩
    · exact ⟨hstg0.1, hstg0.2.1, hstg0.2.2.1, hstg0.2.2.2.1, hstg0.2.2.2.2.1,
        fun b' hb' loc hl hs =>
          hstg0.2.2.2.2.2.1 b' hb' _ (hframe.orig_lt hcnt hl) ((hframe.orig b' hb' loc hl).1 ▸ hs),
        fun hcs =>
          let ⟨hcur', rm', hvr', hrr'⟩ := hstage2_reb hs2 hstg0.2.1 hstg0.2.2.1
            (fun h => ⟨(hstg0.2.2.2.2.2.2 h).1, (hstg0.2.2.2.2.2.2 h).2.2⟩) hcs
          ⟨hcur', fun _ hl₁ _ hl₂ => hrr'.inj hl₁ hl₂, rm', hvr', hrr'⟩⟩
    · obtain ⟨hia, hno, _⟩ := hold_props (by omega)
      exact ⟨hia ▸ hstg0.1, fun id hid => hno id (hstg0.2 id hid)⟩

end Cslib.DataStructure.Dictionary.SuccinctWhp.ModelStepAux

end
