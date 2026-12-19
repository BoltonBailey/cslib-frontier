/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild.State
import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild.Internal
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Order.SuccPred.Nat

/-!
# Background Page-Promotion, Page-Demotion, and Rebalance Ticks

Tail-slot swap (`swapTailSlots`), physical-page directory transposition (`swapPhysPages`),
background job launch (`startSideJob`, `maybeStartJob`), commit helpers (`commitPromoteState`,
`commitDemoteSwapState`, `commitDemoteBuildState`), and background ticks (`tickOne`, `tick`) for
`PagePairState`, with `Valid`, `DriftInv`, `WellBalanced`, and `virtAt` preservation theorems.
-/

public section

namespace Cslib.DataStructure.WordRAM.Resizable.PagePairState

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable

private def swapTailSlotsState (st : PagePairState) (p₁ p₂ : ℕ) : PagePairState :=
  let M := 8 * st.pageSize
  let r₁ := p₁ % M
  let r₂ := p₂ % M
  let s₁ := st.tailOwnerSide r₁
  let k₁ := st.tailOwnerRing r₁
  let s₂ := st.tailOwnerSide r₂
  let k₂ := st.tailOwnerRing r₂
  let tr₁ := Function.update st.tailRes s₁ (Function.update (st.tailRes s₁) k₁ r₂)
  { st with
    tailRes := Function.update tr₁ s₂ (Function.update (tr₁ s₂) k₂ r₁)
    tailOwnerSide := Function.update (Function.update st.tailOwnerSide r₁ s₂) r₂ s₁
    tailOwnerRing := Function.update (Function.update st.tailOwnerRing r₁ k₂) r₂ k₁ }

/-- Swap physical tail slots `p₁` and `p₂` in the tail directory (`[]` if `p₁ = p₂`). -/
def swapTailSlots (st : PagePairState) (p₁ p₂ : ℕ) : PagePairState × List PhysSwap :=
  if p₁ = p₂ then (st, []) else (st.swapTailSlotsState p₁ p₂, [⟨p₁, p₂⟩])

/-- Swapping a tail slot with itself is a no-op emitting `[]`. -/
@[simp] theorem swapTailSlots_self (st : PagePairState) (p : ℕ) :
    st.swapTailSlots p p = (st, []) := by
  simp [swapTailSlots]

/-- Exact pointwise specification of `PagePairState.swapTailSlots` for distinct slots `p₁ ≠ p₂`. -/
theorem swapTailSlots_of_ne (st : PagePairState) {p₁ p₂ : ℕ} (hne : p₁ ≠ p₂) :
    let M := 8 * st.pageSize
    let r₁ := p₁ % M
    let r₂ := p₂ % M
    let s₁ := st.tailOwnerSide r₁
    let k₁ := st.tailOwnerRing r₁
    let s₂ := st.tailOwnerSide r₂
    let k₂ := st.tailOwnerRing r₂
    st.swapTailSlots p₁ p₂ =
      ({ st with
        tailRes := fun s k =>
          if s = s₂ ∧ k = k₂ then r₁ else if s = s₁ ∧ k = k₁ then r₂ else st.tailRes s k
        tailOwnerSide := Function.update (Function.update st.tailOwnerSide r₁ s₂) r₂ s₁
        tailOwnerRing := Function.update (Function.update st.tailOwnerRing r₁ k₂) r₂ k₁ },
       [⟨p₁, p₂⟩]) := by
  unfold swapTailSlots swapTailSlotsState
  dsimp only
  rw [ite_eq_right hne]
  refine Prod.ext ?_ rfl
  rw [PagePairState.mk.injEq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  ext s k
  grind

/-- `swapTailSlots` preserves all page-directory, size, tail-count, tail-head, and job metadata. -/
theorem swapTailSlots_meta_eq (st : PagePairState) (p₁ p₂ : ℕ) :
    let st' := (st.swapTailSlots p₁ p₂).1
    st'.pageSize = st.pageSize ∧ st'.fullPages = st.fullPages ∧
    st'.tailCount = st.tailCount ∧ st'.tailHead = st.tailHead ∧
    st'.pageOf = st.pageOf ∧ st'.ownerSide = st.ownerSide ∧
    st'.ownerVp = st.ownerVp ∧ st'.job = st.job := by
  dsimp only
  unfold swapTailSlots swapTailSlotsState
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Select the background job for side `s` when its tail occupancy crosses a threshold. -/
@[expose] def startSideJob (st : PagePairState) (s : Bool) : Option PageJob :=
  if 11 * st.pageSize ≤ 4 * st.tailCount s then some (.promote s 0)
  else if 0 < st.fullPages s ∧ 4 * st.tailCount s ≤ 5 * st.pageSize then
    if st.pageOf s (st.fullPages s - 1) = st.totalPages - 1 then some (.demoteBuild s 0)
    else some (.demoteSwap s 0)
  else none

/-- Launch a background promotion or demotion job if `st.job = .idle` and either side qualifies. -/
def maybeStartJob (st : PagePairState) : PagePairState :=
  match st.job with
  | .idle =>
    match st.startSideJob false with
    | some j => { st with job := j }
    | none =>
      match st.startSideJob true with
      | some j => { st with job := j }
      | none => st
  | _ => st

/-- When `st.job ≠ .idle`, `PagePairState.maybeStartJob` leaves `st` unchanged. -/
theorem maybeStartJob_of_ne_idle {st : PagePairState} (h : st.job ≠ .idle) :
    st.maybeStartJob = st := by
  unfold maybeStartJob
  cases hjob : st.job <;> simp_all

/-- When `st.job = .idle`, `PagePairState.maybeStartJob` inspects side `false`, then `true`. -/
theorem maybeStartJob_of_idle {st : PagePairState} (h : st.job = .idle) :
    st.maybeStartJob =
      match st.startSideJob false with
      | some j => { st with job := j }
      | none =>
        match st.startSideJob true with
        | some j => { st with job := j }
        | none => st := by
  unfold maybeStartJob
  rw [h]
  rfl

private theorem maybeStartJob_cases (st : PagePairState) :
    (st.maybeStartJob = st ∧
      (st.job = .idle → st.startSideJob false = none ∧ st.startSideJob true = none)) ∨
    ∃ s j, st.job = .idle ∧ st.startSideJob s = some j ∧
      st.maybeStartJob = { st with job := j } := by
  by_cases hj : st.job = .idle
  · rw [maybeStartJob_of_idle hj]
    split
    · rename_i j h0
      exact Or.inr ⟨false, j, hj, h0, rfl⟩
    · rename_i h0
      split
      · rename_i j h1
        exact Or.inr ⟨true, j, hj, h1, rfl⟩
      · rename_i h1
        exact Or.inl ⟨rfl, fun _ => ⟨h0, h1⟩⟩
  · exact Or.inl ⟨maybeStartJob_of_ne_idle hj, fun h => absurd h hj⟩

/-- Commit a completed `.promote` job, moving one full page from tail to `fullPages s`. -/
@[expose] def commitPromoteState (st : PagePairState) (s : Bool) : PagePairState :=
  { st with
    fullPages := Function.update st.fullPages s (st.fullPages s + 1)
    tailCount := Function.update st.tailCount s (st.tailCount s - st.pageSize)
    tailHead := Function.update st.tailHead s ((st.tailHead s + st.pageSize) % (4 * st.pageSize))
    pageOf := Function.update st.pageOf s (Function.update (st.pageOf s) (st.fullPages s)
      st.totalPages)
    ownerSide := Function.update st.ownerSide st.totalPages s
    ownerVp := Function.update st.ownerVp st.totalPages (st.fullPages s)
    job := .idle }

@[local grind =] private theorem commitPromoteState_pageSize (st : PagePairState) (s : Bool) :
    (st.commitPromoteState s).pageSize = st.pageSize := rfl
@[local grind =] private theorem commitPromoteState_fullPages (st : PagePairState) (s u : Bool) :
    (st.commitPromoteState s).fullPages u =
      if u = s then st.fullPages s + 1 else st.fullPages u := Function.update_apply ..
@[local grind =] private theorem commitPromoteState_tailCount (st : PagePairState) (s u : Bool) :
    (st.commitPromoteState s).tailCount u =
      if u = s then st.tailCount s - st.pageSize else st.tailCount u := Function.update_apply ..
@[local grind =] private theorem commitPromoteState_pageOf (st : PagePairState) (s u : Bool)
    (vp : ℕ) : (st.commitPromoteState s).pageOf u vp =
      if u = s ∧ vp = st.fullPages s then st.totalPages else st.pageOf u vp := update2_apply_eq ..
@[local grind =] private theorem commitPromoteState_ownerSide (st : PagePairState) (s : Bool)
    (P : ℕ) : (st.commitPromoteState s).ownerSide P =
      if P = st.totalPages then s else st.ownerSide P := Function.update_apply ..
@[local grind =] private theorem commitPromoteState_ownerVp (st : PagePairState) (s : Bool)
    (P : ℕ) : (st.commitPromoteState s).ownerVp P =
      if P = st.totalPages then st.fullPages s else st.ownerVp P := Function.update_apply ..

/-- Transpose physical pages `p₁` and `p₂` in `pageOf`, `ownerSide`, and `ownerVp`. -/
@[expose] def swapPhysPages (st : PagePairState) (p₁ p₂ : ℕ) : PagePairState :=
  let s₁ := st.ownerSide p₁
  let vp₁ := st.ownerVp p₁
  let s₂ := st.ownerSide p₂
  let vp₂ := st.ownerVp p₂
  let po₁ := Function.update st.pageOf s₁ (Function.update (st.pageOf s₁) vp₁ p₂)
  { st with
    pageOf := Function.update po₁ s₂ (Function.update (po₁ s₂) vp₂ p₁)
    ownerSide := Function.update (Function.update st.ownerSide p₁ s₂) p₂ s₁
    ownerVp := Function.update (Function.update st.ownerVp p₁ vp₂) p₂ vp₁ }

@[local grind =] private theorem swapPhysPages_ownerSide (st : PagePairState) (p₁ p₂ P : ℕ) :
    (st.swapPhysPages p₁ p₂).ownerSide P =
      if P = p₂ then st.ownerSide p₁ else if P = p₁ then st.ownerSide p₂ else st.ownerSide P := by
  dsimp only [swapPhysPages]
  grind
@[local grind =] private theorem swapPhysPages_ownerVp (st : PagePairState) (p₁ p₂ P : ℕ) :
    (st.swapPhysPages p₁ p₂).ownerVp P =
      if P = p₂ then st.ownerVp p₁ else if P = p₁ then st.ownerVp p₂ else st.ownerVp P := by
  dsimp only [swapPhysPages]
  grind

/-- Commit a completed `.demoteSwap` job, swapping the freed page with `totalPages - 1`. -/
@[expose] def commitDemoteSwapState (st : PagePairState) (s : Bool) : PagePairState :=
  { st.swapPhysPages (st.pageOf s (st.fullPages s - 1)) (st.totalPages - 1) with
    job := .demoteBuild s 0 }

/-- Commit a completed `.demoteBuild` job, returning the freed page's capacity to tail `s`. -/
@[expose] def commitDemoteBuildState (st : PagePairState) (s : Bool) : PagePairState :=
  { st with
    fullPages := Function.update st.fullPages s (st.fullPages s - 1)
    tailCount := Function.update st.tailCount s (st.tailCount s + st.pageSize)
    tailHead := Function.update st.tailHead s
      ((st.tailHead s + 3 * st.pageSize) % (4 * st.pageSize))
    job := .idle }

@[local grind =] private theorem commitDemoteBuildState_pageSize (st : PagePairState) (s : Bool) :
    (st.commitDemoteBuildState s).pageSize = st.pageSize := rfl
@[local grind =] private theorem commitDemoteBuildState_fullPages (st : PagePairState)
    (s u : Bool) : (st.commitDemoteBuildState s).fullPages u =
      if u = s then st.fullPages s - 1 else st.fullPages u := Function.update_apply ..
@[local grind =] private theorem commitDemoteBuildState_tailCount (st : PagePairState)
    (s u : Bool) : (st.commitDemoteBuildState s).tailCount u =
      if u = s then st.tailCount s + st.pageSize else st.tailCount u := Function.update_apply ..

/-- Execute one step of the active background promotion/demotion job without starting a new job. -/
@[expose] def tickOne (st : PagePairState) : PagePairState × List PhysSwap :=
  let B := st.pageSize
  let Q := st.totalPages
  match st.job with
  | .idle => (st, [])
  | .promote s cur =>
    if cur < B then
      let (st₁, sws) := st.swapTailSlots (st.tailPhys s cur) (Q * B + cur)
      ({ st₁ with job := .promote s (cur + 1) }, sws)
    else (st.commitPromoteState s, [])
  | .demoteSwap s cur =>
    let P_dem := st.pageOf s (st.fullPages s - 1)
    let P_last := Q - 1
    if cur < B then
      ({ st with job := .demoteSwap s (cur + 1) }, [⟨P_dem * B + cur, P_last * B + cur⟩])
    else (st.commitDemoteSwapState s, [])
  | .demoteBuild s cur =>
    if cur < B then
      let k_cur := (st.tailHead s + 3 * B + cur) % (4 * B)
      let res_cur := ((Q - 1) * B + cur) % (8 * B)
      ({ st with
          tailRes := Function.update st.tailRes s (Function.update (st.tailRes s) k_cur res_cur)
          tailOwnerSide := Function.update st.tailOwnerSide res_cur s
          tailOwnerRing := Function.update st.tailOwnerRing res_cur k_cur
          job := .demoteBuild s (cur + 1) }, [])
    else (st.commitDemoteBuildState s, [])

/-- Advance one step of the active background job (`≤ 1` swap) and launch the next pending job. -/
@[expose] def tick (st : PagePairState) : PagePairState × List PhysSwap :=
  let (st₁, sws) := st.tickOne
  (st₁.maybeStartJob, sws)

private theorem toPhys_eq_of_page_transfer {st₀ st₁ : PagePairState} {s : Bool} {P_new : ℕ}
    (hB : 0 < st₀.pageSize) (hps : st₁.pageSize = st₀.pageSize)
    (heff₀ : ∀ P u, st₀.effPage P u = P) (heff₁ : ∀ P u, st₁.effPage P u = P)
    (hfp_s : st₁.fullPages s = st₀.fullPages s + 1)
    (hfp_o : ∀ side ≠ s, st₁.fullPages side = st₀.fullPages side)
    (htc_le : st₀.pageSize ≤ st₀.tailCount s)
    (htc_s : st₁.tailCount s = st₀.tailCount s - st₀.pageSize)
    (htc_o : ∀ side ≠ s, st₁.tailCount side = st₀.tailCount side)
    (hpo_new : st₁.pageOf s (st₀.fullPages s) = P_new)
    (hpo_old : ∀ side vp, vp < st₀.fullPages side → st₁.pageOf side vp = st₀.pageOf side vp)
    (hbridge : ∀ u < st₀.pageSize, st₀.tailPhys s u = P_new * st₀.pageSize + u)
    (htp : ∀ side t', t' < st₁.tailCount side →
      st₁.tailPhys side t' = st₀.tailPhys side (if side = s then st₀.pageSize + t' else t')) :
    st₁.virtLen = st₀.virtLen ∧ st₁.totalItems = st₀.totalItems ∧
    ∀ side idx, idx < st₀.virtLen side → st₁.toPhys side idx = st₀.toPhys side idx := by
  have hvirt : st₁.virtLen = st₀.virtLen := by
    ext side
    by_cases hs : side = s
    · subst hs
      unfold virtLen
      rw [hps, hfp_s, htc_s, Nat.add_mul, Nat.one_mul]
      omega
    · grind [virtLen]
  refine ⟨hvirt, by simp [totalItems, hvirt], fun side idx hidx => ?_⟩
  unfold toPhys toPhysWith
  dsimp only
  rw [hps]
  by_cases hs : side = s
  · subst hs
    rw [hfp_s]
    by_cases hlt0 : idx < st₀.fullPages side * st₀.pageSize
    · rw [ite_eq_left (by stride_omega), ite_eq_left hlt0, heff₁, heff₀,
        hpo_old side _ ((Nat.div_lt_iff_lt_mul hB).mpr hlt0)]
    · by_cases hlt1 : idx < (st₀.fullPages side + 1) * st₀.pageSize
      · rw [ite_eq_left hlt1, ite_eq_right hlt0, heff₁,
          show idx / st₀.pageSize = st₀.fullPages side by stride_omega, hpo_new,
          show idx - st₀.fullPages side * st₀.pageSize = idx % st₀.pageSize by stride_omega,
          hbridge _ (Nat.mod_lt idx hB)]
      · have hidx' : idx < st₀.fullPages side * st₀.pageSize + st₀.tailCount side := hidx
        have ht'_lt : idx - (st₀.fullPages side + 1) * st₀.pageSize < st₁.tailCount side := by
          rw [htc_s]
          stride_omega
        rw [ite_eq_right hlt1, ite_eq_right hlt0, htp side _ ht'_lt, ite_eq_left rfl]
        congr 1
        stride_omega
  · rw [hfp_o side hs]
    split_ifs with hlt
    · rw [heff₁, heff₀, hpo_old side _ ((Nat.div_lt_iff_lt_mul hB).mpr hlt)]
    · simpa only [hs, ↓reduceIte] using htp side _ (by grind [virtLen])

/-- Specification of `swapTailSlots`: preserves `Valid` and non-tail metadata, emits `≤ 1` swap in
`[0, st.totalItems)`, exchanges `p₁ ↔ p₂` in `tailPhys`, and preserves `virtAt`. -/
theorem swapTailSlots_spec {st : PagePairState} (hv : st.Valid) {p₁ p₂ : ℕ}
    (hp₁_lo : st.totalPages * st.pageSize ≤ p₁) (hp₁_hi : p₁ < st.totalItems)
    (hp₂_lo : st.totalPages * st.pageSize ≤ p₂) (hp₂_hi : p₂ < st.totalItems) :
    let res := st.swapTailSlots p₁ p₂
    let st' := res.1
    let sws := res.2
    st'.Valid ∧ st'.pageSize = st.pageSize ∧ st'.fullPages = st.fullPages ∧
    st'.tailCount = st.tailCount ∧ st'.tailHead = st.tailHead ∧
    st'.pageOf = st.pageOf ∧ st'.ownerSide = st.ownerSide ∧
    st'.ownerVp = st.ownerVp ∧ st'.job = st.job ∧ sws.length ≤ 1 ∧
    (∀ sw ∈ sws, sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ s t, t < st.tailCount s →
      st'.tailPhys s t =
        if st.tailPhys s t = p₁ then p₂
        else if st.tailPhys s t = p₂ then p₁
        else st.tailPhys s t) ∧
    (∀ {α : Type*} (arr : ℕ → α) (s : Bool) (idx : ℕ), idx < st.virtLen s →
      st'.virtAt (applySwaps sws arr) s idx = st.virtAt arr s idx) := by
  unfold swapTailSlots
  by_cases hp_eq : p₁ = p₂
  · rw [ite_eq_left hp_eq]
    exact ⟨hv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le 1, by simp,
      fun _ _ _ => by grind, fun _ _ _ _ => rfl⟩
  · rw [ite_eq_right hp_eq]
    set st' := st.swapTailSlotsState p₁ p₂
    set M := 8 * st.pageSize
    have htot_hi := hv.totalItems_lt_tailWindow
    have hr_ne : p₁ % M ≠ p₂ % M := fun h =>
      hp_eq (mod_inj_of_range hp₁_lo (hp₁_hi.trans htot_hi) hp₂_lo (hp₂_hi.trans htot_hi) h)
    have hmatch {p s t} (hplo : st.totalPages * st.pageSize ≤ p) (hphi : p < st.totalItems)
        (ht : t < st.tailCount s) :
        st.tailRes s (st.ringSlot s t) = p % M ↔
          s = st.tailOwnerSide (p % M) ∧ st.ringSlot s t = st.tailOwnerRing (p % M) :=
      ⟨fun _ => by grind [hv.owner_tail s t ht],
       fun ⟨hs, hrk⟩ => (hv.tail_of_owner hplo hphi hs hrk).choose_spec.2.2.2⟩
    have htp_iff {p s t} (hplo : st.totalPages * st.pageSize ≤ p) (hphi : p < st.totalItems)
        (ht : t < st.tailCount s) : st.tailPhys s t = p ↔ st.tailRes s (st.ringSlot s t) = p % M :=
      ⟨fun h => (hv.tailPhys_mod ht).symm.trans (congrArg (· % M) h),
       fun h => mod_inj_of_range (denseOfCirc_ge _ _ _) ((hv.tail_lt _ _ ht).trans htot_hi)
         hplo (hphi.trans htot_hi) ((hv.tailPhys_mod ht).trans h)⟩
    have hres_eq (s : Bool) (t : ℕ) (ht : t < st.tailCount s) :
        st'.tailRes s (st'.ringSlot s t) =
          if st.tailRes s (st.ringSlot s t) = p₁ % M then p₂ % M
          else if st.tailRes s (st.ringSlot s t) = p₂ % M then p₁ % M
          else st.tailRes s (st.ringSlot s t) :=
      swap_apply_2d (f := st.tailRes) (v₁ := p₁ % M) (v₂ := p₂ % M)
        (hmatch hp₁_lo hp₁_hi ht) (hmatch hp₂_lo hp₂_hi ht)
    have htp_formula (s : Bool) (t : ℕ) (ht : t < st.tailCount s) :
        st'.tailPhys s t = if st.tailPhys s t = p₁ then p₂
          else if st.tailPhys s t = p₂ then p₁ else st.tailPhys s t := by
      have hres := hres_eq s t ht
      simp only [htp_iff hp₁_lo hp₁_hi ht, htp_iff hp₂_lo hp₂_hi ht]
      split_ifs with h1 h2
      · exact tailPhys_eq_of_mod (hres.trans (ite_eq_left h1)) hp₂_lo (hp₂_hi.trans htot_hi)
      · exact tailPhys_eq_of_mod (hres.trans ((ite_eq_right h1).trans (ite_eq_left h2)))
          hp₁_lo (hp₁_hi.trans htot_hi)
      · exact hv.tailPhys_transfer ht rfl (hres.trans ((ite_eq_right h1).trans (ite_eq_right h2)))
          (denseOfCirc_ge _ _ _) ((hv.tail_lt s t ht).trans htot_hi)
    have hv' : st'.Valid :=
      hv.with_same_pages rfl rfl rfl rfl rfl hv.tailCount_lt hv.tailHead_lt
        (fun s t ht => by
          have h1 : st'.tailRes s (st'.ringSlot s t) < 8 * st'.pageSize := by
            rw [hres_eq s t ht]
            split_ifs <;> first
              | exact Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 8) hv.pageSize_pos)
              | exact hv.tailRes_lt s t ht
          have h2 : st'.tailPhys s t < st'.totalItems := by
            change st'.tailPhys s t < st.totalItems
            rw [htp_formula s t ht]
            grind [hv.tail_lt s t ht]
          exact ⟨h1, h2, swap2_inv hr_ne (hv.owner_tail s t ht)
            (hmatch hp₁_lo hp₁_hi ht) (hmatch hp₂_lo hp₂_hi ht)⟩)
        (fun p hplo hphi => by
          have hq : st.totalPages * st.pageSize ≤ Equiv.swap p₁ p₂ p ∧
              Equiv.swap p₁ p₂ p < st.totalItems := by
            rw [Equiv.swap_apply_def]
            split_ifs <;> exact ⟨‹_›, ‹_›⟩
          obtain ⟨s, t, htp, htpp⟩ := hv.tailPhys_surj hq.1 hq.2
          exact ⟨s, t, htp, by
            rw [htp_formula s t htp, htpp, ← Equiv.swap_apply_def, Equiv.swap_apply_self]⟩)
    refine ⟨hv', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl,
      fun sw hsw => (List.mem_singleton.mp hsw) ▸ ⟨hp₁_hi, hp₂_hi⟩,
      htp_formula, fun arr s idx hidx => ?_⟩
    unfold virtAt toPhys toPhysWith
    dsimp only [st', swapTailSlotsState]
    split_ifs with hlt
    · exact PhysSwap.apply_of_ne ⟨p₁, p₂⟩ arr
        (Nat.ne_of_lt ((hv.fullSlot_lt hlt).trans_le hp₁_lo))
        (Nat.ne_of_lt ((hv.fullSlot_lt hlt).trans_le hp₂_lo))
    · change (⟨p₁, p₂⟩ : PhysSwap).apply arr (st'.tailPhys s _) = _
      rw [htp_formula s _ (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) hidx),
        PhysSwap.apply_eq_swap, ← Equiv.swap_apply_def, Equiv.swap_apply_self]

/-- Launching a fresh background job leaves every virtual-to-physical coordinate unchanged. -/
theorem maybeStartJob_toPhys (st : PagePairState) (side : Bool) (idx : ℕ) :
    (maybeStartJob st).toPhys side idx = st.toPhys side idx := by
  rcases st.maybeStartJob_cases with ⟨h, _⟩ | ⟨s, j, hj, hs, h⟩
  · rw [h]
  · rw [h]
    unfold startSideJob at hs
    have hcases : j = .promote s 0 ∨ j = .demoteBuild s 0 ∨ j = .demoteSwap s 0 := by
      split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> simp [hs]
    unfold toPhys toPhysWith tailPhys ringSlot effPage totalPages
    rw [hj]
    rcases hcases with rfl | rfl | rfl <;> simp

/-- Launching a pending job from an idle `Valid` state with `32 ≤ B` and
`16 * st.phi ≤ 26 * B - 2` immediately yields a `WellBalanced` state. -/
theorem maybeStartJob_wellBalanced {st : PagePairState}
    (hv : st.Valid) (hB : 32 ≤ st.pageSize) (hj : st.job = .idle)
    (hphi : 16 * st.phi ≤ 26 * st.pageSize - 2) :
    st.maybeStartJob.WellBalanced := by
  rcases st.maybeStartJob_cases with ⟨h, hnone⟩ | ⟨s, j, _, hs, h⟩
  · obtain ⟨h0, h1⟩ := hnone hj
    have hdev (s : Bool) (hs : st.startSideJob s = none) :
        4 * dev st.pageSize (st.fullPages s) (st.tailCount s) ≤ 3 * st.pageSize - 1 := by
      unfold startSideJob at hs
      split_ifs at hs
      grind [dev]
    rw [h]
    exact ⟨hv, hB, by simp [JobValid, hj], Nat.zero_le 16,
      by grind [hdev false h0, hdev true h1, phi], by simp [ActiveSideBound, hj]⟩
  · rw [h]
    unfold startSideJob at hs
    split_ifs at hs with h11 h5 hlast <;> simp only [Option.some.injEq] at hs <;> subst hs
    · exact ⟨hv.with_job _, hB,
        ⟨Nat.zero_le _, by grind, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩,
        Nat.zero_le 16, by grind [remTicks, phi], by grind [ActiveSideBound, remTicks]⟩
    · exact ⟨hv.with_job _, hB,
        ⟨Nat.zero_le _, h5.1, hlast, by grind, by cases s <;> grind [phi, dev],
          fun _ hu => absurd hu (Nat.not_lt_zero _)⟩,
        Nat.zero_le 16, by grind [remTicks, phi], by grind [ActiveSideBound, remTicks]⟩
    · exact ⟨hv.with_job _, hB,
        ⟨Nat.zero_le _, h5.1, by grind [hv.page_lt s (st.fullPages s - 1) (by omega), totalPages]⟩,
        Nat.zero_le 16, by grind [remTicks, phi], by grind [ActiveSideBound, remTicks]⟩

/-- `maybeStartJob` preserves `pageSize`, `fullPages`, `tailCount`, `pageOf`, `virtLen`, and
`totalItems`. -/
theorem maybeStartJob_meta (st : PagePairState) :
    (maybeStartJob st).pageSize = st.pageSize ∧ (maybeStartJob st).fullPages = st.fullPages ∧
    (maybeStartJob st).tailCount = st.tailCount ∧ (maybeStartJob st).pageOf = st.pageOf ∧
    (maybeStartJob st).virtLen = st.virtLen ∧ (maybeStartJob st).totalItems = st.totalItems := by
  rcases st.maybeStartJob_cases with ⟨h, _⟩ | ⟨_, _, _, _, h⟩ <;>
    exact h.symm ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Transposing valid physical pages `p₁, p₂ < st.totalPages` via `swapPhysPages` preserves `Valid`,
swaps `p₁ ↔ p₂` in `pageOf`, `ownerSide`, and `ownerVp`, and matches `toPhysWith`. -/
theorem Valid.swapPhysPages_spec {st : PagePairState} (hv : st.Valid) {p₁ p₂ : ℕ}
    (hp₁ : p₁ < st.totalPages) (hp₂ : p₂ < st.totalPages) :
    let st' := st.swapPhysPages p₁ p₂
    st'.Valid ∧
    (∀ s vp, vp < st.fullPages s →
      st'.pageOf s vp =
        if st.pageOf s vp = p₁ then p₂ else if st.pageOf s vp = p₂ then p₁ else st.pageOf s vp) ∧
    st'.ownerSide p₁ = st.ownerSide p₂ ∧ st'.ownerSide p₂ = st.ownerSide p₁ ∧
    (∀ P, P ≠ p₁ → P ≠ p₂ → st'.ownerSide P = st.ownerSide P) ∧
    st'.ownerVp p₁ = st.ownerVp p₂ ∧ st'.ownerVp p₂ = st.ownerVp p₁ ∧
    (∀ P, P ≠ p₁ → P ≠ p₂ → st'.ownerVp P = st.ownerVp P) ∧
    (∀ (eff₁ eff₂ : ℕ → ℕ → ℕ),
      (∀ P < st.totalPages, ∀ off < st.pageSize, eff₁ P off = P) →
      (∀ P < st.totalPages, ∀ off < st.pageSize,
        eff₂ P off = if P = p₁ then p₂ else if P = p₂ then p₁ else P) →
      ∀ side idx, st'.toPhysWith eff₁ side idx = st.toPhysWith eff₂ side idx) := by
  dsimp only
  have hB := hv.pageSize_pos
  have hiff {p} (hp : p < st.totalPages) {s vp} (hvp : vp < st.fullPages s) :
      st.pageOf s vp = p ↔ s = st.ownerSide p ∧ vp = st.ownerVp p :=
    let ⟨hvp_p, hpo_p⟩ := hv.pageOf_owner p hp
    ⟨fun h => hv.pageOf_inj hvp hvp_p (h.trans hpo_p.symm), fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hpo_p⟩
  have hpo_sw (s : Bool) (vp : ℕ) (hvp : vp < st.fullPages s) :
      (st.swapPhysPages p₁ p₂).pageOf s vp =
        if st.pageOf s vp = p₁ then p₂ else if st.pageOf s vp = p₂ then p₁ else st.pageOf s vp :=
    swap_apply_2d (hiff hp₁ hvp) (hiff hp₂ hvp)
  have hv' : (st.swapPhysPages p₁ p₂).Valid := by
    by_cases hp_eq : p₁ = p₂
    · subst hp_eq
      obtain ⟨_, hpo₁⟩ := hv.pageOf_owner p₁ hp₁
      have hself : st.swapPhysPages p₁ p₁ = st := by
        cases st
        dsimp only [swapPhysPages] at hpo₁ ⊢
        congr 1
        · ext s vp
          grind
        · simp
        · simp
      exact hself.symm ▸ hv
    · have hop (s : Bool) (vp : ℕ) (hvp : vp < st.fullPages s) :
          (st.swapPhysPages p₁ p₂).ownerSide ((st.swapPhysPages p₁ p₂).pageOf s vp) = s ∧
            (st.swapPhysPages p₁ p₂).ownerVp ((st.swapPhysPages p₁ p₂).pageOf s vp) = vp :=
        swap2_inv hp_eq (hv.owner_pageOf s vp hvp) (hiff hp₁ hvp) (hiff hp₂ hvp)
      refine ⟨hv.pageSize_pos, hv.tailCount_lt, hv.tailHead_lt, fun s vp hvp => ?_, hop,
        fun P hP => ?_, hv.tailRes_lt, hv.tail_lt, hv.owner_tail, hv.tail_owner⟩
      · change (st.swapPhysPages p₁ p₂).pageOf s vp < st.totalPages
        grind [hv.page_lt s vp hvp, hpo_sw s vp hvp]
      · set Q := Equiv.swap p₁ p₂ P
        have hQ : Q < st.totalPages := by
          dsimp only [Q, Equiv.swap_apply_def]
          split_ifs <;> assumption
        obtain ⟨hvpQ, hpoQ⟩ := hv.pageOf_owner Q hQ
        have hP_eq : (st.swapPhysPages p₁ p₂).pageOf (st.ownerSide Q) (st.ownerVp Q) = P := by
          rw [hpo_sw _ _ hvpQ, hpoQ, ← Equiv.swap_apply_def, Equiv.swap_apply_self]
        have hinv := hop (st.ownerSide Q) (st.ownerVp Q) hvpQ
        rw [hP_eq] at hinv
        exact ⟨hinv.1.symm ▸ hinv.2.symm ▸ hvpQ, hinv.1.symm ▸ hinv.2.symm ▸ hP_eq⟩
  refine ⟨hv', hpo_sw, by grind, by grind, fun _ _ _ => by grind, by grind, by grind,
    fun _ _ _ => by grind, fun eff₁ eff₂ he₁ he₂ side idx => ?_⟩
  unfold toPhysWith
  dsimp only
  rw [show (st.swapPhysPages p₁ p₂).pageSize = st.pageSize from rfl,
    show (st.swapPhysPages p₁ p₂).fullPages = st.fullPages from rfl]
  split_ifs with hlt
  · have hvp := (Nat.div_lt_iff_lt_mul hB).mpr hlt
    rw [he₁ _ (hv'.page_lt side _ hvp) _ (Nat.mod_lt idx hB), hpo_sw side _ hvp,
      he₂ _ (hv.page_lt side _ hvp) _ (Nat.mod_lt idx hB)]
  · rfl

private theorem tickOne_promote_commit {st : PagePairState} {slack : ℕ} {s : Bool} {cur : ℕ}
    (hd : DriftInv st slack) (hj : st.job = .promote s cur) (hcur : ¬(cur < st.pageSize)) :
    let st₁ := st.commitPromoteState s
    st₁.Valid ∧ 16 * st₁.phi ≤ 24 * st.pageSize + 49 ∧
    st₁.virtLen = st.virtLen ∧ st₁.totalItems = st.totalItems ∧
    ∀ side idx, idx < st.virtLen side → st₁.toPhys side idx = st.toPhys side idx := by
  dsimp only
  have hv := hd.valid
  obtain ⟨_, hB_lt_r, hstaged⟩ := by simpa only [JobValid, hj] using hd.jobValid
  obtain rfl : cur = st.pageSize := by omega
  have htotP₁ : (st.commitPromoteState s).totalPages = st.totalPages + 1 := by
    cases s <;> grind [totalPages]
  have hring (u : Bool) (t' : ℕ) (ht' : t' < (st.commitPromoteState s).tailCount u) :
      (if u = s then st.pageSize + t' else t') < st.tailCount u ∧
      (st.commitPromoteState s).ringSlot u t' =
        st.ringSlot u (if u = s then st.pageSize + t' else t') := by
    have := ringSlot_of_shift_head (st := st) (st' := st.commitPromoteState s) (d := st.pageSize)
      rfl rfl u t'
    by_cases hs : u = s <;> grind [ringSlot]
  have htp₁_ge (side : Bool) (t' : ℕ) (ht' : t' < (st.commitPromoteState s).tailCount side) :
      (st.totalPages + 1) * st.pageSize ≤
        st.tailPhys side (if side = s then st.pageSize + t' else t') := by
    obtain ⟨ht_lt, _⟩ := hring side t' ht'
    set p := st.tailPhys side (if side = s then st.pageSize + t' else t')
    have hlo : st.totalPages * st.pageSize ≤ p := denseOfCirc_ge _ _ _
    by_contra hlt_Q1
    rw [Nat.add_mul, Nat.one_mul] at hlt_Q1
    obtain ⟨rfl, _⟩ := hv.tailPhys_inj (s₁ := s) (t₁ := p - st.totalPages * st.pageSize)
      (by omega) ht_lt ((hstaged _ (by omega)).trans (Nat.add_sub_of_le hlo))
    grind
  have htp₁_eq (side : Bool) (t' : ℕ) (ht' : t' < (st.commitPromoteState s).tailCount side) :
      (st.commitPromoteState s).tailPhys side t' =
        st.tailPhys side (if side = s then st.pageSize + t' else t') :=
    let ⟨ht_lt, hrs⟩ := hring side t' ht'
    hv.tailPhys_transfer ht_lt rfl (hrs ▸ rfl) (htotP₁.symm ▸ htp₁_ge side t' ht')
      (htotP₁.symm ▸ (hv.tail_lt side _ ht_lt).trans (hv.totalItems_lt_tailWindow.trans_le
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)))
  obtain ⟨hvirt₁, htotI₁, htoPhys⟩ := toPhys_eq_of_page_transfer (st₀ := st)
    (st₁ := st.commitPromoteState s) (P_new := st.totalPages) hv.pageSize_pos rfl
    (fun _ _ => by simp [effPage, hj]) (fun _ _ => rfl) (Function.update_self ..)
    (fun _ h => Function.update_of_ne h ..) (by omega) (Function.update_self ..)
    (fun _ h => Function.update_of_ne h ..) (by grind) (fun _ _ _ => by grind) hstaged htp₁_eq
  have hv₁ : (st.commitPromoteState s).Valid :=
    Valid.of_tail_bij hv.pageSize_pos (fun u => by grind [hv.tailCount_lt u])
      (hv.tailHead_shift_lt rfl rfl)
      (fun side vp hvp => by
        have := hv.page_lt side vp
        grind)
      (fun side vp hvp => by
        have := hv.page_lt side vp
        have := hv.owner_pageOf side vp
        grind)
      (fun P hP => if hPQ : P = st.totalPages then ⟨s, st.fullPages s, by grind, by grind⟩
        else let ⟨hvp_lt, hpo⟩ := hv.pageOf_owner P (by omega)
          ⟨st.ownerSide P, st.ownerVp P, by grind, by grind⟩)
      (fun u t' ht' => let ⟨ht, hrs⟩ := hring u t' ht'
        ⟨hrs.symm ▸ hv.tailRes_lt u _ ht, (htp₁_eq u t' ht').symm ▸ htotI₁.symm ▸ hv.tail_lt u _ ht,
          hrs.symm ▸ hv.owner_tail u _ ht⟩)
      (fun p hplo hphi_p => by
        rw [htotP₁, commitPromoteState_pageSize, Nat.add_mul, Nat.one_mul] at hplo
        obtain ⟨side, t₀, htp, htpp⟩ := hv.tailPhys_surj (by omega) (htotI₁ ▸ hphi_p)
        by_cases hs : side = s
        · subst hs
          have hge : st.pageSize ≤ t₀ := Nat.le_of_not_lt fun hlt =>
            Nat.ne_of_lt (by omega) ((hstaged t₀ hlt).symm.trans htpp)
          exact ⟨side, t₀ - st.pageSize, by grind, by
            rw [htp₁_eq side _ (by grind), ite_eq_left rfl, Nat.add_sub_of_le hge, htpp]⟩
        · exact ⟨side, t₀, by grind, by
            rw [htp₁_eq side t₀ (by grind), ite_eq_right hs, htpp]⟩)
  refine ⟨hv₁, commit_phi_le hd (by simp [hj]) (by simp [remTicks, hj]) rfl
      (fun _ h => Function.update_of_ne h ..) (fun _ h => Function.update_of_ne h ..) ?_,
    hvirt₁, htotI₁, htoPhys⟩
  have := by simpa only [ActiveSideBound, hj, remTicks] using hd.side_bound
  grind [dev]

private theorem tickOne_demoteSwap_commit {st : PagePairState} {slack : ℕ} {s : Bool} {cur : ℕ}
    (hd : DriftInv st slack) (hj : st.job = .demoteSwap s cur) (hcur : ¬(cur < st.pageSize)) :
    let st₁ := st.commitDemoteSwapState s
    DriftInv st₁ (slack - 1) ∧ st₁.virtLen = st.virtLen ∧ st₁.totalItems = st.totalItems ∧
    ∀ side idx, idx < st.virtLen side → st₁.toPhys side idx = st.toPhys side idx := by
  dsimp only
  have hv := hd.valid
  obtain ⟨_, hq_pos, _⟩ := by simpa only [JobValid, hj] using hd.jobValid
  obtain rfl : cur = st.pageSize := by omega
  have hQ_pos : 0 < st.totalPages := by cases s <;> grind [totalPages]
  obtain ⟨hv_sw, hpo_sw, _, _, _, _, _, _, htp_sw⟩ := hv.swapPhysPages_spec
    (p₂ := st.totalPages - 1) (hv.page_lt s (st.fullPages s - 1) (by omega)) (by omega)
  have hjv₁ : (st.commitDemoteSwapState s).JobValid := by
    have := by simpa only [hj, ActiveSideBound, remTicks] using hd.side_bound
    refine ⟨Nat.zero_le _, hq_pos,
      (hpo_sw s (st.fullPages s - 1) (by omega)).trans (ite_eq_left rfl),
      by grind [hd.pageSize_ge, hd.slack_le, commitDemoteSwapState, swapPhysPages],
      by cases s <;> grind [hd.phi_le, hd.pageSize_ge, hd.slack_le,
        commitDemoteSwapState, swapPhysPages, phi, dev],
      fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
  have ⟨hd₁, _, hvl₁, hti₁⟩ := hd.step_active (st' := st.commitDemoteSwapState s) (hv_sw.with_job _)
    hjv₁ rfl rfl rfl (by simp [hj]) (by simp [commitDemoteSwapState])
    (by
      dsimp only [commitDemoteSwapState, swapPhysPages]
      grind [remTicks])
    (fun h => by
      dsimp only [commitDemoteSwapState, swapPhysPages]
      grind [ActiveSideBound, remTicks])
  exact ⟨hd₁, hvl₁, hti₁, fun side idx _ => htp_sw (st.commitDemoteSwapState s).effPage st.effPage
    (fun _ _ _ _ => rfl)
    (fun P _ off hoff => by simp only [effPage, hj, hoff, hq_pos, and_self, ↓reduceIte]) side idx⟩

private theorem tickOne_demoteBuild_commit {st : PagePairState} {slack : ℕ} {s : Bool} {cur : ℕ}
    (hd : DriftInv st slack) (hj : st.job = .demoteBuild s cur) (hcur : ¬(cur < st.pageSize)) :
    let st₁ := st.commitDemoteBuildState s
    st₁.Valid ∧ 16 * st₁.phi ≤ 24 * st.pageSize + 49 ∧
    st₁.virtLen = st.virtLen ∧ st₁.totalItems = st.totalItems ∧
    ∀ side idx, idx < st.virtLen side → st₁.toPhys side idx = st.toPhys side idx := by
  dsimp only
  have hv := hd.valid
  obtain ⟨_, hq_pos, hp_last, htc_3B, _, hstaged⟩ := by simpa only [JobValid, hj] using hd.jobValid
  obtain rfl : cur = st.pageSize := by omega
  have hQ_pos : 0 < st.totalPages := by cases s <;> grind [totalPages]
  have htotP₁ : (st.commitDemoteBuildState s).totalPages = st.totalPages - 1 := by
    cases s <;> grind [totalPages]
  have hQB : (st.totalPages - 1) * st.pageSize + st.pageSize = st.totalPages * st.pageSize :=
    (Nat.add_one_mul ..).symm.trans (congrArg (· * st.pageSize) (Nat.sub_add_cancel hQ_pos))
  have htot_hi : st.totalItems < (st.totalPages - 1) * st.pageSize + 8 * st.pageSize := by
    cases s <;> grind [st.totalItems_eq, hd.phi_le, hd.slack_le, phi, dev]
  have hshift := ringSlot_of_shift_head (st := st) (st' := st.commitDemoteBuildState s)
    (d := 3 * st.pageSize) rfl rfl
  have hring_s_lt (u : ℕ) :=
    (hshift s u).trans ((ite_eq_left rfl).trans (congrArg (· % _) (Nat.add_assoc ..).symm))
  have htp₁_s_ltB (u : ℕ) (hu : u < st.pageSize) :
      (st.commitDemoteBuildState s).tailPhys s u = (st.totalPages - 1) * st.pageSize + u :=
    tailPhys_eq_of_mod ((congrArg (st.tailRes s) (hring_s_lt u)).trans (hstaged u hu).1)
      (htotP₁.symm ▸ Nat.le_add_right _ _)
      (htotP₁.symm ▸ Nat.add_lt_add_left (show u < 8 * st.pageSize by omega) _)
  have hring_old (u : Bool) (t : ℕ) :
      (st.commitDemoteBuildState s).ringSlot u (if u = s then st.pageSize + t else t) =
        st.ringSlot u t := by
    rw [hshift]
    split_ifs with hs
    · subst hs
      rw [show st.tailHead u + (3 * st.pageSize + (st.pageSize + t)) =
          st.tailHead u + t + 4 * st.pageSize by omega, Nat.add_mod_right]
      rfl
    · rfl
  have htp₁_old (u : Bool) (t : ℕ) (ht : t < st.tailCount u) :
      (st.commitDemoteBuildState s).tailPhys u (if u = s then st.pageSize + t else t) =
        st.tailPhys u t :=
    hv.tailPhys_transfer ht rfl (hring_old u t ▸ rfl)
      (htotP₁.symm ▸ (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)).trans (denseOfCirc_ge _ _ _))
      (htotP₁.symm ▸ (hv.tail_lt u t ht).trans htot_hi)
  obtain ⟨hvirt_rev, htotI_rev, htoPhys_rev⟩ := toPhys_eq_of_page_transfer
    (st₀ := st.commitDemoteBuildState s) (st₁ := st) hv.pageSize_pos rfl (fun _ _ => rfl)
    (fun _ _ => by simp [effPage, hj]) (by grind) (fun _ h => (Function.update_of_ne h ..).symm)
    (by grind) (by grind) (fun _ h => (Function.update_of_ne h ..).symm) (by grind)
    (fun _ _ _ => rfl) htp₁_s_ltB (fun u t ht => (htp₁_old u t ht).symm)
  have hvp_old {u vp} (hvp : vp < (st.commitDemoteBuildState s).fullPages u) :
      vp < st.fullPages u := by grind
  have hv₁ : (st.commitDemoteBuildState s).Valid :=
    Valid.of_tail_bij hv.pageSize_pos (fun u => by grind [hv.tailCount_lt u])
      (hv.tailHead_shift_lt rfl rfl)
      (fun u vp hvp => htotP₁.symm ▸ Nat.lt_of_le_of_ne
        (Nat.le_sub_one_of_lt (hv.page_lt u vp (hvp_old hvp))) fun heq => by
          obtain ⟨rfl, _⟩ := hv.pageOf_inj (hvp_old hvp) (by omega) (heq.trans hp_last.symm)
          grind)
      (fun _ _ hvp => hv.owner_pageOf _ _ (hvp_old hvp))
      (fun P hP => let ⟨hvpP, hpoP⟩ := hv.pageOf_owner P (by omega)
        ⟨_, _, if hc : st.ownerSide P = s ∧ st.ownerVp P = st.fullPages s - 1 then
          absurd ((hc.1 ▸ hc.2 ▸ hpoP).symm.trans hp_last) (by omega) else by grind, hpoP⟩)
      (fun u t' ht' => by
        by_cases hc : u = s ∧ t' < st.pageSize
        · obtain ⟨rfl, hlt⟩ := hc
          have ⟨h1, h2, h3⟩ := hstaged t' hlt
          have hr : (st.commitDemoteBuildState u).tailRes u
              ((st.commitDemoteBuildState u).ringSlot u t') = _ :=
            (congrArg (st.tailRes u) (hring_s_lt t')).trans h1
          exact ⟨hr.symm ▸ Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 8) hv.pageSize_pos),
            by grind [htp₁_s_ltB t' hlt, st.totalItems_eq], hr.symm ▸ h2,
            (hr.symm ▸ h3).trans (hring_s_lt t').symm⟩
        · obtain ⟨t, ht, rfl⟩ : ∃ t < st.tailCount u, (if u = s then st.pageSize + t else t) = t' :=
            if hs : u = s then ⟨t' - st.pageSize, by grind, by grind⟩ else ⟨t', by grind, by grind⟩
          exact ⟨(hring_old u t).symm ▸ hv.tailRes_lt u t ht,
            (htp₁_old u t ht).symm ▸ htotI_rev ▸ hv.tail_lt u t ht,
            (hring_old u t).symm ▸ hv.owner_tail u t ht⟩)
      (fun p hplo hphi_p => by
        rw [htotP₁, commitDemoteBuildState_pageSize] at hplo
        by_cases hp_ltQ : p < st.totalPages * st.pageSize
        · exact ⟨s, p - (st.totalPages - 1) * st.pageSize, by grind,
            (htp₁_s_ltB _ (by omega)).trans (Nat.add_sub_of_le hplo)⟩
        · obtain ⟨u, t₀, htp, htpp⟩ := hv.tailPhys_surj (by omega) (htotI_rev ▸ hphi_p)
          exact ⟨u, if u = s then st.pageSize + t₀ else t₀, by grind,
            (htp₁_old u t₀ htp).trans htpp⟩)
  refine ⟨hv₁, commit_phi_le hd (by simp [hj]) (by simp [remTicks, hj]) rfl
      (fun _ h => Function.update_of_ne h ..) (fun _ h => Function.update_of_ne h ..) ?_,
    hvirt_rev.symm, htotI_rev.symm,
    fun side idx hidx => (htoPhys_rev side idx (hvirt_rev ▸ hidx)).symm⟩
  have := by simpa only [ActiveSideBound, hj, remTicks] using hd.side_bound
  grind [dev]

private theorem tick_noSwap_post {st st₁ : PagePairState} {slack : ℕ}
    (hd₁ : DriftInv st₁ (slack - 1)) (hps₁ : st₁.pageSize = st.pageSize)
    (hvl₁ : st₁.virtLen = st.virtLen) (hti₁ : st₁.totalItems = st.totalItems)
    (htp₁ : ∀ side idx, idx < st.virtLen side → st₁.toPhys side idx = st.toPhys side idx) :
    DriftInv st₁ (slack - 1) ∧ st₁.pageSize = st.pageSize ∧ st₁.virtLen = st.virtLen ∧
    st₁.totalItems = st.totalItems ∧ ([] : List PhysSwap).length ≤ 1 ∧
    (∀ sw ∈ ([] : List PhysSwap), sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < st.virtLen side →
      st₁.virtAt (applySwaps [] arr) side idx = st.virtAt arr side idx) :=
  ⟨hd₁, hps₁, hvl₁, hti₁, Nat.zero_le 1, by simp,
    fun arr side idx hidx => by simp only [applySwaps_nil, virtAt, htp₁ side idx hidx]⟩

private theorem tick_commit_to_driftInv {st st₁ : PagePairState} {slack : ℕ}
    (hslack : slack ≤ 16) (hB32 : 32 ≤ st.pageSize) (hps₁ : st₁.pageSize = st.pageSize)
    (hj₁ : st₁.job = .idle) (hv₁ : st₁.Valid) (hphi₁ : 16 * st₁.phi ≤ 24 * st.pageSize + 49)
    (hvl₁ : st₁.virtLen = st.virtLen) (hti₁ : st₁.totalItems = st.totalItems)
    (htp₁ : ∀ side idx, idx < st.virtLen side → st₁.toPhys side idx = st.toPhys side idx) :
    DriftInv st₁.maybeStartJob (slack - 1) ∧ st₁.maybeStartJob.pageSize = st.pageSize ∧
    st₁.maybeStartJob.virtLen = st.virtLen ∧ st₁.maybeStartJob.totalItems = st.totalItems ∧
    ([] : List PhysSwap).length ≤ 1 ∧
    (∀ sw ∈ ([] : List PhysSwap), sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < st.virtLen side →
      st₁.maybeStartJob.virtAt (applySwaps [] arr) side idx = st.virtAt arr side idx) := by
  have hd_ms := maybeStartJob_wellBalanced hv₁ (hps₁ ▸ hB32) hj₁ (hps₁.symm ▸ by omega)
  obtain ⟨hps_m, _, _, _, hvl_m, hti_m⟩ := maybeStartJob_meta st₁
  exact tick_noSwap_post (hd_ms.mono (Nat.zero_le _) (by omega)) (hps_m.trans hps₁)
    (hvl_m.trans hvl₁) (hti_m.trans hti₁)
    (fun side idx hidx => (maybeStartJob_toPhys st₁ side idx).trans (htp₁ side idx hidx))

private theorem tickOne_promote_step {st : PagePairState} {slack : ℕ} {s : Bool} {cur : ℕ}
    (hd : DriftInv st slack) (hj : st.job = .promote s cur) (hcur : cur < st.pageSize) :
    let res := st.swapTailSlots (st.tailPhys s cur) (st.totalPages * st.pageSize + cur)
    let st₂ : PagePairState := { res.1 with job := .promote s (cur + 1) }
    DriftInv st₂ (slack - 1) ∧ st₂.pageSize = st.pageSize ∧ st₂.virtLen = st.virtLen ∧
    st₂.totalItems = st.totalItems ∧ res.2.length ≤ 1 ∧
    (∀ sw ∈ res.2, sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < st.virtLen side →
      st₂.virtAt (applySwaps res.2 arr) side idx = st.virtAt arr side idx) := by
  intro res st₂
  have hv := hd.valid
  obtain ⟨_, hB_lt_r, hstaged⟩ := by simpa only [JobValid, hj] using hd.jobValid
  obtain ⟨hv1, hps1, hfp1, htc1, _, _, _, _, hj1, hsw_len, hsw_lt, htp_f, hvirt_sw⟩ :=
    swapTailSlots_spec hv (p₁ := st.tailPhys s cur) (p₂ := st.totalPages * st.pageSize + cur)
      (denseOfCirc_ge _ _ _) (hv.tail_lt s cur (by omega)) (Nat.le_add_right _ _)
      (by cases s <;> grind [st.totalItems_eq])
  have htotP1 : res.1.totalPages = st.totalPages := by grind [totalPages]
  have hjv₂ : st₂.JobValid := by
    refine ⟨by grind, by grind, fun u hu => ?_⟩
    change res.1.tailPhys s u = res.1.totalPages * res.1.pageSize + u
    rw [htp_f s u (by omega), htotP1, hps1]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu) with rfl | hlt
    · simp
    · have hne1 : st.tailPhys s u ≠ st.tailPhys s cur := fun heq =>
        Nat.ne_of_lt hlt (hv.tailPhys_inj (by omega) (by omega) heq).2
      grind [hstaged u hlt]
  have ⟨hd₂, hps₂, hvl₂, hti₂⟩ := hd.step_active (st' := st₂) (hv1.with_job _) hjv₂ hps1 hfp1 htc1
    (by simp [hj]) (by rintro ⟨⟩)
    (by grind [remTicks]) (fun h => by grind [ActiveSideBound, remTicks])
  refine ⟨hd₂, hps₂, hvl₂, hti₂, hsw_len, hsw_lt, fun arr side idx hidx => ?_⟩
  have htp_eq : st₂.toPhys side idx = res.1.toPhys side idx := by
    unfold toPhys toPhysWith effPage
    dsimp only [st₂]
    rw [hj1, hj]
    rfl
  simpa only [virtAt, htp_eq] using hvirt_sw arr side idx hidx

private theorem tickOne_demoteSwap_step {st : PagePairState} {slack : ℕ} {s : Bool} {cur : ℕ}
    (hd : DriftInv st slack) (hj : st.job = .demoteSwap s cur) (hcur : cur < st.pageSize) :
    let P_dem := st.pageOf s (st.fullPages s - 1)
    let P_last := st.totalPages - 1
    let st₂ : PagePairState := { st with job := .demoteSwap s (cur + 1) }
    let sws : List PhysSwap := [⟨P_dem * st.pageSize + cur, P_last * st.pageSize + cur⟩]
    DriftInv st₂ (slack - 1) ∧ sws.length ≤ 1 ∧
    (∀ sw ∈ sws, sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < st.virtLen side →
      st₂.virtAt (applySwaps sws arr) side idx = st.virtAt arr side idx) := by
  intro P_dem P_last st₂ sws
  have hv := hd.valid
  obtain ⟨_, hq_pos, hP_lt⟩ := by simpa only [JobValid, hj] using hd.jobValid
  have hQ_pos : 0 < st.totalPages := by cases s <;> grind [totalPages]
  obtain ⟨hsw_lt, hvirt⟩ := st.pageSwapSlot_virtAt st.effPage st₂.effPage
    (by omega : P_dem < st.totalPages) (by omega : P_last < st.totalPages) hcur
    (fun P => by simp only [effPage, hj, Nat.lt_irrefl, false_and, ↓reduceIte])
    (fun P => by
      dsimp only [st₂, effPage, P_dem, P_last]
      simp only [Nat.lt_succ_self, hq_pos, and_self, ↓reduceIte]
      rfl)
    (fun P off hoff => by
      dsimp only [st₂, effPage]
      rw [hj]
      have hlt_iff : off < cur + 1 ↔ off < cur := by omega
      simp only [hlt_iff]
      rfl)
  have ⟨hd₂, _, _, _⟩ := hd.step_active (st' := st₂) (hv.with_job _)
    ⟨show cur + 1 ≤ st.pageSize by omega, hq_pos, hP_lt⟩ rfl rfl rfl (by simp [hj]) (by rintro ⟨⟩)
    (by grind [remTicks]) (fun h => by grind [ActiveSideBound, remTicks])
  exact ⟨hd₂, le_rfl, fun sw hsw => (List.mem_singleton.mp hsw) ▸ hsw_lt,
    fun arr side idx _ => hvirt arr side idx⟩

private theorem tickOne_demoteBuild_step {st : PagePairState} {slack : ℕ} {s : Bool} {cur : ℕ}
    (hd : DriftInv st slack) (hj : st.job = .demoteBuild s cur) (hcur : cur < st.pageSize) :
    let k_cur := (st.tailHead s + 3 * st.pageSize + cur) % (4 * st.pageSize)
    let res_cur := ((st.totalPages - 1) * st.pageSize + cur) % (8 * st.pageSize)
    let st₁ : PagePairState :=
      { st with
        tailRes := Function.update st.tailRes s (Function.update (st.tailRes s) k_cur res_cur)
        tailOwnerSide := Function.update st.tailOwnerSide res_cur s
        tailOwnerRing := Function.update st.tailOwnerRing res_cur k_cur
        job := .demoteBuild s (cur + 1) }
    DriftInv st₁ (slack - 1) ∧
    ∀ side idx, idx < st.virtLen side → st₁.toPhys side idx = st.toPhys side idx := by
  intro k_cur res_cur st₁
  have hv := hd.valid
  obtain ⟨_, hq_pos, hp_last, htc_3B, hts_7B, hstaged⟩ := by
    simpa only [JobValid, hj] using hd.jobValid
  obtain ⟨hk_ne_live, hres_ne_live⟩ := hv.staged_disjoint hq_pos hcur
  have htd := hv.tail_dir_write (st' := st₁) rfl rfl rfl rfl rfl rfl
    (fun t ht => hk_ne_live t (ht.trans htc_3B))
    (fun u t ht => hres_ne_live _ (denseOfCirc_ge _ _ _)
      ((hv.tail_lt u t ht).trans_le (by grind [st.totalItems_eq])))
  have hv₁ : st₁.Valid :=
    hv.with_same_pages rfl rfl rfl rfl rfl hv.tailCount_lt hv.tailHead_lt
      (fun u t ht => let ⟨h1, h2, h3, h4⟩ := htd u t ht
        ⟨h2.symm ▸ hv.tailRes_lt u t ht, h1.symm ▸ hv.tail_lt u t ht, h3, h4⟩)
      (fun p hlo hhi => let ⟨u, t, ht, hp⟩ := hv.tailPhys_surj hlo hhi
        ⟨u, t, ht, (htd u t ht).1.trans hp⟩)
  have hjv₁ : st₁.JobValid := by
    unfold JobValid
    rw [show st₁.totalPages = st.totalPages from rfl]
    dsimp only [st₁]
    refine ⟨by omega, hq_pos, hp_last, htc_3B, hts_7B, fun u hu => ?_⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu) with rfl | hlt
    · exact ⟨by grind, Function.update_self .., Function.update_self ..⟩
    · have hku_ne : (st.tailHead s + 3 * st.pageSize + u) % (4 * st.pageSize) ≠ k_cur :=
        fun heq => Nat.ne_of_lt (by omega : 3 * st.pageSize + u < 3 * st.pageSize + cur)
          (ringSlot_inj_of_lt (by omega : 3 * st.pageSize + u < 4 * st.pageSize) (by omega)
            (by simpa only [k_cur, Nat.add_assoc] using heq))
      have hru_ne : ((st.totalPages - 1) * st.pageSize + u) % (8 * st.pageSize) ≠ res_cur :=
        fun heq => Nat.ne_of_lt (by omega : (st.totalPages - 1) * st.pageSize + u <
            (st.totalPages - 1) * st.pageSize + cur)
          (mod_inj_of_range (M := 8 * st.pageSize) (L := (st.totalPages - 1) * st.pageSize)
            (Nat.le_add_right _ _) (by omega) (Nat.le_add_right _ _) (by omega) heq)
      grind [hstaged u hlt]
  have ⟨hd₁, _, _, _⟩ := hd.step_active hv₁ hjv₁ rfl rfl rfl (by simp [hj]) (by rintro ⟨⟩)
    (by grind [remTicks]) (fun h => by grind [ActiveSideBound, remTicks])
  refine ⟨hd₁, fun side idx hidx => ?_⟩
  unfold toPhys toPhysWith
  dsimp only [st₁]
  split_ifs
  · simp [effPage, hj]
  · exact (htd side _ (by grind [virtLen])).1

/-- Single background `tick` decreases `DriftInv` slack by `1`, emits `≤ 1` swap in
`[0, st.totalItems)`, and preserves `pageSize`, `virtLen`, `totalItems`, and `virtAt`. -/
theorem tick_driftInv {st : PagePairState} {slack : ℕ} (hd : DriftInv st slack) :
    let res := st.tick
    let st' := res.1
    let sws := res.2
    DriftInv st' (slack - 1) ∧ st'.pageSize = st.pageSize ∧ st'.virtLen = st.virtLen ∧
    st'.totalItems = st.totalItems ∧ sws.length ≤ 1 ∧
    (∀ sw ∈ sws, sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < st.virtLen side →
      st'.virtAt (applySwaps sws arr) side idx = st.virtAt arr side idx) := by
  dsimp only
  unfold tick tickOne
  cases hj : st.job with
  | idle =>
    have hp := by simpa only [hj, ↓reduceIte] using hd.pot_bound
    exact tick_commit_to_driftInv hd.slack_le hd.pageSize_ge rfl hj hd.valid
      (by grind [hd.pageSize_ge]) rfl rfl (fun _ _ _ => rfl)
  | promote s cur =>
    dsimp only
    split_ifs with hcur
    · exact tickOne_promote_step hd hj hcur
    · obtain ⟨hv1, hphi1, hvl1, hti1, htp1⟩ := tickOne_promote_commit hd hj hcur
      exact tick_commit_to_driftInv hd.slack_le hd.pageSize_ge rfl rfl hv1 hphi1 hvl1 hti1 htp1
  | demoteSwap s cur =>
    dsimp only
    split_ifs with hcur
    · obtain ⟨hd2, hlen, hsw, hvirt⟩ := tickOne_demoteSwap_step hd hj hcur
      exact ⟨hd2, rfl, rfl, rfl, hlen, hsw, hvirt⟩
    · obtain ⟨hd1, hvl1, hti1, htp1⟩ := tickOne_demoteSwap_commit hd hj hcur
      exact tick_noSwap_post hd1 rfl hvl1 hti1 htp1
  | demoteBuild s cur =>
    dsimp only
    split_ifs with hcur
    · obtain ⟨hd1, htp1⟩ := tickOne_demoteBuild_step hd hj hcur
      exact tick_noSwap_post hd1 rfl rfl rfl htp1
    · obtain ⟨hv1, hphi1, hvl1, hti1, htp1⟩ := tickOne_demoteBuild_commit hd hj hcur
      exact tick_commit_to_driftInv hd.slack_le hd.pageSize_ge rfl rfl hv1 hphi1 hvl1 hti1 htp1

/-- Bounded-drift invariant preservation, swap bound (`≤ k`), and virtual-array preservation
across `k` iterated `tick` steps. -/
theorem iterTicks_driftInv (k : ℕ) {st : PagePairState} {slack : ℕ}
    (hd : DriftInv st slack) :
    let res := iterSwaps tick k st
    let st' := res.1
    let sws := res.2
    DriftInv st' (slack - k) ∧ st'.pageSize = st.pageSize ∧ st'.virtLen = st.virtLen ∧
    st'.totalItems = st.totalItems ∧ sws.length ≤ k ∧
    (∀ sw ∈ sws, sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < st.virtLen side →
      st'.virtAt (applySwaps sws arr) side idx = st.virtAt arr side idx) := by
  simpa only [Nat.pred_iterate] using iterSwaps_spec tick DriftInv Nat.pred
    PagePairState.pageSize PagePairState.virtLen PagePairState.totalItems
    (fun s arr side idx => s.virtAt arr side idx) (fun h => tick_driftInv h) k hd

end Cslib.DataStructure.WordRAM.Resizable.PagePairState
