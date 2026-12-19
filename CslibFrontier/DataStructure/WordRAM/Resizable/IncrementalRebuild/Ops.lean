/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild.Tick
import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild.Internal

/-!
# Deamortized Virtual Append and Pop-Back Operations for `PagePairState`

Encapsulated raw and deamortized virtual-array mutations (`rawAppend`, `stepAppend`, `rawPopBack`,
`stepPopBack`) and their `Valid`, `DriftInv`, `WellBalanced`, bounded-swap (`≤ 16` / `≤ 17`), and
`virtAt` preservation contracts.
-/

public section

namespace Cslib.DataStructure.WordRAM.Resizable.PagePairState

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable

/-- Raw tail append allocating physical slot `st.totalItems` to `(side, st.virtLen side)` (`0`
physical swaps). -/
def rawAppend (st : PagePairState) (side : Bool) : PagePairState :=
  { st with
    tailCount := Function.update st.tailCount side (st.tailCount side + 1)
    tailRes := Function.update st.tailRes side
      (Function.update (st.tailRes side) (st.ringSlot side (st.tailCount side))
        (st.totalItems % (8 * st.pageSize)))
    tailOwnerSide := Function.update st.tailOwnerSide (st.totalItems % (8 * st.pageSize)) side
    tailOwnerRing := Function.update st.tailOwnerRing (st.totalItems % (8 * st.pageSize))
      (st.ringSlot side (st.tailCount side)) }

@[local grind =] private theorem rawAppend_pageSize (st : PagePairState) (s : Bool) :
    (st.rawAppend s).pageSize = st.pageSize := rfl
@[local grind =] private theorem rawAppend_ringSlot (st : PagePairState) (s u : Bool) (t : ℕ) :
    (st.rawAppend s).ringSlot u t = st.ringSlot u t := rfl
@[local grind =] private theorem rawAppend_tailCount (st : PagePairState) (s u : Bool) :
    (st.rawAppend s).tailCount u = if u = s then st.tailCount s + 1 else st.tailCount u :=
  Function.update_apply ..
@[local grind =] private theorem rawAppend_tailRes (st : PagePairState) (s u : Bool) (k : ℕ) :
    (st.rawAppend s).tailRes u k =
      if u = s ∧ k = st.ringSlot s (st.tailCount s) then st.totalItems % (8 * st.pageSize)
      else st.tailRes u k := update2_apply_eq ..
@[local grind =] private theorem rawAppend_tailOwnerSide (st : PagePairState) (s : Bool) (r : ℕ) :
    (st.rawAppend s).tailOwnerSide r =
      if r = st.totalItems % (8 * st.pageSize) then s else st.tailOwnerSide r :=
  Function.update_apply ..
@[local grind =] private theorem rawAppend_tailOwnerRing (st : PagePairState) (s : Bool) (r : ℕ) :
    (st.rawAppend s).tailOwnerRing r =
      if r = st.totalItems % (8 * st.pageSize) then st.ringSlot s (st.tailCount s)
      else st.tailOwnerRing r := Function.update_apply ..

/-- Deamortized virtual append allocating `st.totalItems` and running `16` ticks (`≤ 16` swaps). -/
def stepAppend (st : PagePairState) (side : Bool) : PagePairState × List PhysSwap :=
  iterSwaps tick 16 ((st.rawAppend side).maybeStartJob)

/-- Raw tail pop removing `(side, st.virtLen side - 1)` and freeing `st.totalItems - 1` (`≤ 1`
swap). -/
def rawPopBack (st : PagePairState) (side : Bool) : PagePairState × List PhysSwap :=
  let r_s := st.tailCount side
  let res := st.swapTailSlots (st.tailPhys side (r_s - 1)) (st.totalItems - 1)
  ({ res.1 with tailCount := Function.update res.1.tailCount side (r_s - 1) }, res.2)

/-- Deamortized virtual popBack freeing `st.totalItems - 1` and running `16` ticks (`≤ 17`
swaps). -/
def stepPopBack (st : PagePairState) (side : Bool) : PagePairState × List PhysSwap :=
  let res₀ := st.rawPopBack side
  let res₁ := iterSwaps tick 16 res₀.1.maybeStartJob
  (res₁.1, res₀.2 ++ res₁.2)

/-- Explicit field update for `PagePairState.rawAppend`. -/
theorem rawAppend_eq (st : PagePairState) (side : Bool) :
    let B := st.pageSize
    let r_s := st.tailCount side
    let k_new := st.ringSlot side r_s
    let res_new := st.totalItems % (8 * B)
    st.rawAppend side =
      { st with
        tailCount := Function.update st.tailCount side (r_s + 1)
        tailRes := fun s k => if s = side ∧ k = k_new then res_new else st.tailRes s k
        tailOwnerSide := Function.update st.tailOwnerSide res_new side
        tailOwnerRing := Function.update st.tailOwnerRing res_new k_new } := by
  unfold rawAppend
  dsimp only
  rw [PagePairState.mk.injEq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  ext s k
  grind

/-- Definitional unfolding of `PagePairState.stepAppend`. -/
theorem stepAppend_eq (st : PagePairState) (side : Bool) :
    st.stepAppend side = iterSwaps tick 16 ((st.rawAppend side).maybeStartJob) := by
  unfold stepAppend
  rfl

/-- Definitional unfolding of `PagePairState.rawPopBack`. -/
theorem rawPopBack_eq (st : PagePairState) (side : Bool) :
    st.rawPopBack side =
      let r_s := st.tailCount side
      let res := st.swapTailSlots (st.tailPhys side (r_s - 1)) (st.totalItems - 1)
      ({ res.1 with tailCount := Function.update res.1.tailCount side (r_s - 1) }, res.2) := by
  unfold rawPopBack
  rfl

/-- Definitional unfolding of `PagePairState.stepPopBack`. -/
theorem stepPopBack_eq (st : PagePairState) (side : Bool) :
    st.stepPopBack side =
      let res₀ := st.rawPopBack side
      let res₁ := iterSwaps tick 16 res₀.1.maybeStartJob
      (res₁.1, res₀.2 ++ res₁.2) := by
  unfold stepPopBack
  rfl

private theorem swapTailSlots_preserves_staged {st : PagePairState} (hv : st.Valid) {p₁ p₂ : ℕ}
    (hsw_b : ∀ sw ∈ (st.swapTailSlots p₁ p₂).2,
      st.totalPages * st.pageSize ≤ sw.p₁ ∧ sw.p₁ < st.totalItems ∧
      st.totalPages * st.pageSize ≤ sw.p₂ ∧ sw.p₂ < st.totalItems)
    {s : Bool} {k res : ℕ}
    (hk_ne : ∀ t < st.tailCount s, st.ringSlot s t ≠ k)
    (hres_ne : ∀ p, st.totalPages * st.pageSize ≤ p → p < st.totalItems →
      p % (8 * st.pageSize) ≠ res) :
    let st' := (st.swapTailSlots p₁ p₂).1
    st'.tailRes s k = st.tailRes s k ∧ st'.tailOwnerSide res = st.tailOwnerSide res ∧
    st'.tailOwnerRing res = st.tailOwnerRing res := by
  dsimp only
  by_cases hp_eq : p₁ = p₂
  · subst hp_eq
    simp [swapTailSlots_self]
  · have hsw := st.swapTailSlots_of_ne hp_eq
    have hmem : (⟨p₁, p₂⟩ : PhysSwap) ∈ (st.swapTailSlots p₁ p₂).2 := by
      rw [hsw]
      exact List.mem_singleton_self _
    obtain ⟨hp₁_lo, hp₁_hi, hp₂_lo, hp₂_hi⟩ := hsw_b ⟨p₁, p₂⟩ hmem
    have hc {p} (hlo : st.totalPages * st.pageSize ≤ p) (hhi : p < st.totalItems)
        (h : s = st.tailOwnerSide (p % (8 * st.pageSize)) ∧
          k = st.tailOwnerRing (p % (8 * st.pageSize))) : False :=
      let ⟨t, ht, hrs, _, _⟩ := hv.tail_of_owner hlo hhi h.1 h.2
      hk_ne t ht hrs
    rw [hsw]
    dsimp only
    exact ⟨by grind [hc hp₁_lo hp₁_hi, hc hp₂_lo hp₂_hi],
      by grind [hres_ne p₁ hp₁_lo hp₁_hi, hres_ne p₂ hp₂_lo hp₂_hi],
      by grind [hres_ne p₁ hp₁_lo hp₁_hi, hres_ne p₂ hp₂_lo hp₂_hi]⟩

private theorem driftInv_of_single_side_tail_step {st st_r : PagePairState} {side : Bool}
    (hw : st.WellBalanced) (hv_r : st_r.Valid)
    (hps : st_r.pageSize = st.pageSize) (hfp : st_r.fullPages = st.fullPages)
    (hth : st_r.tailHead = st.tailHead) (hpo : st_r.pageOf = st.pageOf) (hj : st_r.job = st.job)
    (htc_side : st_r.tailCount side ≤ st.tailCount side + 1 ∧
      st.tailCount side ≤ st_r.tailCount side + 1)
    (htc_other : ∀ s ≠ side, st_r.tailCount s = st.tailCount s)
    (hprom : ∀ s cur, st.job = .promote s cur → ∀ u < cur, st_r.tailPhys s u = st.tailPhys s u)
    (hdemB : ∀ s cur, st.job = .demoteBuild s cur → ∀ u < cur,
      let k := (st.tailHead s + 3 * st.pageSize + u) % (4 * st.pageSize)
      let res := ((st.totalPages - 1) * st.pageSize + u) % (8 * st.pageSize)
      st_r.tailRes s k = st.tailRes s k ∧ st_r.tailOwnerSide res = st.tailOwnerSide res ∧
      st_r.tailOwnerRing res = st.tailOwnerRing res) :
    DriftInv st_r.maybeStartJob 16 := by
  have htotP : st_r.totalPages = st.totalPages := by grind [totalPages]
  have hphi_r := phi_le_succ_of_tailCount_step hps hfp htc_side htc_other
  have htc_delta (s : Bool) : st_r.tailCount s ≤ st.tailCount s + 1 ∧
      st.tailCount s ≤ st_r.tailCount s + 1 := by by_cases hs : s = side <;> grind
  have hB32 := hw.pageSize_ge
  have hp := hw.pot_bound
  by_cases hne : st.job = .idle
  · simp only [hne, ↓reduceIte] at hp
    exact (maybeStartJob_wellBalanced hv_r (hps ▸ hB32) (hj.trans hne) (hps.symm ▸ by omega)).mono
      (Nat.zero_le 16) le_rfl
  · rw [maybeStartJob_of_ne_idle (hj.symm ▸ hne)]
    have hrem : st_r.remTicks = st.remTicks := by grind [remTicks]
    have hs_b := hw.side_bound
    have hjv := hw.jobValid
    have hjv_r : st_r.JobValid := by
      unfold JobValid at hjv ⊢
      rw [hj]
      cases hj0 : st.job with
      | idle => exact absurd hj0 hne
      | promote s cur =>
        rw [hj0] at hjv
        simp only [ActiveSideBound, hj0, remTicks] at hs_b
        exact ⟨by grind [htc_delta s], by grind [htc_delta s], fun u hu => by
          rw [hprom s cur hj0 u hu, htotP, hps]
          exact hjv.2.2 u hu⟩
      | demoteSwap s cur =>
        rw [hj0] at hjv
        simpa only [hps, hfp, hpo, htotP] using hjv
      | demoteBuild s cur =>
        rw [hj0] at hjv
        simp only [ActiveSideBound, hj0, remTicks] at hs_b
        exact ⟨by omega, by grind, by grind, by grind [htc_delta s],
          by grind [hw.tailSum_le, htc_delta false, htc_delta true],
          fun u hu => by grind [hjv.2.2.2.2.2 u hu, hdemB s cur hj0 u hu]⟩
    refine ⟨hv_r, hps ▸ hB32, hjv_r, le_rfl, by grind, ?_⟩
    unfold ActiveSideBound at hs_b ⊢
    rw [hj, hrem, hps]
    cases hj0 : st.job with
    | idle => exact absurd hj0 hne
    | promote s _ | demoteSwap s _ | demoteBuild s _ =>
      simp only [hj0] at hs_b
      grind [htc_delta s]

/-- `rawAppend` on a `Valid` state with room in `side`'s tail (`st.tailCount side + 1 < 4 * B`)
preserves `Valid` and non-tail metadata, increments `tailCount side`, `virtLen side`, and
`totalItems` by `1`, raises `phi` by `≤ 1`, and maps the new tail slot to `st.totalItems`. -/
theorem rawAppend_valid_spec {st : PagePairState} (hv : st.Valid) {side : Bool}
    (htc : st.tailCount side + 1 < 4 * st.pageSize) :
    let st_r := st.rawAppend side
    st_r.Valid ∧ st_r.phi ≤ st.phi + 1 ∧ st_r.pageSize = st.pageSize ∧
    st_r.fullPages = st.fullPages ∧ st_r.tailCount side = st.tailCount side + 1 ∧
    (∀ s ≠ side, st_r.tailCount s = st.tailCount s) ∧
    st_r.pageOf = st.pageOf ∧ st_r.job = st.job ∧
    st_r.virtLen side = st.virtLen side + 1 ∧ (∀ s ≠ side, st_r.virtLen s = st.virtLen s) ∧
    st_r.totalItems = st.totalItems + 1 ∧
    st_r.tailPhys side (st.tailCount side) = st.totalItems ∧
    (∀ s t, t < st.tailCount s → st_r.tailPhys s t = st.tailPhys s t) := by
  dsimp only
  have htc_r_side : (st.rawAppend side).tailCount side = st.tailCount side + 1 :=
    Function.update_self ..
  have htc_r_other (s : Bool) (hs : s ≠ side) : (st.rawAppend side).tailCount s = st.tailCount s :=
    Function.update_of_ne hs ..
  obtain ⟨hvl_r_other, hvl_s_eq, hti_s_eq⟩ :=
    virtLen_totalItems_of_tailCount_step (st := st) (st' := st.rawAppend side) rfl rfl htc_r_other
  have hti_r : (st.rawAppend side).totalItems = st.totalItems + 1 := by omega
  have htot_lo : st.totalPages * st.pageSize ≤ st.totalItems := by grind [st.totalItems_eq]
  have htot_hi8 := hv.totalItems_lt_tailWindow
  have htd := hv.tail_dir_write (st' := st.rawAppend side) rfl rfl rfl rfl rfl rfl
    (fun t ht heq =>
      Nat.ne_of_lt ht (ringSlot_inj_of_lt (by omega : t < 4 * st.pageSize) (by omega) heq))
    (fun u t ht heq => Nat.ne_of_lt (hv.tail_lt u t ht)
      (mod_inj_of_range (denseOfCirc_ge _ _ _) ((hv.tail_lt u t ht).trans htot_hi8)
        htot_lo htot_hi8 heq))
  have htp_r_new : (st.rawAppend side).tailPhys side (st.tailCount side) = st.totalItems :=
    tailPhys_eq_of_mod (by grind) htot_lo htot_hi8
  have hv_r : (st.rawAppend side).Valid :=
    hv.with_same_pages rfl rfl rfl rfl rfl (fun s => by grind [hv.tailCount_lt s]) hv.tailHead_lt
      (fun s t ht => by
        by_cases hc : s = side ∧ t = st.tailCount side
        · obtain ⟨rfl, rfl⟩ := hc
          have hres : (st.rawAppend s).tailRes s ((st.rawAppend s).ringSlot s (st.tailCount s)) =
              st.totalItems % (8 * st.pageSize) := by grind
          exact ⟨hres.symm ▸ Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 8) hv.pageSize_pos),
            htp_r_new.symm ▸ hti_r.symm ▸ Nat.lt_succ_self _, by grind, by grind⟩
        · have ht' : t < st.tailCount s := by grind
          obtain ⟨h1, h2, h3, h4⟩ := htd s t ht'
          exact ⟨h2.symm ▸ hv.tailRes_lt s t ht',
            h1.symm ▸ hti_r.symm ▸ (hv.tail_lt s t ht').trans (Nat.lt_succ_self _), h3, h4⟩)
      (fun p hlo hhi => by
        rw [hti_r] at hhi
        by_cases hp_eq : p = st.totalItems
        · exact ⟨side, st.tailCount side, by grind, hp_eq ▸ htp_r_new⟩
        · obtain ⟨s, t, htp, htpp⟩ := hv.tailPhys_surj hlo (by omega)
          exact ⟨s, t, by grind, (htd s t htp).1.trans htpp⟩)
  exact ⟨hv_r, phi_le_succ_of_tailCount_step rfl rfl (by omega) htc_r_other, rfl, rfl,
    htc_r_side, htc_r_other, rfl, rfl, by omega, hvl_r_other, hti_r, htp_r_new,
    fun s t ht => (htd s t ht).1⟩

/-- `rawAppend side` preserves `toPhysWith` on all existing virtual coordinates and maps
`(side, st.virtLen side)` to physical slot `st.totalItems`. -/
theorem Valid.rawAppend_toPhysWith {st : PagePairState} (hv : st.Valid) {side : Bool}
    (hr_lt : st.tailCount side + 1 < 4 * st.pageSize) (eff₁ eff₂ : ℕ → ℕ → ℕ)
    (heff : ∀ P < st.totalPages, ∀ off < st.pageSize, eff₁ P off = eff₂ P off)
    (s : Bool) (idx : ℕ) (hidx : idx < (st.rawAppend side).virtLen s) :
    (st.rawAppend side).toPhysWith eff₁ s idx =
      if s = side ∧ idx = st.virtLen side then st.totalItems
      else st.toPhysWith eff₂ s idx := by
  obtain ⟨_, _, hps_r, hfp_r, _, _, hpo_r, _, hvl_s, hvl_o, _, htp_new, htp_old⟩ :=
    rawAppend_valid_spec hv hr_lt
  by_cases hc : s = side ∧ idx = st.virtLen side
  · obtain ⟨rfl, rfl⟩ := hc
    rw [ite_eq_left ⟨rfl, rfl⟩]
    unfold toPhysWith
    dsimp only
    rw [hfp_r, hps_r, ite_eq_right (by grind [virtLen]),
      show st.virtLen s - st.fullPages s * st.pageSize = st.tailCount s by grind [virtLen], htp_new]
  · rw [ite_eq_right hc]
    have hidx_old : idx < st.virtLen s := by by_cases hs : s = side <;> grind
    unfold toPhysWith
    dsimp only
    rw [hfp_r, hps_r]
    split_ifs with hlt
    · rw [hpo_r, heff _ (hv.page_lt s _ ((Nat.div_lt_iff_lt_mul hv.pageSize_pos).mpr hlt)) _
        (Nat.mod_lt idx hv.pageSize_pos)]
    · exact htp_old s _ (by grind [virtLen])

/-- `rawAppend` from a `WellBalanced` state preserves `DriftInv 16` after `maybeStartJob`. -/
theorem rawAppend_driftInv {st : PagePairState} (hw : st.WellBalanced) (side : Bool) :
    let st_r := st.rawAppend side
    DriftInv st_r.maybeStartJob 16 ∧ st_r.virtLen side = st.virtLen side + 1 ∧
    (∀ s ≠ side, st_r.virtLen s = st.virtLen s) ∧ st_r.totalItems = st.totalItems + 1 := by
  dsimp only
  have hv := hw.valid
  obtain ⟨hv_r, _, _, _, htc_r_side, htc_r_other, _, _, hvl_r_side, hvl_r_other, hti_r, _,
      htp_r_old⟩ := rawAppend_valid_spec hv (side := side)
    (by grind [hw.pageSize_ge, hw.tailCount_le side])
  refine ⟨driftInv_of_single_side_tail_step (side := side) hw hv_r rfl rfl rfl rfl rfl
      (by omega) htc_r_other
      (fun s cur hj u hu => by
        obtain ⟨_, _, _⟩ := by simpa only [JobValid, hj] using hw.jobValid
        exact htp_r_old s u (by omega))
      (fun s cur hj u hu => by
        obtain ⟨_, hq_pos, _, _, _, _⟩ := by simpa only [JobValid, hj] using hw.jobValid
        have hs_b := by simpa only [ActiveSideBound, hj, remTicks] using hw.side_bound
        obtain ⟨hk_ne, hres_ne⟩ := hv.staged_disjoint hq_pos (u := u) (by omega)
        grind [hres_ne st.totalItems (by grind [st.totalItems_eq])
            (by grind [st.totalItems_eq, hw.tailSum_le, hw.pageSize_ge]),
          hk_ne (st.tailCount s) (by grind [hw.pageSize_ge])]),
    hvl_r_side, hvl_r_other, hti_r⟩

/-- **`stepAppend` Preservation & Virtual-Array Specification (`stepAppend_spec`).**
Appending at `(side, st.virtLen side)` on a `WellBalanced` state preserves `WellBalanced`, emits
`≤ 16` swaps in `[0, st.totalItems + 1)`, and preserves all existing virtual entries. -/
theorem stepAppend_spec {st : PagePairState} (hw : st.WellBalanced) (side : Bool) :
    let res := st.stepAppend side
    let st' := res.1
    let sws := res.2
    st'.WellBalanced ∧ st'.pageSize = st.pageSize ∧ st'.virtLen side = st.virtLen side + 1 ∧
    (∀ s ≠ side, st'.virtLen s = st.virtLen s) ∧ st'.totalItems = st.totalItems + 1 ∧
    sws.length ≤ 16 ∧ (∀ sw ∈ sws, sw.p₁ < st.totalItems + 1 ∧ sw.p₂ < st.totalItems + 1) ∧
    (∀ {α : Type*} (arr : ℕ → α) (s : Bool) (idx : ℕ), idx < st'.virtLen s →
      st'.virtAt (applySwaps sws arr) s idx =
        if s = side ∧ idx = st.virtLen side then arr st.totalItems
        else st.virtAt arr s idx) := by
  set st_r := st.rawAppend side
  obtain ⟨hd_ms, hvl_r_side, hvl_r_other, hti_r⟩ := rawAppend_driftInv hw side
  dsimp only [stepAppend]
  obtain ⟨hps_m, _, _, _, hvl_m, hti_m⟩ := maybeStartJob_meta st_r
  obtain ⟨hd', hps', hvl', hti', hlen', hsw', hvirt'⟩ := iterTicks_driftInv 16 hd_ms
  rw [Nat.sub_self] at hd'
  have hvl_fin : (iterSwaps tick 16 st_r.maybeStartJob).1.virtLen = st_r.virtLen := hvl'.trans hvl_m
  refine ⟨hd', hps'.trans hps_m, hvl_fin ▸ hvl_r_side, fun s hs => hvl_fin ▸ hvl_r_other s hs,
    (hti'.trans hti_m).trans hti_r, hlen', fun sw hsw => hti_r ▸ hti_m ▸ hsw' sw hsw,
    fun arr s idx hidx => ?_⟩
  rw [hvl_fin] at hidx
  rw [hvirt' arr s idx (hvl_m.symm ▸ hidx)]
  unfold virtAt
  rw [maybeStartJob_toPhys, toPhys,
    hw.valid.rawAppend_toPhysWith (by grind [hw.pageSize_ge, hw.tailCount_le side])
      st_r.effPage st.effPage (fun _ _ _ _ => rfl) s idx hidx]
  split_ifs <;> rfl

private theorem Valid.popLastTail {st₁ : PagePairState} {side : Bool}
    (hv1 : st₁.Valid) (hpos : 0 < st₁.tailCount side)
    (hlast : st₁.tailPhys side (st₁.tailCount side - 1) = st₁.totalItems - 1) :
    ({ st₁ with tailCount := Function.update st₁.tailCount side (st₁.tailCount side - 1) } :
      PagePairState).Valid := by
  obtain ⟨_, _, hti_s_eq⟩ := virtLen_totalItems_of_tailCount_step (st := st₁)
    (st' := { st₁ with tailCount := Function.update st₁.tailCount side (st₁.tailCount side - 1) })
    rfl rfl (fun _ h => Function.update_of_ne h ..)
  have hti_r : ({ st₁ with
      tailCount := Function.update st₁.tailCount side (st₁.tailCount side - 1) } :
      PagePairState).totalItems = st₁.totalItems - 1 := by grind
  exact hv1.with_same_pages rfl rfl rfl rfl rfl (fun s => by grind [hv1.tailCount_lt s])
    hv1.tailHead_lt
    (fun s t ht => by
      have ht1 : t < st₁.tailCount s := by grind
      have hp_ne : st₁.tailPhys s t ≠ st₁.totalItems - 1 := fun heq => by
        obtain ⟨rfl, _⟩ := hv1.tailPhys_inj ht1 (by omega) (heq.trans hlast.symm)
        grind
      refine ⟨hv1.tailRes_lt s t ht1, ?_, hv1.owner_tail s t ht1⟩
      change st₁.tailPhys s t < _
      grind [hv1.tail_lt s t ht1])
    (fun p hlo hhi => by
      obtain ⟨s, t, htp, htpp⟩ := hv1.tailPhys_surj hlo (by omega)
      refine ⟨s, t, ?_, htpp⟩
      by_cases hc : s = side ∧ t = st₁.tailCount s - 1
      · obtain ⟨rfl, rfl⟩ := hc
        rw [hlast] at htpp
        omega
      · grind)

/-- `rawPopBack` on a `Valid` state with nonempty tail preserves `Valid` and non-tail metadata,
decrements `tailCount side`, `virtLen side`, and `totalItems` by `1`, emits `≤ 1` tail swap, and
preserves remaining virtual entries. -/
theorem rawPopBack_valid_spec {st : PagePairState} (hv : st.Valid) {side : Bool}
    (hr_pos : 0 < st.tailCount side) :
    let res := st.rawPopBack side
    let st_r := res.1
    let sws₀ := res.2
    st_r.Valid ∧ st_r.phi ≤ st.phi + 1 ∧ st_r.pageSize = st.pageSize ∧
    st_r.fullPages = st.fullPages ∧ st_r.tailCount side = st.tailCount side - 1 ∧
    (∀ s ≠ side, st_r.tailCount s = st.tailCount s) ∧
    st_r.tailHead = st.tailHead ∧ st_r.pageOf = st.pageOf ∧ st_r.job = st.job ∧
    st_r.virtLen side = st.virtLen side - 1 ∧ (∀ s ≠ side, st_r.virtLen s = st.virtLen s) ∧
    st_r.totalItems = st.totalItems - 1 ∧ sws₀.length ≤ 1 ∧
    (∀ sw ∈ sws₀, st.totalPages * st.pageSize ≤ sw.p₁ ∧ sw.p₁ < st.totalItems ∧
      st.totalPages * st.pageSize ≤ sw.p₂ ∧ sw.p₂ < st.totalItems) ∧
    (∀ s t, t < st_r.tailCount s →
      st_r.tailPhys s t =
        if st.tailPhys s t = st.tailPhys side (st.tailCount side - 1) then st.totalItems - 1
        else if st.tailPhys s t = st.totalItems - 1 then st.tailPhys side (st.tailCount side - 1)
        else st.tailPhys s t) ∧
    (∀ {α : Type*} (arr : ℕ → α) (s : Bool) (idx : ℕ), idx < st_r.virtLen s →
      st_r.virtAt (applySwaps sws₀ arr) s idx = st.virtAt arr s idx) := by
  dsimp only [rawPopBack]
  have hp2_lo : st.totalPages * st.pageSize ≤ st.totalItems - 1 := by
    cases side <;> grind [st.totalItems_eq]
  set p₁ := st.tailPhys side (st.tailCount side - 1)
  have hp₁_lo : st.totalPages * st.pageSize ≤ p₁ := denseOfCirc_ge _ _ _
  have hp₁_hi : p₁ < st.totalItems := hv.tail_lt side (st.tailCount side - 1) (by omega)
  obtain ⟨hv1, hps1, hfp1, htc1, hth1, hpo1, _, _, hj1, hsw0_len, _, htp_f, hvirt0⟩ :=
    swapTailSlots_spec hv hp₁_lo hp₁_hi hp2_lo (by omega)
  set st₁ := (st.swapTailSlots p₁ (st.totalItems - 1)).1
  set sws₀ := (st.swapTailSlots p₁ (st.totalItems - 1)).2
  set st_r : PagePairState :=
    { st₁ with tailCount := Function.update st₁.tailCount side (st.tailCount side - 1) }
  have hsw0_b (sw : PhysSwap) (hsw : sw ∈ sws₀) :
      st.totalPages * st.pageSize ≤ sw.p₁ ∧ sw.p₁ < st.totalItems ∧
      st.totalPages * st.pageSize ≤ sw.p₂ ∧ sw.p₂ < st.totalItems := by
    dsimp only [sws₀] at hsw
    by_cases heq : p₁ = st.totalItems - 1
    · rw [heq, swapTailSlots_self] at hsw
      cases hsw
    · rw [st.swapTailSlots_of_ne heq] at hsw
      obtain rfl := List.mem_singleton.mp hsw
      exact ⟨hp₁_lo, hp₁_hi, hp2_lo, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
  have hti1 : st₁.totalItems = st.totalItems := by grind [totalItems, virtLen]
  have htp_last : st₁.tailPhys side (st₁.tailCount side - 1) = st₁.totalItems - 1 := by
    rw [hti1, htc1, htp_f side (st.tailCount side - 1) (by omega), ite_eq_left rfl]
  have htc_r_side : st_r.tailCount side = st.tailCount side - 1 := Function.update_self ..
  have htc_r_other (s : Bool) (hs : s ≠ side) : st_r.tailCount s = st.tailCount s :=
    (Function.update_of_ne hs ..).trans (congrFun htc1 s)
  obtain ⟨hvl_r_other, hvl_s_eq, hti_s_eq⟩ :=
    virtLen_totalItems_of_tailCount_step (st' := st_r) hps1 hfp1 htc_r_other
  have hv_r : st_r.Valid := by
    simpa only [st_r, htc1] using hv1.popLastTail (htc1.symm ▸ hr_pos) htp_last
  exact ⟨hv_r, phi_le_succ_of_tailCount_step (st' := st_r) hps1 hfp1 (by omega) htc_r_other,
    hps1, hfp1, htc_r_side, htc_r_other, hth1, hpo1, hj1, by grind [virtLen], hvl_r_other,
    by omega, hsw0_len, hsw0_b, fun s t ht => htp_f s t (by by_cases hs : s = side <;> grind),
    fun arr s idx hidx => hvirt0 arr s idx (by by_cases hs : s = side <;> grind)⟩

/-- `rawPopBack` from a `WellBalanced` state with `0 < st.virtLen side` preserves `DriftInv 16`. -/
theorem rawPopBack_driftInv {st : PagePairState} (hw : st.WellBalanced) {side : Bool}
    (hpos : 0 < st.virtLen side) :
    let res := st.rawPopBack side
    let st_r := res.1
    let sws₀ := res.2
    DriftInv st_r.maybeStartJob 16 ∧ st_r.pageSize = st.pageSize ∧
    st_r.virtLen side = st.virtLen side - 1 ∧ (∀ s ≠ side, st_r.virtLen s = st.virtLen s) ∧
    st_r.totalItems = st.totalItems - 1 ∧ sws₀.length ≤ 1 ∧
    (∀ sw ∈ sws₀, sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (s : Bool) (idx : ℕ), idx < st_r.virtLen s →
      st_r.virtAt (applySwaps sws₀ arr) s idx = st.virtAt arr s idx) := by
  have hv := hw.valid
  have hr_pos : 0 < st.tailCount side := hw.tailCount_pos_of_virtLen hpos
  obtain ⟨hv_r, _, hps1, hfp1, htc_r_side, htc_r_other, hth1, hpo1, hj1, hvl_r_side, hvl_r_other,
      hti_r, hsw0_len, hsw0_b, htp_r, hvirt0⟩ := rawPopBack_valid_spec hv hr_pos
  refine ⟨driftInv_of_single_side_tail_step (side := side) hw hv_r hps1 hfp1 hth1 hpo1 hj1
      (by omega) htc_r_other
      (fun s cur hj u hu => by
        obtain ⟨_, _, hst_u⟩ := by simpa only [JobValid, hj] using hw.jobValid
        have hs_b := by simpa only [ActiveSideBound, hj, remTicks] using hw.side_bound
        have htot_gt : st.totalPages * st.pageSize + st.pageSize < st.totalItems - 1 := by
          cases s <;> grind [st.totalItems_eq, hw.pageSize_ge]
        have hne1 : st.tailPhys s u ≠ st.tailPhys side (st.tailCount side - 1) := fun heq => by
          obtain ⟨rfl, _⟩ := hv.tailPhys_inj (by omega) (by omega) heq
          grind [hw.pageSize_ge]
        rw [htp_r s u (by by_cases hs : s = side <;> grind [hw.pageSize_ge])]
        grind [hst_u u hu])
      (fun s cur hj u hu => by
        obtain ⟨_, hq_pos, _, htc_3B, hts_7B, _⟩ := by simpa only [JobValid, hj] using hw.jobValid
        obtain ⟨hk_ne, hres_ne⟩ := hv.staged_disjoint hq_pos (u := u) (by omega)
        exact swapTailSlots_preserves_staged hv hsw0_b (fun t ht => hk_ne t (by omega))
          (fun p hlo hhi => hres_ne p hlo (hhi.trans_le (by grind [st.totalItems_eq])))),
    hps1, hvl_r_side, hvl_r_other, hti_r, hsw0_len,
    fun sw hsw => ⟨(hsw0_b sw hsw).2.1, (hsw0_b sw hsw).2.2.2⟩, hvirt0⟩

/-- **`stepPopBack` Preservation & Virtual-Array Specification (`stepPopBack_spec`).**
Popping `(side, st.virtLen side - 1)` on a `WellBalanced` state preserves `WellBalanced`, emits
`≤ 17` swaps strictly inside `[0, st.totalItems)`, and preserves every remaining virtual entry. -/
theorem stepPopBack_spec {st : PagePairState} (hw : st.WellBalanced) {side : Bool}
    (hpos : 0 < st.virtLen side) :
    let res := st.stepPopBack side
    let st' := res.1
    let sws := res.2
    st'.WellBalanced ∧ st'.pageSize = st.pageSize ∧ st'.virtLen side = st.virtLen side - 1 ∧
    (∀ s ≠ side, st'.virtLen s = st.virtLen s) ∧ st'.totalItems = st.totalItems - 1 ∧
    sws.length ≤ 17 ∧ (∀ sw ∈ sws, sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (s : Bool) (idx : ℕ), idx < st'.virtLen s →
      st'.virtAt (applySwaps sws arr) s idx = st.virtAt arr s idx) := by
  dsimp only
  rw [stepPopBack_eq]
  dsimp only
  obtain ⟨hd_ms, hps1, hvl_r_side, hvl_r_other, hti_r, hsw0_len, hsw0_lt, hvirt0⟩ :=
    rawPopBack_driftInv hw hpos
  obtain ⟨hps_m, _, _, _, hvl_m, hti_m⟩ := maybeStartJob_meta (st.rawPopBack side).1
  obtain ⟨hd', hps', hvl', hti', hlen', hsw', hvirt'⟩ := iterTicks_driftInv 16 hd_ms
  rw [Nat.sub_self] at hd'
  have hvl_fin : (iterSwaps tick 16 (st.rawPopBack side).1.maybeStartJob).1.virtLen =
      (st.rawPopBack side).1.virtLen := hvl'.trans hvl_m
  refine ⟨hd', (hps'.trans hps_m).trans hps1, hvl_fin ▸ hvl_r_side,
    fun s hs => hvl_fin ▸ hvl_r_other s hs, (hti'.trans hti_m).trans hti_r, by grind,
    fun sw hsw => (List.mem_append.mp hsw).elim (hsw0_lt sw) fun h2 => by
      rw [hti_m, hti_r] at hsw'
      grind [hsw' sw h2],
    fun arr s idx hidx => ?_⟩
  rw [hvl_fin] at hidx
  rw [applySwaps_append, hvirt' _ s idx (hvl_m.symm ▸ hidx)]
  unfold virtAt
  rw [maybeStartJob_toPhys]
  exact hvirt0 arr s idx hidx

end Cslib.DataStructure.WordRAM.Resizable.PagePairState
