/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.WordRAM.Resizable.PageUnperm
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageSnapBand

/-!
# Page-Arena Unpermutation Band Transfer and Lyapunov Rank Bounds

Band-stable initialization transfer and Lyapunov termination-rank bounds for the 4-stage in-place
page-arena unpermuter (`PageUnpermState`) used by the resizable succinct high-probability dynamic
dictionary. All definitions and theorems in this module are **original**, motivated by [Bender,
Farach-Colton, J. Kuszmaul, and W. Kuszmaul, SOSA 2024, Sections
5–6][BenderFarachColtonKuszmaulKuszmaul2024].

1. **Band-stable initialization transfer (`PageUnpermBandInit`, `PageUnpermBandPost`,
   `valid_pageUnperm_of_band`):**
   Certifies `PageUnpermState.Valid`, exact virtual lengths, and identity virtual-to-physical
   translation on side `false` for any `PageUnpermState` satisfying `PageUnpermBandInit` —
   namely `cleanPhase = 0`, `cleanOff = 0`, idle `job`, an empty side `true`, the identity
   full-page directory (`pageOf`, `ownerSide`, `ownerVp`) and circular tail metadata (`tailRes`,
   `tailOwnerSide`, `tailOwnerRing`) on side `false`, and the hysteresis band
   `5 * B ≤ 4 * r_cur ≤ 11 * B` (`0 < q₀`). Composes with `snapFullPages` and `snap_band_of_drift`
   in `PageSnapBand` (shared with `pageInitTailQbMod` in `PageArenaInitProg`).
2. **Lyapunov `unpermRank` bounds (`unpermRank_le_of_inv`, `unpermRank_eq_zero_iff`,
   `unpermRank_appendSlot_le`, `unpermRank_popBackSlot_le`):**
   Bounds `PageUnpermState.unpermRank` under `InvWithSlack`, characterizes rank zero as
   `cleanPhase = 4` (reusing `PageUnpermState.runUnpermSteps_rank_le`), and proves that concurrent
   `appendSlot true` and `popBackSlot true` raise `unpermRank` by at most `64` (reusing
   `PagePairState.rawAppend_valid_spec`, `PagePairState.rawPopBack_valid_spec`,
   `PagePairState.tick_job_progress`, and `PagePairState.maybeStartJob_jobPot_le`).
3. **Batched tick budget (`itemBatchWhp`, `calcUnpermTicks`, `unperm_rank_reaches_zero`):**
   Defines the natural-number tick budget `calcUnpermTicks nRef pgB` and proves that this many
   rounds of assumed net rank drop `itemBatchWhp - 64 = 960` reduce any initial rank in the
   envelope `r₀ ≤ 4 * nRef + 66 * pgB + 512` to `0`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageUnpermBandInit`,
  `PageUnpermBandPost`: band-stable initialization precondition and validity/identity postcondition
  for `PageUnpermState`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.itemBatchWhp`, `calcUnpermTicks`:
  per-operation unpermutation batch size (`1024`) and natural-number tick-count budget.

## Main results

* `valid_pageUnperm_of_band`: transfers `PageUnpermBandInit` to `PageUnpermBandPost` (`u.Valid`,
  exact virtual lengths, and identity `u.toPhys false idx = idx`).
* `unpermRank_le_of_inv`: `u.unpermRank ≤ 2 * u.st.virtLen true + 66 * u.st.pageSize + 200` under
  `u.InvWithSlack slack`.
* `unpermRank_eq_zero_iff`: `u.unpermRank = 0 ↔ u.cleanPhase = 4` under `u.InvWithSlack slack` and
  `0 < u.cleanPhase`.
* `unpermRank_appendSlot_le`, `unpermRank_popBackSlot_le`: concurrent `appendSlot true` and
  `popBackSlot true` raise `unpermRank` by at most `64`.
* `unperm_rank_reaches_zero`: `calcUnpermTicks nRef pgB` rounds of assumed net rank drop
  `itemBatchWhp - 64` reduce any `r₀ ≤ 4 * nRef + 66 * pgB + 512` to `0`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable

/-! ## Section 1: Band-Stable `PageUnpermState` Initialization Transfer -/

/-- Band-stable initialization precondition for a `cleanPhase = 0` `PageUnpermState` holding `q₀`
identity full pages and `r_cur` identity tail slots on side `false` (with an empty side `true`)
inside the hysteresis band `5 * B ≤ 4 * r_cur ≤ 11 * B` (`0 < q₀`). -/
structure PageUnpermBandInit (u : PageUnpermState) (B q₀ r_cur : ℕ) : Prop where
  /-- Minimum page size `32 ≤ B` required by `PagePairState.WellBalanced`. -/
  pageSize_ge : 32 ≤ B
  /-- Upper tail-band bound `4 * r_cur ≤ 11 * B`. -/
  tailCount_hi : 4 * r_cur ≤ 11 * B
  /-- Lower tail-band bound `5 * B ≤ 4 * r_cur` whenever at least one full page is present. -/
  tailCount_lo : 0 < q₀ → 5 * B ≤ 4 * r_cur
  /-- State is in active-migration phase `cleanPhase = 0`. -/
  cleanPhase_eq : u.cleanPhase = 0
  /-- Intra-page swap cursor is `0`. -/
  cleanOff_eq : u.cleanOff = 0
  /-- Underlying `PagePairState` page size equals `B`. -/
  pageSize_eq : u.st.pageSize = B
  /-- Side `false` owns `q₀` full pages. -/
  fullPages_false : u.st.fullPages false = q₀
  /-- Side `true` owns `0` full pages. -/
  fullPages_true : u.st.fullPages true = 0
  /-- Side `false` holds `r_cur` tail items. -/
  tailCount_false : u.st.tailCount false = r_cur
  /-- Side `true` holds `0` tail items. -/
  tailCount_true : u.st.tailCount true = 0
  /-- Side `false` ring head starts at `0`. -/
  tailHead_false : u.st.tailHead false = 0
  /-- Side `true` ring head lies in `[0, 4 * B)`. -/
  tailHead_true : u.st.tailHead true < 4 * B
  /-- No background rebalance job is in flight. -/
  job_eq : u.st.job = .idle
  /-- Side `false` full pages `[0, q₀)` sit at identity physical page indices. -/
  pageOf_false : ∀ vp < q₀, u.st.pageOf false vp = vp
  /-- Physical pages `[0, q₀)` record owner side `false`. -/
  ownerSide_eq : ∀ P < q₀, u.st.ownerSide P = false
  /-- Physical pages `[0, q₀)` record identity owner virtual page `P`. -/
  ownerVp_eq : ∀ P < q₀, u.st.ownerVp P = P
  /-- Side `false` tail slots `[0, r_cur)` store residue `(q₀ * B + k) % (8 * B)`. -/
  tailRes_false : ∀ k < r_cur, u.st.tailRes false k = (q₀ * B + k) % (8 * B)
  /-- All `8 * B` tail residues record owner side `false`. -/
  tailOwnerSide_eq : ∀ res < 8 * B, u.st.tailOwnerSide res = false
  /-- All `8 * B` tail residues record circular offset from `(q₀ * B) % (8 * B)`. -/
  tailOwnerRing_eq : ∀ res < 8 * B,
    u.st.tailOwnerRing res = (res + 8 * B - (q₀ * B) % (8 * B)) % (8 * B)

/-- Postcondition certified by `valid_pageUnperm_of_band`: resting validity (`u.Valid`), exact
page/virtual-length counts, and identity virtual-to-physical mapping on side `false`. -/
structure PageUnpermBandPost (u : PageUnpermState) (B q₀ r_cur : ℕ) : Prop where
  /-- Resting unpermuter invariant (`u.InvWithSlack 0`). -/
  valid : u.Valid
  /-- Total committed physical pages equals `q₀`. -/
  totalPages_eq : u.st.totalPages = q₀
  /-- Virtual length of side `false` equals `q₀ * B + r_cur`. -/
  virtLen_false : u.st.virtLen false = q₀ * B + r_cur
  /-- Side `true` is empty. -/
  virtLen_true : u.st.virtLen true = 0
  /-- Side `false` virtual indices `[0, q₀ * B + r_cur)` map identically to physical slots. -/
  toPhys_false : ∀ idx < q₀ * B + r_cur, u.toPhys false idx = idx

private theorem PageUnpermBandInit.totalPages_eq {u : PageUnpermState} {B q₀ r_cur : ℕ}
    (h : PageUnpermBandInit u B q₀ r_cur) : u.st.totalPages = q₀ := by
  simp only [PagePairState.totalPages, h.fullPages_false, h.fullPages_true, Nat.add_zero]

private theorem PageUnpermBandInit.ringSlot_false {u : PageUnpermState} {B q₀ r_cur : ℕ}
    (h : PageUnpermBandInit u B q₀ r_cur) {t : ℕ} (ht : t < r_cur) :
    u.st.ringSlot false t = t := by
  have hB32 := h.pageSize_ge
  have hr_hi := h.tailCount_hi
  simp only [PagePairState.ringSlot, h.tailHead_false, h.pageSize_eq, Nat.zero_add]
  exact Nat.mod_eq_of_lt (by omega)

private theorem PageUnpermBandInit.tailPhys_false {u : PageUnpermState} {B q₀ r_cur : ℕ}
    (h : PageUnpermBandInit u B q₀ r_cur) {t : ℕ} (ht : t < r_cur) :
    u.st.tailPhys false t = q₀ * B + t := by
  have hB32 := h.pageSize_ge
  have hr_hi := h.tailCount_hi
  unfold PagePairState.tailPhys
  rw [h.totalPages_eq, h.pageSize_eq, h.ringSlot_false ht, h.tailRes_false t ht]
  exact denseOfCirc_mod_self (Nat.le_add_right _ _) (by omega)

private theorem PageUnpermBandInit.st_valid {u : PageUnpermState} {B q₀ r_cur : ℕ}
    (h : PageUnpermBandInit u B q₀ r_cur) : u.st.Valid := by
  have hB32 := h.pageSize_ge
  have hr_hi := h.tailCount_hi
  have htp := h.totalPages_eq
  have htot : u.st.totalItems = q₀ * B + r_cur := by
    rw [PagePairState.totalItems_eq, htp, h.pageSize_eq, h.tailCount_false, h.tailCount_true,
      Nat.add_zero]
  refine
    { pageSize_pos := h.pageSize_eq ▸ by omega
      tailCount_lt := fun s => by
        cases s <;> grind [h.tailCount_false, h.tailCount_true, h.pageSize_eq]
      tailHead_lt := fun s => by
        cases s <;> grind [h.tailHead_false, h.tailHead_true, h.pageSize_eq]
      page_lt := fun s vp hvp => by
        cases s <;> grind [h.fullPages_false, h.fullPages_true, h.pageOf_false]
      owner_pageOf := fun s vp hvp => by
        cases s <;> grind [h.fullPages_false, h.fullPages_true, h.pageOf_false,
          h.ownerSide_eq, h.ownerVp_eq]
      pageOf_owner := fun P hP => by
        grind [h.ownerSide_eq, h.ownerVp_eq, h.fullPages_false, h.pageOf_false]
      tailRes_lt := fun s t ht => by
        cases s
        · have ht' : t < r_cur := h.tailCount_false ▸ ht
          rw [h.pageSize_eq, h.ringSlot_false ht', h.tailRes_false t ht']
          exact Nat.mod_lt _ (by omega)
        · exact absurd (h.tailCount_true ▸ ht) (Nat.not_lt_zero _)
      tail_lt := fun s t ht => by
        cases s <;> grind [h.tailCount_false, h.tailCount_true, h.tailPhys_false]
      owner_tail := fun s t ht => by
        cases s
        · have ht' : t < r_cur := h.tailCount_false ▸ ht
          have hmod : (q₀ * B + t) % (8 * B) < 8 * B := Nat.mod_lt _ (by omega)
          have hco := circOffset_mod_self (M := 8 * B) (base := q₀ * B) (d := q₀ * B + t)
            (Nat.le_add_right _ _) (by omega)
          simp only [h.ringSlot_false ht', h.tailRes_false t ht', h.tailOwnerSide_eq _ hmod,
            h.tailOwnerRing_eq _ hmod, true_and]
          simpa only [circOffset, show 8 * B ≠ 0 by omega, ↓reduceIte,
            Nat.add_sub_cancel_left] using hco
        · exact absurd (h.tailCount_true ▸ ht) (Nat.not_lt_zero _)
      tail_owner := fun p hp_lo hp_hi => by
        rw [htp, h.pageSize_eq] at hp_lo
        rw [htot] at hp_hi
        have hmod : p % (8 * B) < 8 * B := Nat.mod_lt _ (by omega)
        have hring : (p % (8 * B) + 8 * B - (q₀ * B) % (8 * B)) % (8 * B) = p - q₀ * B := by
          simpa only [circOffset, show 8 * B ≠ 0 by omega, ↓reduceIte] using
            circOffset_mod_self (M := 8 * B) (base := q₀ * B) (d := p) hp_lo (by omega)
        simp only [h.pageSize_eq, h.tailOwnerSide_eq _ hmod, h.tailOwnerRing_eq _ hmod, hring,
          h.tailHead_false, h.tailCount_false, circOffset, show 4 * B ≠ 0 by omega, ↓reduceIte,
          Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show p - q₀ * B < 4 * B by omega)]
        exact ⟨by omega, by omega, (h.tailPhys_false (by omega)).trans (by omega)⟩ }

/-- Band-stable transfer theorem: any `PageUnpermState` satisfying `PageUnpermBandInit u B q₀ r_cur`
(in particular `extractPageUnperm L mem` after directory and tail initialization under concurrent
drift) satisfies `PageUnpermBandPost u B q₀ r_cur`. -/
theorem valid_pageUnperm_of_band {u : PageUnpermState} {B q₀ r_cur : ℕ}
    (h : PageUnpermBandInit u B q₀ r_cur) : PageUnpermBandPost u B q₀ r_cur := by
  have hB32 := h.pageSize_ge
  have hr_hi := h.tailCount_hi
  have hwb : u.st.WellBalanced :=
    { valid := h.st_valid
      pageSize_ge := h.pageSize_eq ▸ hB32
      jobValid := by simp only [PagePairState.JobValid, h.job_eq]
      slack_le := Nat.zero_le _
      pot_bound := by
        simp only [h.job_eq, ↓reduceIte, PagePairState.phi, PagePairState.dev, h.pageSize_eq,
          h.fullPages_false, h.fullPages_true, h.tailCount_false, h.tailCount_true,
          Nat.not_lt_zero]
        split_ifs with hq
        · have := h.tailCount_lo hq
          omega
        · omega
      side_bound := by simp only [PagePairState.ActiveSideBound, h.job_eq] }
  have hno : ∀ {P : Prop}, (u.cleanPhase = 0 → False) → P := fun f => absurd h.cleanPhase_eq f
  have hvalid : u.Valid :=
    ⟨hwb.valid, hwb.pageSize_ge, h.cleanPhase_eq.symm ▸ Nat.zero_le 4, Nat.zero_le _,
      fun _ => h.cleanOff_eq, fun _ => hwb, fun hp => hno (by omega), fun hp => hno (by omega),
      fun hp => hno (by omega), fun hp => hno (by omega), fun hp => hno (by omega),
      fun hp => hno (by omega), fun hp => hno (by omega)⟩
  refine ⟨hvalid, h.totalPages_eq,
    by simp only [PagePairState.virtLen, h.fullPages_false, h.pageSize_eq, h.tailCount_false],
    by simp only [PagePairState.virtLen, h.fullPages_true, h.tailCount_true, Nat.zero_mul,
      Nat.add_zero],
    fun idx hidx => ?_⟩
  unfold PageUnpermState.toPhys PagePairState.toPhysWith PageUnpermState.effCleanPage
    PagePairState.effPage
  dsimp only
  simp only [h.cleanPhase_eq, Nat.reduceEqDiff, false_and, ↓reduceIte, h.job_eq, h.pageSize_eq,
    h.fullPages_false]
  split_ifs with hfull
  · have hdiv_lt : idx / B < q₀ := (Nat.div_lt_iff_lt_mul (by omega)).mpr hfull
    rw [h.pageOf_false (idx / B) hdiv_lt, Nat.mul_comm (idx / B) B]
    exact Nat.div_add_mod idx B
  · rw [h.tailPhys_false (by omega)]
    omega

/-! ## Section 2: `unpermRank` Bounds Under `appendSlot` and `popBackSlot` -/

/-- Upper bound on `PageUnpermState.unpermRank` for any `u : PageUnpermState` satisfying
`u.InvWithSlack slack`. -/
theorem unpermRank_le_of_inv {u : PageUnpermState} {slack : ℕ} (hi : u.InvWithSlack slack) :
    u.unpermRank ≤ 2 * u.st.virtLen true + 66 * u.st.pageSize + 200 := by
  have hB32 := hi.pageSize_ge
  have hsl := hi.slack_le
  unfold PageUnpermState.unpermRank
  dsimp only
  by_cases h0 : u.cleanPhase = 0 ∨ 4 ≤ u.cleanPhase
  · simp only [h0, ↓reduceIte, Nat.zero_le]
  · by_cases h3 : u.cleanPhase = 3
    · simp only [h3, Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, ↓reduceIte]
      have htc := hi.valid.tailCount_lt true
      omega
    · simp only [h0, h3, ↓reduceIte]
      have hjp : u.st.jobPot ≤ 30 * u.st.pageSize + 30 := by
        unfold PagePairState.jobPot
        by_cases hp1 : u.cleanPhase = 1
        · have hp := (hi.wb_boundary (Or.inl (by omega))).pot_bound
          split_ifs at hp ⊢ <;> omega
        · have hp2 : u.cleanPhase = 2 := by
            have := hi.phase_le
            omega
          have hj := hi.job_idle (by omega)
          by_cases ho0 : u.cleanOff = 0
          · have hp := (hi.wb_boundary (Or.inr ⟨hp2, ho0⟩)).pot_bound
            simp only [hj, ↓reduceIte] at hp ⊢
            omega
          · obtain ⟨_, _, _, hphi⟩ := hi.phase2_pos hp2 (Nat.pos_of_ne_zero ho0)
            simp only [hj, ↓reduceIte]
            omega
      have hq_le : u.st.fullPages true * u.st.pageSize ≤ u.st.virtLen true := by
        unfold PagePairState.virtLen
        exact Nat.le_add_right _ _
      have hq2 : u.st.fullPages true * 2 ≤ u.st.fullPages true * u.st.pageSize :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul : (u.st.fullPages true - u.cleanVp) * (u.st.pageSize + 2) ≤
          u.st.fullPages true * u.st.pageSize + u.st.fullPages true * 2 :=
        (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans_eq (Nat.mul_add _ _ _)
      have hb1 : (if u.cleanPhase = 1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
      omega

/-- For any active `InvWithSlack` state (`0 < u.cleanPhase`), `u.unpermRank = 0` holds if and only
if unpermutation has reached `cleanPhase = 4`. -/
theorem unpermRank_eq_zero_iff {u : PageUnpermState} {slack : ℕ}
    (hi : u.InvWithSlack slack) (hpos : 0 < u.cleanPhase) :
    u.unpermRank = 0 ↔ u.cleanPhase = 4 := by
  constructor
  · intro hz
    obtain ⟨_, _, hdone⟩ := PageUnpermState.runUnpermSteps_rank_le 0 hi hpos
    exact (hdone hz.le).1
  · intro h4
    simp only [PageUnpermState.unpermRank, h4, le_rfl, or_true, ↓reduceIte]

private theorem jobPot_le_add_sixteen {st st' : PagePairState}
    (hphi : st'.phi ≤ st.phi + 1) (hps : st'.pageSize = st.pageSize) (hjob : st'.job = st.job) :
    st'.jobPot ≤ st.jobPot + 16 := by
  unfold PagePairState.jobPot PagePairState.remTicks
  rw [hps, hjob]
  omega

private theorem unpermTailPot_iterTicks_le (vp k : ℕ) {st : PagePairState} {slack : ℕ}
    (hd : PagePairState.DriftInv st slack) :
    let st' := (iterSwaps PagePairState.tick k st).1
    st'.pageSize = st.pageSize ∧
    2 * st'.jobPot + (st'.fullPages true - min vp (st'.fullPages true)) * (st'.pageSize + 2) ≤
      2 * st.jobPot + (st.fullPages true - min vp (st.fullPages true)) * (st.pageSize + 2) := by
  induction k generalizing st slack with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ m ih =>
    dsimp only [iterSwaps]
    obtain ⟨hd1, hps1, _, _, _, _, _⟩ := PagePairState.tick_driftInv.{0} hd
    obtain ⟨hps_ih, hpot_ih⟩ := ih hd1
    refine ⟨hps_ih.trans hps1, le_trans hpot_ih ?_⟩
    by_cases hidle : st.job = .idle
    · have hst1 : st.tick.1 = st.maybeStartJob := by
        unfold PagePairState.tick PagePairState.tickOne
        rw [hidle]
      obtain ⟨hms_ps, hms_fp, _, _, _, _⟩ := PagePairState.maybeStartJob_meta st
      have hjp := PagePairState.maybeStartJob_jobPot_le st
      rw [hst1, hms_ps, hms_fp]
      omega
    · have hB32 := hd.pageSize_ge
      have hsl := hd.slack_le
      obtain ⟨hps_t, hcase⟩ :=
        PagePairState.tick_job_progress hd.jobValid hd.side_bound (by omega) hidle
      rw [hps_t]
      rcases hcase with ⟨hfp, hjp⟩ | ⟨hfp, hjp⟩
      · have hsub : st.tick.1.fullPages true - min vp (st.tick.1.fullPages true) ≤
            st.fullPages true - min vp (st.fullPages true) := by omega
        have hmul := Nat.mul_le_mul_right (st.pageSize + 2) hsub
        omega
      · rw [hfp]
        have hsub : st.fullPages true + 1 - min vp (st.fullPages true + 1) ≤
            st.fullPages true - min vp (st.fullPages true) + 1 := by omega
        have hmul : (st.fullPages true + 1 - min vp (st.fullPages true + 1)) * (st.pageSize + 2) ≤
            (st.fullPages true - min vp (st.fullPages true)) * (st.pageSize + 2) +
              (st.pageSize + 2) :=
          (Nat.mul_le_mul_right _ hsub).trans_eq (Nat.add_one_mul _ _)
        omega

private theorem unpermRank_rawOp_le {u : PageUnpermState} {slack : ℕ} {stRaw st' : PagePairState}
    (hi : u.InvWithSlack slack) (hstep : u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0))
    (hps_raw : stRaw.pageSize = u.st.pageSize)
    (hfp_raw : stRaw.fullPages true = u.st.fullPages true)
    (hjp_raw : stRaw.jobPot ≤ u.st.jobPot + 16)
    (hps_r : st'.pageSize = stRaw.maybeStartJob.pageSize)
    (hpot_r : 2 * st'.jobPot +
        (st'.fullPages true - min u.cleanVp (st'.fullPages true)) * (st'.pageSize + 2) ≤
      2 * stRaw.maybeStartJob.jobPot +
        (stRaw.maybeStartJob.fullPages true - min u.cleanVp (stRaw.maybeStartJob.fullPages true)) *
          (stRaw.maybeStartJob.pageSize + 2)) :
    let ph' := if st'.job = .idle then 2 else 1
    (⟨st', ph', min u.cleanVp (st'.fullPages true), 0⟩ : PageUnpermState).unpermRank ≤
      u.unpermRank + 64 := by
  dsimp only
  set ph' := if st'.job = .idle then 2 else 1
  obtain ⟨hms_ps, hms_fp, _, _, _, _⟩ := PagePairState.maybeStartJob_meta stRaw
  have hps_ms : stRaw.maybeStartJob.pageSize = u.st.pageSize := hms_ps.trans hps_raw
  have hfp_ms : stRaw.maybeStartJob.fullPages true = u.st.fullPages true := by
    rw [hms_fp, hfp_raw]
  have hjp_ms := (PagePairState.maybeStartJob_jobPot_le stRaw).trans hjp_raw
  have hps_eq : st'.pageSize = u.st.pageSize := hps_r.trans hps_ms
  have hvp_le : u.cleanVp ≤ u.st.fullPages true :=
    hi.phase12_vp (by rcases hstep with h1 | ⟨h2, _⟩ <;> omega)
      (by rcases hstep with h1 | ⟨h2, _⟩ <;> omega)
  have hoff_eq : u.cleanOff = 0 := by
    rcases hstep with hp1 | ⟨_, ho0⟩
    · exact hi.cleanOff_zero (by omega)
    · exact ho0
  have hph'_ok : ¬(ph' = 0 ∨ 4 ≤ ph') := by
    dsimp only [ph']
    split_ifs <;> decide
  have hph'_n3 : ph' ≠ 3 := by
    dsimp only [ph']
    split_ifs <;> decide
  have hph_ok : ¬(u.cleanPhase = 0 ∨ 4 ≤ u.cleanPhase) := by
    rcases hstep with h1 | ⟨h2, _⟩ <;> omega
  have hph_n3 : u.cleanPhase ≠ 3 := by rcases hstep with h1 | ⟨h2, _⟩ <;> omega
  have h1_le : (if ph' = 1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
  rw [hps_eq, hps_ms, hfp_ms, Nat.min_eq_left hvp_le] at hpot_r
  unfold PageUnpermState.unpermRank
  dsimp only
  simp only [hph'_ok, hph'_n3, hph_ok, hph_n3, ↓reduceIte, hps_eq, hoff_eq, Nat.sub_zero]
  omega

/-- Concurrent `appendSlot true` raises `PageUnpermState.unpermRank` by at most `64` under any
`u.InvWithSlack slack`. -/
theorem unpermRank_appendSlot_le {u : PageUnpermState} {slack : ℕ} (hi : u.InvWithSlack slack) :
    (u.appendSlot true).1.unpermRank ≤ u.unpermRank + 64 := by
  rw [PageUnpermState.appendSlot_def]
  dsimp only
  by_cases h0 : u.cleanPhase = 0
  · simp only [h0, ↓reduceIte, PageUnpermState.unpermRank, true_or, Nat.zero_le]
  · simp only [h0, ↓reduceIte]
    by_cases h4 : 4 ≤ u.cleanPhase
    · have hnot : ¬(u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)) := by omega
      simp only [hnot, ↓reduceIte, PageUnpermState.unpermRank, h4, or_true, Nat.zero_le]
    · obtain ⟨_, hphi_raw, hps_raw, hfp_raw, htt_raw, _, _, hjob_raw, _, _, _, _, _⟩ :=
        PagePairState.rawAppend_valid_spec hi.valid (hi.tailCount_succ_lt (by omega) true)
      have hjp_raw := jobPot_le_add_sixteen hphi_raw hps_raw hjob_raw
      by_cases hstep : u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)
      · simp only [hstep, ↓reduceIte]
        have hwb : u.st.WellBalanced := hi.wb_boundary (by rcases hstep with h1 | h2 <;> omega)
        obtain ⟨hps_r, hpot_r⟩ :=
          unpermTailPot_iterTicks_le u.cleanVp 16 (PagePairState.rawAppend_driftInv hwb true).1
        have hst' : (u.st.stepAppend true).1 =
            (iterSwaps PagePairState.tick 16 (u.st.rawAppend true).maybeStartJob).1 := by
          rw [PagePairState.stepAppend_eq]
        rw [← hst'] at hps_r hpot_r
        exact unpermRank_rawOp_le hi hstep hps_raw (congrFun hfp_raw true) hjp_raw hps_r hpot_r
      · simp only [hstep, ↓reduceIte]
        by_cases h3 : u.cleanPhase = 3
        · simp only [PageUnpermState.unpermRank, h3, Nat.reduceEqDiff, Nat.reduceLeDiff,
            or_self, ↓reduceIte, htt_raw]
          omega
        · have hp2 : u.cleanPhase = 2 := by omega
          simp only [PageUnpermState.unpermRank, hp2, Nat.reduceEqDiff, Nat.reduceLeDiff,
            or_self, ↓reduceIte, hps_raw, hfp_raw]
          omega

/-- Concurrent `popBackSlot true` raises `PageUnpermState.unpermRank` by at most `64` under any
`u.InvWithSlack slack` with `0 < u.st.virtLen true`. -/
theorem unpermRank_popBackSlot_le {u : PageUnpermState} {slack : ℕ}
    (hi : u.InvWithSlack slack) (hpos : 0 < u.st.virtLen true) :
    (u.popBackSlot true).1.unpermRank ≤ u.unpermRank + 64 := by
  rw [PageUnpermState.popBackSlot_def]
  dsimp only
  by_cases h0 : u.cleanPhase = 0
  · simp only [h0, ↓reduceIte, PageUnpermState.unpermRank, true_or, Nat.zero_le]
  · simp only [h0, ↓reduceIte]
    by_cases h4 : 4 ≤ u.cleanPhase
    · have hnot : ¬(u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)) := by omega
      simp only [hnot, ↓reduceIte, PageUnpermState.unpermRank, h4, or_true, Nat.zero_le]
    · obtain ⟨_, hphi_raw, hps_raw, hfp_raw, htt_raw, _, _, _, hjob_raw, _, _, _, _, _, _, _⟩ :=
        PagePairState.rawPopBack_valid_spec.{0} hi.valid
          (hi.tailCount_pos_of_virtLen (by omega) hpos)
      have hjp_raw := jobPot_le_add_sixteen hphi_raw hps_raw hjob_raw
      by_cases hstep : u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)
      · simp only [hstep, ↓reduceIte]
        have hwb : u.st.WellBalanced := hi.wb_boundary (by rcases hstep with h1 | h2 <;> omega)
        obtain ⟨hps_r, hpot_r⟩ :=
          unpermTailPot_iterTicks_le u.cleanVp 16 (PagePairState.rawPopBack_driftInv.{0} hwb hpos).1
        have hst' : (u.st.stepPopBack true).1 =
            (iterSwaps PagePairState.tick 16 (u.st.rawPopBack true).1.maybeStartJob).1 := by
          rw [PagePairState.stepPopBack_eq]
        rw [← hst'] at hps_r hpot_r
        exact unpermRank_rawOp_le hi hstep hps_raw (congrFun hfp_raw true) hjp_raw hps_r hpot_r
      · simp only [hstep, ↓reduceIte]
        by_cases hp2 : u.cleanPhase = 2
        · simp only [PageUnpermState.unpermRank, hp2, Nat.reduceEqDiff, Nat.reduceLeDiff,
            or_self, ↓reduceIte, hps_raw, hfp_raw]
          omega
        · have h3 : u.cleanPhase = 3 := by omega
          simp only [PageUnpermState.unpermRank, h3, Nat.reduceEqDiff, Nat.reduceLeDiff,
            or_self, ↓reduceIte, htt_raw]
          omega

/-! ## Section 3: Batched Unpermutation Tick Budget -/

/-- Per-operation item and unpermutation batch size (`1024` steps per tick). -/
@[expose] def itemBatchWhp : ℕ := 1024

/-- Natural-number tick budget guaranteeing that any initial rank in the envelope
`r₀ ≤ 4 * nRef + 66 * pgB + 512` reaches `0` under an assumed net rank drop of
`itemBatchWhp - 64 = 960` per round. -/
@[expose] def calcUnpermTicks (nRef pgB : ℕ) : ℕ :=
  nRef / 240 + pgB / 8 + 4

/-- Any initial natural-number rank `r₀ ≤ 4 * nRef + 66 * pgB + 512` reaches `0` after
`calcUnpermTicks nRef pgB` rounds of assumed net rank drop `itemBatchWhp - 64`. -/
theorem unperm_rank_reaches_zero {nRef pgB r₀ : ℕ}
    (hr : r₀ ≤ 4 * nRef + 66 * pgB + 512) :
    r₀ - calcUnpermTicks nRef pgB * (itemBatchWhp - 64) = 0 := by
  unfold calcUnpermTicks itemBatchWhp
  have hd1 := Nat.div_add_mod nRef 240
  have hd2 := Nat.div_add_mod pgB 8
  omega

/-! ## Section 4: Non-Vacuity Witnesses -/

private example :
    ∃ (u : PageUnpermState),
      PageUnpermBandPost u 32 1 72 ∧ u.toPhys false 50 = 50 := by
  have hband := snap_band_of_drift (pgB := 32) (n₀ := 100) (n_cur := 104)
    (by decide) (by decide) (by decide)
  dsimp only at hband
  have hq : snapFullPages 32 100 = 1 := by decide
  rw [hq] at hband
  obtain ⟨_, hband_hi, hband_lo⟩ := hband
  let u : PageUnpermState :=
    { st :=
        { pageSize := 32
          fullPages := fun s => if s then 0 else 1
          tailCount := fun s => if s then 0 else 72
          tailHead := fun _ => 0
          pageOf := fun _ vp => vp
          ownerSide := fun _ => false
          ownerVp := fun P => P
          tailRes := fun _ k => (32 + k) % 256
          tailOwnerSide := fun _ => false
          tailOwnerRing := fun res => (res + 256 - 32 % 256) % 256
          job := .idle }
      cleanPhase := 0
      cleanVp := 0
      cleanOff := 0 }
  have hinit : PageUnpermBandInit u 32 1 72 :=
    { pageSize_ge := by decide
      tailCount_hi := hband_hi
      tailCount_lo := hband_lo
      cleanPhase_eq := rfl
      cleanOff_eq := rfl
      pageSize_eq := rfl
      fullPages_false := rfl
      fullPages_true := rfl
      tailCount_false := rfl
      tailCount_true := rfl
      tailHead_false := rfl
      tailHead_true := by decide
      job_eq := rfl
      pageOf_false := fun _ _ => rfl
      ownerSide_eq := fun _ _ => rfl
      ownerVp_eq := fun _ _ => rfl
      tailRes_false := fun _ _ => rfl
      tailOwnerSide_eq := fun _ _ => rfl
      tailOwnerRing_eq := fun _ _ => rfl }
  have hpost := valid_pageUnperm_of_band hinit
  exact ⟨u, hpost, hpost.toPhys_false 50 (by decide)⟩

private example :
    ∃ (u₁ u₂ : PageUnpermState),
      u₁.unpermRank ≠ 0 ∧
      u₂.unpermRank ≤ u₁.unpermRank + 64 ∧
      (u₂.popBackSlot true).1.unpermRank ≤ u₂.unpermRank + 64 ∧
      (iterSwaps PageUnpermState.unpermStep
        (calcUnpermTicks 1 32 * (itemBatchWhp - 64)) u₂).1.cleanPhase = 4 := by
  let u₀ : PageUnpermState :=
    { st :=
        { pageSize := 32, fullPages := fun _ => 0, tailCount := fun _ => 0, tailHead := fun _ => 0
          pageOf := fun _ vp => vp, ownerSide := fun _ => false, ownerVp := fun P => P
          tailRes := fun _ k => k % 256, tailOwnerSide := fun _ => false
          tailOwnerRing := fun res => (res + 256 - 0) % 256, job := .idle }
      cleanPhase := 0, cleanVp := 0, cleanOff := 0 }
  have hinit : PageUnpermBandInit u₀ 32 0 0 :=
    ⟨by decide, by decide, fun h => absurd h (Nat.lt_irrefl 0),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl, fun _ _ => rfl⟩
  have hpost := valid_pageUnperm_of_band hinit
  obtain ⟨hst1, hv1, heq1, _, _⟩ := PageUnpermState.beginUnperm_spec hpost.valid
  set u₁ := u₀.beginUnperm
  have hu1_ph : u₁.cleanPhase = 2 := by
    have h := heq1 ⟨rfl, hpost.virtLen_false⟩
    simpa only [u₁, show u₀.st.job = .idle from rfl, ↓reduceIte] using
      congrArg PageUnpermState.cleanPhase h
  have hu1_nz : u₁.unpermRank ≠ 0 := fun hz0 => by
    have h4 := (unpermRank_eq_zero_iff hv1 (by omega)).mp hz0
    omega
  obtain ⟨hi2, _, hpos2, _, hps2, hvl2, _, _, _, _, _⟩ :=
    PageUnpermState.appendSlot_spec.{0} hv1 (fun _ => rfl) (by omega)
  set u₂ := (u₁.appendSlot true).1
  have hvl2_eq : u₂.st.virtLen true = 1 := by
    rw [hvl2, hst1, hpost.virtLen_true]
  have hps2_eq : u₂.st.pageSize = 32 := by rw [hps2, hst1]
  have hrk_app := unpermRank_appendSlot_le hv1
  have hrk_pop := unpermRank_popBackSlot_le hi2 (by omega)
  have hrk_le := unpermRank_le_of_inv hi2
  have hz : u₂.unpermRank - calcUnpermTicks 1 32 * (itemBatchWhp - 64) = 0 :=
    unperm_rank_reaches_zero (nRef := 1) (pgB := 32) (by omega)
  obtain ⟨_, _, hdone⟩ :=
    PageUnpermState.runUnpermSteps_rank_le (calcUnpermTicks 1 32 * (itemBatchWhp - 64)) hi2
      (hpos2 (by omega))
  exact ⟨u₁, u₂, hu1_nz, hrk_app, hrk_pop, (hdone (by omega)).1⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
