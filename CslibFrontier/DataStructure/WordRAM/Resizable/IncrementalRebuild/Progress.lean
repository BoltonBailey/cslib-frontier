/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild.Ops
import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild.Internal
import CslibFrontier.Tactic.StrideOmega

/-!
# Metadata Bounds, Prefix Identity Preservation, and Job-Progress Theorems

Auxiliary bounds (`tickOne_meta_bounds`), identity-mapped full-page prefix preservation once side
`false` is empty (`tick_prefix_fixed`, `stepAppend_prefix_fixed`, `stepPopBack_prefix_fixed`),
and background-job potential progress (`maybeStartJob_jobPot_le`, `tick_job_progress`).
-/

public section

namespace Cslib.DataStructure.WordRAM.Resizable.PagePairState

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable

/-- `tickOne` preserves `pageSize` and `totalItems`, and keeps `tailCount side < 4 * pageSize`
for both sides whenever `st.Valid` and `st.JobValid`. -/
theorem tickOne_meta_bounds {st : PagePairState} (hv : st.Valid) (hjv : st.JobValid) :
    st.tickOne.1.pageSize = st.pageSize ∧
    (∀ side, st.tickOne.1.tailCount side < 4 * st.pageSize) ∧
    st.tickOne.1.totalItems = st.totalItems := by
  have htc := hv.tailCount_lt
  cases hjob : st.job with
  | idle => simp only [tickOne, hjob, htc, and_self, implies_true]
  | promote s cur =>
    obtain ⟨_, hB_lt, _⟩ := by simpa only [JobValid, hjob] using hjv
    simp only [tickOne, hjob]
    split_ifs
    · obtain ⟨hps', _, htc', _⟩ :=
        swapTailSlots_meta_eq st (st.tailPhys s cur) (st.totalPages * st.pageSize + cur)
      exact ⟨hps', fun sd => htc'.symm ▸ htc sd, by grind [totalItems, virtLen]⟩
    · refine ⟨rfl, fun sd => ?_, ?_⟩
      · simp only [commitPromoteState]
        grind [htc sd]
      have hvl : (st.commitPromoteState s).virtLen s = st.virtLen s := by
        simp only [virtLen, commitPromoteState, Function.update_self]
        rw [Nat.add_mul, Nat.one_mul]
        omega
      cases s <;> simp only [totalItems, virtLen, commitPromoteState] at * <;> grind
  | demoteSwap s cur =>
    simp only [tickOne, hjob]
    split_ifs <;> exact ⟨rfl, htc, rfl⟩
  | demoteBuild s cur =>
    obtain ⟨_, hq_pos, _, htc_3B, _, _⟩ := by simpa only [JobValid, hjob] using hjv
    simp only [tickOne, hjob]
    split_ifs
    · exact ⟨rfl, htc, rfl⟩
    · refine ⟨rfl, fun sd => ?_, ?_⟩
      · simp only [commitDemoteBuildState]
        grind [htc sd]
      have hvl : (st.commitDemoteBuildState s).virtLen s = st.virtLen s := by
        simp only [virtLen, commitDemoteBuildState, Function.update_self]
        rw [Nat.sub_mul, Nat.one_mul]
        stride_omega
      cases s <;> simp only [totalItems, virtLen, commitDemoteBuildState] at * <;> grind

/-- Once side `false` is empty, a single `tick` keeps side `false` empty and preserves any
identity-mapped full-page prefix `[0, min k (fullPages true))` on side `true`. -/
theorem tick_prefix_fixed {st : PagePairState} {k : ℕ} (hv : st.Valid) (hj : st.JobValid)
    (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hpref : ∀ vp < min k (st.fullPages true), st.pageOf true vp = vp) :
    let st' := st.tick.1
    st'.fullPages false = 0 ∧ st'.tailCount false = 0 ∧
    ∀ vp < min k (st'.fullPages true), st'.pageOf true vp = vp := by
  dsimp only [tick]
  obtain ⟨_, hms_fp, hms_tc, hms_po, _, _⟩ := maybeStartJob_meta st.tickOne.1
  rw [hms_fp, hms_tc, hms_po]
  have htotP : st.totalPages = st.fullPages true := by grind [totalPages]
  unfold JobValid at hj
  unfold tickOne
  cases hjob : st.job with
  | idle => exact ⟨hf0, ht0, hpref⟩
  | promote s cur =>
    rw [hjob] at hj
    cases s
    · omega
    · dsimp only
      split_ifs
      · obtain ⟨_, hfp, htc, _, hpo, _, _, _⟩ :=
          swapTailSlots_meta_eq st (st.tailPhys true cur) (st.totalPages * st.pageSize + cur)
        exact ⟨hfp.symm ▸ hf0, htc.symm ▸ ht0, fun vp hvp => hpo.symm ▸ hpref vp (hfp ▸ hvp)⟩
      · refine ⟨by simp [commitPromoteState, hf0], by simp [commitPromoteState, ht0],
          fun vp hvp => ?_⟩
        simp only [commitPromoteState] at hvp ⊢
        grind [hpref vp]
  | demoteSwap s cur =>
    rw [hjob] at hj
    cases s
    · omega
    · dsimp only
      split_ifs
      · exact ⟨hf0, ht0, hpref⟩
      · obtain ⟨_, hpo_sw, _⟩ := hv.swapPhysPages_spec
          (p₁ := st.pageOf true (st.fullPages true - 1)) (p₂ := st.totalPages - 1)
          (by omega) (by omega)
        refine ⟨hf0, ht0, fun vp hvp => ?_⟩
        dsimp only [commitDemoteSwapState, swapPhysPages] at hvp
        have hpo_vp : st.pageOf true vp = vp := hpref vp hvp
        have hne1 : st.pageOf true vp ≠ st.pageOf true (st.fullPages true - 1) := fun h =>
          Nat.ne_of_lt (by omega) (hv.pageOf_inj (by omega) (by omega) h).2
        change (st.swapPhysPages _ _).pageOf true vp = vp
        rw [hpo_sw true vp (by omega)]
        grind
  | demoteBuild s cur =>
    rw [hjob] at hj
    cases s
    · omega
    · dsimp only
      split_ifs
      · exact ⟨hf0, ht0, hpref⟩
      · refine ⟨by simp [commitDemoteBuildState, hf0], by simp [commitDemoteBuildState, ht0],
          fun vp hvp => hpref vp ?_⟩
        simp only [commitDemoteBuildState] at hvp
        grind

private theorem iterTicks_prefix_fixed : ∀ (n : ℕ) {st : PagePairState} {k slack : ℕ},
    st.DriftInv slack → st.fullPages false = 0 → st.tailCount false = 0 →
    (∀ vp < min k (st.fullPages true), st.pageOf true vp = vp) →
    let st' := (iterSwaps tick n st).1
    st'.fullPages false = 0 ∧ st'.tailCount false = 0 ∧
    ∀ vp < min k (st'.fullPages true), st'.pageOf true vp = vp
  | 0, _, _, _, _, hf0, ht0, hpref => ⟨hf0, ht0, hpref⟩
  | n + 1, _, _, _, hd, hf0, ht0, hpref =>
    let ⟨hf1, ht1, hpref1⟩ := tick_prefix_fixed hd.valid hd.jobValid hf0 ht0 hpref
    iterTicks_prefix_fixed n (tick_driftInv.{0} hd).1 hf1 ht1 hpref1

private theorem prefix_fixed_of_step {st st₀ : PagePairState} {k : ℕ}
    (hd : st₀.maybeStartJob.DriftInv 16) (hfp : st₀.fullPages = st.fullPages)
    (ht0' : st₀.tailCount false = 0) (hpo : st₀.pageOf = st.pageOf)
    (hf0 : st.fullPages false = 0)
    (hpref : ∀ vp < min k (st.fullPages true), st.pageOf true vp = vp) :
    let st' := (iterSwaps tick 16 st₀.maybeStartJob).1
    st'.fullPages false = 0 ∧ st'.tailCount false = 0 ∧
    ∀ vp < min k (st'.fullPages true), st'.pageOf true vp = vp := by
  obtain ⟨_, hms_fp, hms_tc, hms_po, _, _⟩ := maybeStartJob_meta st₀
  refine iterTicks_prefix_fixed 16 hd (hms_fp.symm ▸ hfp.symm ▸ hf0) (hms_tc.symm ▸ ht0')
    fun vp hvp => ?_
  rw [hms_po, hpo]
  exact hpref vp (by rwa [hms_fp, hfp] at hvp)

/-- Once side `false` is empty, `stepAppend true` preserves emptiness of side `false` and any
identity-mapped full-page prefix `[0, min k (fullPages true))` on side `true`. -/
theorem stepAppend_prefix_fixed {st : PagePairState} {k : ℕ} (hw : st.WellBalanced)
    (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hpref : ∀ vp < min k (st.fullPages true), st.pageOf true vp = vp) :
    let st' := (st.stepAppend true).1
    st'.fullPages false = 0 ∧ st'.tailCount false = 0 ∧
    ∀ vp < min k (st'.fullPages true), st'.pageOf true vp = vp := by
  rw [stepAppend_eq]
  have hraw := st.rawAppend_eq true
  exact prefix_fixed_of_step (rawAppend_driftInv hw true).1 (by rw [hraw])
    (by simp [hraw, ht0]) (by rw [hraw]) hf0 hpref

/-- Once side `false` is empty, `stepPopBack true` preserves emptiness of side `false` and any
identity-mapped full-page prefix `[0, min k (fullPages true))` on side `true`. -/
theorem stepPopBack_prefix_fixed {st : PagePairState} {k : ℕ} (hw : st.WellBalanced)
    (hpos : 0 < st.virtLen true) (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hpref : ∀ vp < min k (st.fullPages true), st.pageOf true vp = vp) :
    let st' := (st.stepPopBack true).1
    st'.fullPages false = 0 ∧ st'.tailCount false = 0 ∧
    ∀ vp < min k (st'.fullPages true), st'.pageOf true vp = vp := by
  rw [stepPopBack_eq]
  obtain ⟨_, _, _, hfp, _, htc_o, _, hpo, _⟩ :=
    rawPopBack_valid_spec.{0} hw.valid (hw.tailCount_pos_of_virtLen hpos)
  exact prefix_fixed_of_step (rawPopBack_driftInv.{0} hw hpos).1 hfp
    ((htc_o false (by decide)).trans ht0) hpo hf0 hpref

/-- `maybeStartJob` never increases `jobPot`. -/
theorem maybeStartJob_jobPot_le (st : PagePairState) :
    st.maybeStartJob.jobPot ≤ st.jobPot := by
  by_cases hj : st.job = .idle
  · have hside (s : Bool) (j : PageJob) (hs : st.startSideJob s = some j) :
        ({ st with job := j } : PagePairState).jobPot ≤ st.jobPot := by
      unfold startSideJob at hs
      split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
        grind [jobPot, remTicks, phi]
    rw [maybeStartJob_of_idle hj]
    cases h0 : st.startSideJob false with
    | some j => exact hside false j h0
    | none =>
      cases h1 : st.startSideJob true with
      | some j => exact hside true j h1
      | none => exact le_rfl
  · rw [maybeStartJob_of_ne_idle hj]

private theorem tickOne_noncommit_pot {st s' : PagePairState} {K : ℕ}
    (hj : st.job ≠ .idle) (hps : s'.pageSize = st.pageSize)
    (hfp : s'.fullPages = st.fullPages) (htc : s'.tailCount = st.tailCount)
    (hj' : s'.job ≠ .idle) (hrem : s'.remTicks + 1 ≤ st.remTicks) :
    s'.pageSize = st.pageSize ∧
      (s'.fullPages true ≤ st.fullPages true ∧ s'.maybeStartJob.jobPot + 1 ≤ st.jobPot ∨
        s'.fullPages true = st.fullPages true + 1 ∧
          s'.maybeStartJob.jobPot + (14 * st.pageSize + 1 - 2 * K) ≤ st.jobPot) :=
  ⟨hps, Or.inl ⟨by grind, by grind [maybeStartJob_jobPot_le s', jobPot, phi]⟩⟩

/-- Each `tick` on an active job with `ActiveSideBound K` (`K ≤ 7 * B`) either decreases `jobPot`
by `≥ 1` without adding a side-`true` full page, or commits a side-`true` promotion dropping
`jobPot` by at least `14 * B + 1 - 2 * K`. -/
theorem tick_job_progress {st : PagePairState} {K : ℕ}
    (hjv : st.JobValid) (hsb : st.ActiveSideBound K)
    (hK : K ≤ 7 * st.pageSize) (hj : st.job ≠ .idle) :
    let st' := st.tick.1
    st'.pageSize = st.pageSize ∧
    (st'.fullPages true ≤ st.fullPages true ∧ st'.jobPot + 1 ≤ st.jobPot ∨
     st'.fullPages true = st.fullPages true + 1 ∧
       st'.jobPot + (14 * st.pageSize + 1 - 2 * K) ≤ st.jobPot) := by
  intro st'
  obtain ⟨hms_ps, hms_fp, _, _, _, _⟩ := maybeStartJob_meta st.tickOne.1
  rw [show st' = st.tickOne.1.maybeStartJob from rfl, hms_ps, hms_fp]
  unfold JobValid at hjv
  unfold ActiveSideBound at hsb
  unfold tickOne
  cases hjob : st.job with
  | idle => exact absurd hjob hj
  | promote s cur =>
    rw [hjob] at hjv hsb
    dsimp only
    split_ifs
    · obtain ⟨hps1, hfp1, htc1, _, _, _, _, _⟩ :=
        swapTailSlots_meta_eq st (st.tailPhys s cur) (st.totalPages * st.pageSize + cur)
      exact tickOne_noncommit_pot hj hps1 hfp1 htc1 (by rintro ⟨⟩) (by grind [remTicks])
    · have hphi := phi_eq_add_other (st := st) (st' := st.commitPromoteState s) (s := s) rfl
        (fun _ h => Function.update_of_ne h ..) (fun _ h => Function.update_of_ne h ..)
      have hpot := maybeStartJob_jobPot_le (st.commitPromoteState s)
      dsimp only [commitPromoteState] at hphi hpot ⊢
      cases s
      · exact ⟨rfl, Or.inl ⟨by simp, by grind [jobPot, remTicks, dev]⟩⟩
      · exact ⟨rfl, Or.inr ⟨by simp, by grind [jobPot, remTicks, dev]⟩⟩
  | demoteSwap s cur =>
    rw [hjob] at hjv
    dsimp only at hjv ⊢
    split_ifs
    · exact tickOne_noncommit_pot hj rfl rfl rfl (by rintro ⟨⟩) (by grind [remTicks])
    · exact tickOne_noncommit_pot hj rfl rfl rfl (by simp [commitDemoteSwapState])
        (by
          dsimp only [commitDemoteSwapState, swapPhysPages]
          grind [remTicks])
  | demoteBuild s cur =>
    rw [hjob] at hjv hsb
    dsimp only
    split_ifs
    · exact tickOne_noncommit_pot hj rfl rfl rfl (by rintro ⟨⟩) (by grind [remTicks])
    · have hphi := phi_eq_add_other (st := st) (st' := st.commitDemoteBuildState s) (s := s) rfl
        (fun _ h => Function.update_of_ne h ..) (fun _ h => Function.update_of_ne h ..)
      have hpot := maybeStartJob_jobPot_le (st.commitDemoteBuildState s)
      dsimp only [commitDemoteBuildState] at hphi hpot ⊢
      cases s <;> exact ⟨rfl, Or.inl ⟨by simp, by grind [jobPot, remTicks, dev]⟩⟩

end Cslib.DataStructure.WordRAM.Resizable.PagePairState
