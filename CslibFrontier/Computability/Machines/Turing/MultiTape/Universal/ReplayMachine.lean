/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.IndexedReplay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PrivateBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Sum
import CslibFrontier.Tactic.Degree

/-!
# A native replay machine for private jobs

The replay scans the indexed guess word from left to right. It retains the current tape
configuration, or the final sign and the requirement for zero padding. The configuration
encoding grows linearly along the run, so the native iteration of the cubic transition
has quartic time in the combined encoded job and witness length. This supports
the private-job construction of #8623.

## Main definitions

* `Turing.MultiTapeTM.Universal.Signed.replaySign`: the sign of the replay on one word.

## Main results

* `Turing.MultiTapeTM.Universal.Signed.replaySign_eq`: exact agreement with indexed replay.
* `Turing.MultiTapeTM.Universal.Signed.replaySign_degree`: the native machine's quartic bound.
* `Turing.MultiTapeTM.Universal.Signed.count_accepting_eq_sum_replaySign`: its positive
  witness sum equals the private job's acceptance count.
-/

public section

namespace Turing.MultiTapeTM.Universal.Signed

/-- Intermediate replay status: either a halted sign (`inl`) or an active state (`inr`). -/
abbrev Status := Sum SignType State

/-- Sum encoding of `Status` pairing `encSign` with `eState`. -/
abbrev eStatus : Status ↪ List Bool := encSum encSign eState

/-- Enforce zero padding after a halted sign while leaving active states unchanged. -/
@[expose] def checkPadding (b : Bool) : Status → Status
  | .inl a => .inl (if b then .zero else a)
  | .inr s => .inr s

/-- Advance the replay status by one witness bit `b`. -/
@[expose] def scanIndex (d : Desc) (x : List ℕ) (z : Status) (b : Bool) : Status :=
  checkPadding b (z.elim Sum.inl (fun s => indexedTick d x s b))

/-- Extract the final sign after scanning all witness bits, taking one final zero-indexed tick if
still running. -/
@[expose] def finishScan (d : Desc) (x : List ℕ) (z : Status) : SignType :=
  z.elim id (fun s => (indexedTick d x s false).getLeft?.getD .zero)

private theorem fold_scanIndex_halted (d : Desc) (x : List ℕ) (a : SignType) (bs : List Bool) :
    bs.foldl (scanIndex d x) (.inl a) =
      .inl (if bs.all (!·) then a else .zero) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp [scanIndex, checkPadding, ih]
    · cases h : bs.all (!·) <;> simp [scanIndex, checkPadding, ih, h]

private theorem finish_fold_scan (d : Desc) (x : List ℕ) (s : State) (bs : List Bool) :
    (finishScan d x (bs.foldl (scanIndex d x) (.inr s)) : ℤ) = indexedReplay d x s bs := by
  induction bs generalizing s with
  | nil =>
    cases h : indexedTick d x s false <;> simp [finishScan, indexedReplay, h]
  | cons b bs ih =>
    cases h : indexedTick d x s b with
    | inl sign =>
      simp only [List.foldl_cons, scanIndex, Sum.elim_inr, h, checkPadding, fold_scanIndex_halted,
        finishScan, Sum.elim_inl, id_eq, indexedReplay]
      cases b <;> cases hd : bs.all (!·) <;> simp [hd]
    | inr s' =>
      simpa only [List.foldl_cons, scanIndex, Sum.elim_inr, h, checkPadding, indexedReplay]
        using ih s'

/-- Any tape-changing indexed tick fires a selected action occurrence of the original table. -/
private theorem exists_action_of_indexedTick (d : Desc) (x : List ℕ) (s s' : State) (b : Bool)
    (h : indexedTick d x s b = .inr s') :
    ∃ e ∈ d.table, s' = advance x s e.2 := by
  have emit (q : ℕ) (a : Act) (ha : a ∈ actions d (s.cfg.key x q))
      (h' : s' = advance x s a) : ∃ e ∈ d.table, s' = advance x s e.2 := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact ⟨e, (List.mem_filter.mp he).1, h'⟩
  rw [indexedTick_eq, move] at h
  cases hq : s.cfg.state with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    rcases hm : actions d (s.cfg.key x q) with _ | ⟨a, _ | ⟨a', _ | ⟨c, cs⟩⟩⟩
    · simp [hm] at h
    · cases b
      · exact emit q a (hm ▸ List.mem_cons_self ..) (by simpa [hm, eq_comm] using h)
      · simp [hm] at h
    · cases b
      · exact emit q a (hm ▸ List.mem_cons_self ..) (by simpa [hm, eq_comm] using h)
      · exact emit q a' (hm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
          (by simpa [hm, eq_comm] using h)
    · simp [hm] at h

private def Within (d : Desc) (x : List ℕ) (j : ℕ) (z : Status) : Prop :=
  ∀ s, z = .inr s → Inv (descLen d) x.length j s.cfg ∧ s.output.length ≤ j ∧
    ∀ o ∈ s.output, o ≤ descLen d

private theorem Within.step {d : Desc} {x : List ℕ} {j : ℕ} {z : Status}
    (hz : Within d x j z) (b : Bool) : Within d x (j + 1) (scanIndex d x z b) := by
  intro s' hout
  cases z with
  | inl a => simp [scanIndex, checkPadding] at hout
  | inr s =>
    obtain ⟨hc, hlen, hval⟩ := hz s rfl
    cases ha : indexedTick d x s b with
    | inl a => simp [scanIndex, checkPadding, ha] at hout
    | inr q =>
      have hq : q = s' := by simpa [scanIndex, checkPadding, ha] using hout
      obtain ⟨e, he, hs'⟩ := exists_action_of_indexedTick d x s s' b (hq ▸ ha)
      refine ⟨hs' ▸ hc.apply he, ?_, ?_⟩
      · rw [hs']
        simp only [advance, List.length_append]
        cases e.2.output <;> simp <;> omega
      · rw [hs']
        intro o ho
        simp only [advance, List.mem_append, Option.mem_toList] at ho
        rcases ho with h | h
        · exact hval o h
        · simpa only [h, Option.getD_some] using output_le he

private theorem within_fold (d : Desc) (x : List ℕ) (bs : List Bool) (z : Status)
    (j : ℕ) (hz : Within d x j z) : Within d x (j + bs.length) (bs.foldl (scanIndex d x) z) := by
  induction bs generalizing j z with
  | nil => exact hz
  | cons b bs ih =>
    have hj : j + 1 + bs.length = j + (bs.length + 1) := by omega
    rw [List.foldl_cons, List.length_cons, ← hj]
    exact ih (scanIndex d x z b) (j + 1) (hz.step b)

private theorem within_start (d : Desc) (x : List ℕ) : Within d x 0 (.inr (initial d)) := by
  rintro s h
  cases h
  exact ⟨inv_init d x, by simp [initial], by simp [initial]⟩

private abbrev statusLinearFactor (D : ℕ) :=
  2 * (cfgBound D 0 0 + 2 + 2 * D * (2 + 6 * (2 * D + 3))) + (2 * D + 1) + 2

private theorem linear_status_bound (d : Desc) (x : List ℕ) (j : ℕ) (z : Status)
    (hz : Within d x j z) :
    (eStatus z).length ≤ statusLinearFactor (descLen d) *
      ((encList encUnary x).length + j + 1) := by
  let N := (encList encUnary x).length
  let D := descLen d
  let A := cfgBound D 0 0
  let B := 2 * D * (2 + 6 * (2 * D + 3))
  let C := A + 2 + B
  change _ ≤ (2 * C + (2 * D + 1) + 2) * (N + j + 1)
  have hpos : 1 ≤ N + j + 1 := by omega
  cases z with
  | inl a =>
    have ha : (eStatus (.inl a)).length ≤ 2 := by cases a <;> decide
    exact ha.trans ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hpos))
  | inr s =>
    obtain ⟨hc, ho, hs⟩ := hz s rfl
    have hcfg : (eCfg s.cfg).length ≤ cfgBound D N j := by
      have hctx := length_eCtx_le d x hc
      simp only [eCtx, length_encProd, descLen, ctxBound] at hctx
      simpa only [D, N, descLen] using Nat.le_of_add_le_add_left hctx
    have he := hcfg.trans (show cfgBound D N j ≤ C * (N + j + 1) from
      calc
        _ = A + 2 * N + B * j := by dsimp [A, B, D]; ring
        _ ≤ A * (N + j + 1) + 2 * (N + j + 1) +
            B * (N + j + 1) := by
          exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ hpos)
            (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega))
        _ = _ := by dsimp [C]; ring)
    have hsize := length_encList_le encUnary s.output (b := D) fun o ho => by
      simpa only [encUnary_apply, List.length_replicate] using hs o ho
    have htotal := hsize.trans
      (Nat.mul_le_mul_right (2 * D + 1) (ho.trans (show j ≤ N + j + 1 by omega)))
    change ((encSum encSign eState) (.inr s)).length ≤ _
    have hcalc : ((encSum encSign eState) (.inr s)).length =
        2 * (eCfg s.cfg).length + ((encList encUnary) s.output).length + 2 := by
      simp only [encSum_inr, List.length_cons, eState_apply, length_encProd]
      omega
    rw [hcalc]
    calc
      _ ≤ 2 * (C * (N + j + 1)) + (N + j + 1) * (2 * D + 1) +
          2 * (N + j + 1) := by gcongr; omega
      _ = _ := by ring

/-- Uniform cubic-in-description-and-input bound on the encoded intermediate status after scanning
any prefix `bs` from the initial state. -/
theorem length_eStatus_foldl_scanIndex_le (d : Desc) (x : List ℕ) (bs : List Bool) :
    (eStatus (bs.foldl (scanIndex d x) (.inr (initial d)))).length ≤
      200 * ((eDesc d).length + 1) ^ 2 * ((encList encUnary x).length + bs.length + 1) := by
  have hz := within_fold d x bs (.inr (initial d)) 0 (within_start d x)
  have hbound := linear_status_bound d x _ _ hz
  have hC : statusLinearFactor (descLen d) ≤ 200 * (descLen d + 1) ^ 2 := by
    dsimp only [statusLinearFactor, cfgBound, tapeBound]
    nlinarith [Nat.zero_le ((descLen d) ^ 2)]
  rw [Nat.zero_add] at hbound
  exact hbound.trans (Nat.mul_le_mul_right _ hC)

private abbrev StepArgs := (List ℕ × Status) × Bool

private abbrev eStepArgs : StepArgs ↪ List Bool :=
  encProd (encProd (encList encUnary) eStatus) encBool

private def packedTick (d : Desc) (p : StepArgs) : TickInput :=
  ⟨p.1.1, p.1.2.getRight?.getD (initial d), p.2⟩

/-- Enforcing zero padding on a replay status takes linear time and linear output size. -/
theorem pad_degree :
    ComputableInDegree (fun p : Status × Bool => checkPadding p.2 p.1)
      (encProd eStatus encBool) eStatus 1 1 := by
  have hidx := ComputableInDegree.snd eStatus encBool
  have hstat := ComputableInDegree.fst eStatus encBool
  have hleft := (ComputableInOWithOutput.isLeft_deg encSign eState).comp hstat
  have hzero := ComputableInDegree.const (encIn := encProd eStatus encBool)
    (encMid := eStatus) (Sum.inl SignType.zero)
  have hif := ComputableInDegree.ite_le hleft hzero hstat (d := 1) (e := 1)
    (by decide) (by decide)
  refine (ComputableInDegree.ite_le hidx hif hstat (by decide) (by decide)).of_enc_eq fun p => ?_
  obtain ⟨a | b, bit⟩ := p <;> cases bit <;> rfl

private theorem scanIndex_degree (d : Desc) :
    ComputableInDegree (fun p : StepArgs => scanIndex d p.1.1 p.1.2 p.2) eStepArgs eStatus 3 1 := by
  have hin : ComputableInDegree (packedTick d) eStepArgs eTickInput 1 1 := by degree [packedTick]
  have hstatus : ComputableInDegree (fun p : StepArgs => p.1.2) eStepArgs eStatus 1 1 := by degree
  have hbit : ComputableInDegree (fun p : StepArgs => p.2) eStepArgs encBool 1 1 := by degree
  have hright := (ComputableInOWithOutput.isRight_deg encSign eState).comp hstatus
  have hmove := (indexedTick_degree d).comp hin
  have hrun := ComputableInDegree.ite_le hright hmove hstatus (d := 3) (e := 1)
    (by decide) (by decide)
  refine ((pad_degree.comp (hrun.prod hbit)).mono (by decide) (by decide)).of_enc_eq fun p => ?_
  obtain ⟨⟨x, a | b⟩, i⟩ := p <;> rfl

private def lastTick (d : Desc) (p : List ℕ × Status) : TickInput :=
  ⟨p.1, p.2.getRight?.getD (initial d), false⟩

private theorem finishScan_degree (d : Desc) :
    ComputableInDegree (fun p : List ℕ × Status => finishScan d p.1 p.2)
      (encProd (encList encUnary) eStatus) encSign 3 1 := by
  have hin : ComputableInDegree (lastTick d) (encProd (encList encUnary) eStatus) eTickInput 1 1 :=
    by degree [lastTick]
  have hstatus := ComputableInDegree.snd (encList encUnary) eStatus
  have hright := (ComputableInOWithOutput.isRight_deg encSign eState).comp hstatus
  have hmove := (indexedTick_degree d).comp hin
  have hd := (ComputableInDegree.optionGetD encSign SignType.zero).comp
    (ComputableInOWithOutput.getLeft?_deg encSign eState)
  have hr := hd.comp hmove
  have hl := hd.comp hstatus
  refine (ComputableInDegree.ite_le hright hr hl (by decide) (by decide)).of_enc_eq fun p => ?_
  obtain ⟨x, a | b⟩ := p <;> rfl

/-- A framed product of the unary job list and the chronological list of Boolean choices.
The product encoding delimits the first component before appending the second. -/
abbrev eReplayArgs : (List ℕ × List Bool) ↪ List Bool :=
  encProd (encList encUnary) (encList encBool)

/-- Fold `scanIndex` across all witness bits starting from `initial d`. -/
@[expose] def scanAll (d : Desc) (p : List ℕ × List Bool) : Status :=
  p.2.foldl (scanIndex d p.1) (.inr (initial d))

private theorem scanAll_degree (d : Desc) :
    ComputableInDegree (scanAll d) eReplayArgs eStatus 4 1 := by
  let K := statusLinearFactor (descLen d)
  have hB : DegreeBounded (fun p => (eReplayArgs p).length)
      (fun p => K * ((eReplayArgs p).length + 1)) 1 := ⟨K, fun p => by simp⟩
  refine ComputableInDegree.foldlWith (step := scanIndex d)
    (ComputableInDegree.fst (encList encUnary) (encList encBool))
    (ComputableInDegree.snd (encList encUnary) (encList encBool))
    (ComputableInDegree.const (encMid := eStatus) (.inr (initial d)))
    (scanIndex_degree d) hB ?_
  intro p i _
  have hi := within_fold d p.1 (p.2.take i) (.inr (initial d)) 0 (within_start d p.1)
  refine (linear_status_bound d p.1 _ _ hi).trans (Nat.mul_le_mul_left _ ?_)
  have := length_le_length_encList encBool p.2
  simp only [eReplayArgs, length_encProd, List.length_take]
  omega

/-- The sign of one replayed private path. The word length supplies its simulated clock. -/
@[expose] def replaySign (d : Desc) (p : List ℕ × List Bool) : SignType :=
  finishScan d p.1 (scanAll d p)

/-- The physical replay is the indexed signed verifier, including timed-out paths. -/
theorem replaySign_eq (d : Desc) (job : List ℕ) (bits : List Bool) :
    (replaySign d (job, bits) : ℤ) = indexedReplay d job (initial d) bits :=
  finish_fold_scan d job (initial d) bits

/-- A native multitape machine replays the entire private word in quartic time in the combined
encoded length of the job and its guess word. Its final encoded sign has constant length. -/
theorem replaySign_degree (d : Desc) :
    ComputableInDegree (replaySign d) eReplayArgs encSign 4 0 := by
  have h := (finishScan_degree d).comp ((ComputableInDegree.fst (encList encUnary)
    (encList encBool)).prod (scanAll_degree d))
  refine ⟨(h.mono (d' := 4) (e' := 1) (by decide) (by decide)).1, ?_⟩
  refine ⟨1, fun p => ?_⟩
  change (encSign (replaySign d p)).length ≤ 1 * ((eReplayArgs p).length + 1) ^ 0
  simp only [pow_zero, Nat.mul_one]
  cases replaySign d p <;> decide

open Turing.SignedReplay

/-- The native replay verifier counts exactly the positive private completions under the
specified per-job clock. -/
theorem count_accepting_eq_sum_replaySign (d : Desc) (job : List ℕ) (t : ℕ) :
    count (PrivateBatch.accepting (move d job)) t (initial d) =
      ∑ w : Fin t → Bool,
        if replaySign d (job, List.ofFn w) = .pos then (1 : ℤ) else 0 := by
  let wanted (a : SignType) := if a = .pos then SignType.pos else SignType.zero
  let indicator (a : ℤ) : ℤ := if a = 1 then 1 else 0
  have hsign (a : SignType) : indicator (a : ℤ) = (wanted a : ℤ) := by
    cases a <;> decide
  let move' (z : State) : Move State :=
    match move d job z with | .halt sign => .halt (wanted sign) | m => m
  have hm : move' = PrivateBatch.accepting (move d job) := by
    funext z
    unfold move' PrivateBatch.accepting
    cases move d job z with
    | halt sign => cases sign <;> rfl
    | step | request => rfl
  have h := sum_indexedReplay_map d job (initial d) t indicator wanted hsign rfl
  change (∑ w : Fin t → Bool, indicator (indexedReplay d job (initial d) (List.ofFn w))) =
    count move' t (initial d) at h
  rw [hm] at h
  apply h.symm.trans
  apply Finset.sum_congr rfl
  intro w _
  rw [← replaySign_eq]
  cases replaySign d (job, List.ofFn w) <;> decide

end Turing.MultiTapeTM.Universal.Signed
