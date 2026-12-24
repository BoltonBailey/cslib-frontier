/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup.Internal.Verifier
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwoChain
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Foundations.Data.Nat.Bits

/-!
# Canonical epoch views, local checker correctness, and verifier soundness

Internal soundness module for the PPST (1983) `Σ₄TIME` speedup:

* `Cslib.Complexity.PPST.trueRun`, `Cslib.Complexity.PPST.trueSched`,
  `Cslib.Complexity.PPST.trueView`: canonical deterministic `b`-step epoch configurations, block
  schedule, and leaving `EpochView`s for a deterministic multitape Turing machine `M`.
* `Cslib.Complexity.PPST.checkLocalEpoch_complete`: completeness of `checkLocalEpoch` on honest
  `trueView` encodings along `trueSched M b q x`.
* `Cslib.Complexity.PPST.ppstVerifier_sound`: two-level strong induction proving that any `u₁`
  withstanding all universal challenges `(w₂, w₄)` of length `L` certifies `x ∈ A`.
-/

namespace Cslib.Complexity.PPST

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open Cslib.Complexity Cslib.Complexity.HPV

/-! ### Part 1: Canonical deterministic block run and window slots -/

@[expose] public section

noncomputable section

/-- Configuration of deterministic machine `M` at epoch boundary `i` (block width `b`). -/
def trueRun {k : ℕ} {State : Type} (M : MultiTapeTM k Bool State) (b q : ℕ) (x : List Bool)
    (i : ℕ) : Cfg k Bool State x :=
  (MultiTapePTM.ofDeterministic M).intervalStart b (List.replicate (q * b) false)
    (Cfg.init M.q₀ x) i

/-- Deterministic `q`-epoch block schedule of `M` on input `x` with block width `b`. -/
def trueSched {k : ℕ} {State : Type} (M : MultiTapeTM k Bool State) (b q : ℕ) (x : List Bool) :
    Schedule k q :=
  (MultiTapePTM.ofDeterministic M).schedule b q (List.replicate (q * b) false) (Cfg.init M.q₀ x)

/-- Leaving `EpochView` of epoch `i` along `trueRun M b q x` relative to schedule `σ`. -/
def trueView {k : ℕ} {State : Type} (M : MultiTapeTM k Bool State) (b q : ℕ)
    (x : List Bool) (σ : Schedule k q) (i : Fin q) : EpochView k State :=
  ⟨controlData ((trueRun M b q x (i.val + 1)).blockControl b),
   fun h => windowCells b
     ((trueRun M b q x (i.val + 1)).windowContents b (scheduleBlock σ i.val) h)⟩

end

end

public section

private lemma signType_eq_of_block_eq {b : ℕ} {J : ℤ} {s₁ s₂ : SignType} {o₁ o₂ : ℕ}
    (h₁ : o₁ < b) (h₂ : o₂ < b)
    (heq : (b : ℤ) * (J + (s₁ : ℤ)) + (o₁ : ℤ) = (b : ℤ) * (J + (s₂ : ℤ)) + (o₂ : ℤ)) :
    s₂ = s₁ ∧ o₁ = o₂ := by
  rw [mul_add, mul_add] at heq
  have hs : s₂ = s₁ := by
    cases s₁ <;> cases s₂ <;> simp at heq <;> first | rfl | omega
  subst hs
  exact ⟨rfl, by omega⟩

private theorem ofBits_append_replicate_false (n m : ℕ) :
    ofBits (encNat n ++ List.replicate m false) = n := by
  have hrep : (List.replicate m false).foldr Nat.bit 0 = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  rw [ofBits, List.foldr_append, hrep]
  exact Nat.foldr_bit_bits n

private lemma exists_padded_encNat {pos L : ℕ} (h : pos < L) :
    ∃ w : List Bool, w.length = L ∧ ofBits w = pos := by
  have hsz : pos.size ≤ L := (Nat.size_le.mpr Nat.lt_two_pow_self).trans h.le
  refine ⟨encNat pos ++ List.replicate (L - pos.size) false, ?_,
    ofBits_append_replicate_false pos _⟩
  simp only [List.length_append, List.length_replicate, length_encNat_eq_size]
  omega

private lemma extractSlot_windowCells {b : ℕ} (hb : 0 < b)
    (w : Fin 3 → ZMod b → Option Bool) (d : Fin 3) :
    extractSlot b (windowCells b w) d = (List.range b).map fun r : ℕ => w d (r : ZMod b) := by
  have : NeZero b := ⟨Nat.ne_of_gt hb⟩
  refine List.ext_getElem ?_ fun r _ h₂ => ?_
  · simp only [extractSlot, windowCells, List.length_take, List.length_drop, List.length_map,
      List.length_range]
    have := d.isLt
    exact Nat.min_eq_left (Nat.le_sub_of_add_le (by nlinarith))
  · have hr_lt : r < b := by simpa only [List.length_map, List.length_range] using h₂
    have hdiv : (d.val * b + r) / b = d.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr_lt, zero_add]
    have hlt3 : (d.val * b + r) / b < 3 := hdiv.symm ▸ d.isLt
    simp only [extractSlot, windowCells, List.getElem_take, List.getElem_drop,
      List.getElem_map, List.getElem_range]
    rw [dite_eq_left hlt3, (Fin.ext hdiv : (⟨(d.val * b + r) / b, hlt3⟩ : Fin 3) = d)]
    simp [Nat.cast_add, Nat.cast_mul]

private lemma windowCells_eq_append_slots {b : ℕ} (hb : 0 < b) (w : Fin 3 → ZMod b → Option Bool) :
    windowCells b w =
      (List.range b).map (fun r : ℕ => w 0 (r : ZMod b)) ++
      (List.range b).map (fun r : ℕ => w 1 (r : ZMod b)) ++
      (List.range b).map (fun r : ℕ => w 2 (r : ZMod b)) := by
  rw [← extractSlot_windowCells hb w 0, ← extractSlot_windowCells hb w 1,
    ← extractSlot_windowCells hb w 2]
  set l := windowCells b w
  have hl : l.length = 3 * b := by simp [l, windowCells]
  have h2 : (l.drop (2 * b)).take b = l.drop (2 * b) := by
    apply List.take_of_length_le
    rw [List.length_drop, hl]
    omega
  simp only [extractSlot, Fin.val_zero, zero_mul, List.drop_zero, Fin.val_one, one_mul, Fin.val_two]
  rw [h2, List.append_assoc, show 2 * b = b + b by omega, ← List.drop_drop,
    List.take_append_drop, List.take_append_drop]

private lemma controlData_trueRun_zero {k b q : ℕ} {State : Type}
    (M : MultiTapeTM k Bool State) (x : List Bool) :
    controlData ((trueRun M b q x 0).blockControl b) = ⟨some M.q₀, fun _ => 0, .empty⟩ := by
  simp only [trueRun, intervalStart_zero, Cfg.blockControl, controlData, Cfg.headPos_init,
    Int.cast_zero, ZMod.val_zero]
  rfl

private lemma workWindow_eq_of_prevProviders {k b q : ℕ} {State : Type}
    [Finite State] [NeZero b] (M : MultiTapeTM k Bool State)
    (hb_pos : 0 < b) (x : List Bool) (σ : Schedule k q) (u : Fin q)
    (prev_u : Fin k × Fin 3 → Option (ℕ × Fin 3))
    (workOpts : Fin k × Fin 3 → Option (List Bool))
    (hblk_eq : ∀ i' ≤ u.val, (trueRun M b q x i').blockIndex b = scheduleBlock σ i')
    (hprev_eq : ∀ h d, prev_u (h, d) = (prevSlot σ u h d).map fun p => (p.1.val, p.2))
    (hprov_win : ∀ h d u' d', prevSlot σ u h d = some (u', d') →
      ∃ raw, workOpts (h, d) = some raw ∧
        ((decoderEpochView k State).decode raw).win h = (trueView M b q x σ u').win h)
    (h : Fin k) :
    assembleWorkWindow State b prev_u workOpts h =
      windowCells b ((trueRun M b q x u.val).windowContents b (scheduleBlock σ u.val) h) := by
  rw [assembleWorkWindow, windowCells_eq_append_slots hb_pos]
  have hslot (d : Fin 3) :
      (match prev_u (h, d) with
        | none => List.replicate b none
        | some (_, d') =>
          extractSlot b (((decoderEpochView k State).decode ((workOpts (h, d)).getD [])).win h)
            d') =
      (List.range b).map fun r : ℕ =>
        (trueRun M b q x u.val).windowContents b (scheduleBlock σ u.val) h d (r : ZMod b) := by
    have huntouched (i₁ : ℕ) (hi₁ : i₁ ≤ u.val)
        (hnot : ∀ i'' : Fin q, i₁ ≤ i''.val → i''.val < u.val →
          ¬ InWindow σ h (portBlock σ u h d) i'') (r : ZMod b) :
        (trueRun M b q x u.val).workTapes h (b * portBlock σ u h d + r.val) =
          (trueRun M b q x i₁).workTapes h (b * portBlock σ u h d + r.val) := by
      refine (MultiTapePTM.ofDeterministic M).workTapes_intervalStart_eq_of_notMem_blockWindow
        hb_pos (List.replicate (q * b) false) (Cfg.init M.q₀ x) hi₁ fun i'' hi'' hi''u =>
          MultiTapePTM.notMem_blockWindow ?_ r
      change ¬ |(trueRun M b q x i'').blockIndex b (some h) - portBlock σ u h d| ≤ 1
      rw [hblk_eq i'' hi''u.le]
      exact hnot ⟨i'', hi''u.trans u.isLt⟩ hi'' hi''u
    rw [hprev_eq h d]
    cases hpv : prevSlot σ u h d with
    | none =>
      rw [Option.map_none, show List.replicate b (none : Option Bool) =
        (List.range b).map (fun _ => none) from List.ext_getElem (by simp) fun _ _ _ => by simp]
      refine List.map_congr_left fun r _ => ?_
      change none =
        (trueRun M b q x u.val).workTapes h (b * portBlock σ u h d + ((r : ZMod b).val : ℤ))
      rw [huntouched 0 (Nat.zero_le _) (fun i'' _ hi'' => prevSlot_eq_none_iff.mp hpv i'' hi'') _]
      simp [trueRun, MultiTapePTM.intervalStart_zero, Cfg.init]
    | some p' =>
      obtain ⟨hu'u, hpb, hbet⟩ := prevSlot_eq_some_iff.mp hpv
      obtain ⟨raw, hraw, hwin⟩ := hprov_win h d p'.1 p'.2 hpv
      rw [Option.map_some, hraw, Option.getD_some, hwin]
      dsimp only [trueView]
      rw [extractSlot_windowCells hb_pos]
      refine List.map_congr_left fun r _ => ?_
      change (trueRun M b q x (p'.1.val + 1)).workTapes h
          (b * portBlock σ p'.1 h p'.2 + ((r : ZMod b).val : ℤ)) =
        (trueRun M b q x u.val).workTapes h (b * portBlock σ u h d + ((r : ZMod b).val : ℤ))
      rw [hpb, huntouched (p'.1.val + 1) hu'u
        (fun i'' h1 h2 => hbet i'' (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr h2)) _]
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (hslot 0) (hslot 1)) (hslot 2)

private lemma inputHead_shift_bounds {k b : ℕ} {State : Type} [NeZero b]
    (hb_pos : 0 < b) {x : List Bool} (cfg : Cfg k Bool State x) :
    (-1 : ℤ) ≤ (b : ℤ) * cfg.blockIndex b none + (controlData (cfg.blockControl b)).offsets none ∧
    (b : ℤ) * cfg.blockIndex b none + (controlData (cfg.blockControl b)).offsets none ≤ x.length ∧
    extractXWin x b (cfg.blockIndex b none) =
      (x.drop ((b : ℤ) * (cfg.blockIndex b none - 1)).toNat).take (3 * b) := by
  have hcoord : (b : ℤ) * cfg.blockIndex b none +
      ((controlData (cfg.blockControl b)).offsets none : ℤ) = (cfg.inputPos.val : ℤ) - 1 := by
    change (b : ℤ) * cfg.blockIndex b none + ((cfg.blockControl b).offsets none).val = _
    rw [← Cfg.headPos_none]
    simp only [Cfg.blockIndex, Cfg.blockControl, ZMod.val_intCast]
    exact Int.mul_ediv_add_emod _ _
  have hip := cfg.inputPos.isLt
  have hbase : ((b : ℤ) * (cfg.blockIndex b none - 1)).toNat ≤ x.length + 1 := by
    rcases le_or_gt (cfg.blockIndex b none) 1 with hJ | hJ
    · rw [Int.toNat_of_nonpos (by nlinarith)]
      exact Nat.zero_le _
    · have : (b : ℤ) * (cfg.blockIndex b none - 1) ≤ (cfg.inputPos.val : ℤ) - 1 := by nlinarith
      omega
  exact ⟨by omega, by omega, by simp only [extractXWin, Nat.min_eq_left hbase]⟩

private lemma trueRun_localIntervalStepData {k b q : ℕ} {State : Type} [NeZero b]
    (M : MultiTapeTM k Bool State) (hb_pos : 0 < b) (x : List Bool) (u : Fin q) :
    (MultiTapePTM.ofDeterministic M).LocalIntervalStepData b x
      ((trueRun M b q x u.val).blockIndex b) (trueSched M b q x u)
      (controlData ((trueRun M b q x u.val).blockControl b))
      (fun h => windowCells b
        ((trueRun M b q x u.val).windowContents b ((trueRun M b q x u.val).blockIndex b) h))
      (controlData ((trueRun M b q x (u.val + 1)).blockControl b))
      (fun h => windowCells b
        ((trueRun M b q x (u.val + 1)).windowContents b ((trueRun M b q x u.val).blockIndex b) h))
      (List.replicate b false) := by
  let P : MultiTapePTM k Bool State := MultiTapePTM.ofDeterministic M
  have hcoins : ((List.replicate (q * b) false).drop (u.val * b)).take b =
      List.replicate b false := by
    have hle : u.val * b + b ≤ q * b := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right b u.isLt
    simp only [List.drop_replicate, List.take_replicate,
      Nat.min_eq_left (by omega : b ≤ q * b - u.val * b)]
  have hsucc : trueRun M b q x (u.val + 1) =
      P.stepCoins (List.replicate b false) (trueRun M b q x u.val) := by
    change P.intervalStart b _ _ (u.val + 1) = _
    rw [P.intervalStart_succ, hcoins]
    rfl
  rw [P.localIntervalStepData_iff, ← P.intervalStep_iff_localIntervalStep,
    P.intervalStep_view_iff b _ (by simp), ← hsucc]
  refine ⟨rfl, rfl, fun head => ?_⟩
  have hsc := P.coe_schedule hb_pos q (List.replicate (q * b) false) (Cfg.init M.q₀ x) u head
  simp only [P, Cfg.blockIndex, trueRun, trueSched] at hsc ⊢
  omega

/-! ### Part 2: Local epoch checker soundness and completeness -/

private lemma localIntervalStepData_of_providers {k b q : ℕ} {State : Type}
    [Finite State] [NeZero b] (M : MultiTapeTM k Bool State)
    (hb_pos : 0 < b) (x : List Bool) (σ : Schedule k q) (u : Fin q)
    (prev_u : Fin k × Fin 3 → Option (ℕ × Fin 3))
    (ctrlOpt : Option (List Bool)) (workOpts : Fin k × Fin 3 → Option (List Bool))
    (cOut : ControlData k State) (wOut : Fin k → List (Option Bool))
    (hblk_eq : ∀ i' ≤ u.val, (trueRun M b q x i').blockIndex b = scheduleBlock σ i')
    (hprev_eq : ∀ h d, prev_u (h, d) = (prevSlot σ u h d).map fun p => (p.1.val, p.2))
    (hcIn_eq : (if u.val = 0 then (⟨some M.q₀, fun _ => 0, .empty⟩ : ControlData k State)
      else ((decoderEpochView k State).decode (ctrlOpt.getD [])).ctrl) =
      controlData ((trueRun M b q x u.val).blockControl b))
    (hprov_win : ∀ h d u' d', prevSlot σ u h d = some (u', d') →
      ∃ raw, workOpts (h, d) = some raw ∧
        ((decoderEpochView k State).decode raw).win h = (trueView M b q x σ u').win h) :
    (MultiTapePTM.ofDeterministic M).LocalIntervalStepData b
        (extractXWin x b (scheduleBlock σ u.val none))
        (Function.update (scheduleBlock σ u.val) none (min (scheduleBlock σ u.val none) 1))
        (σ u)
        (if u.val = 0 then ⟨some M.q₀, fun _ => 0, .empty⟩
          else ((decoderEpochView k State).decode (ctrlOpt.getD [])).ctrl)
        (assembleWorkWindow State b prev_u workOpts) cOut wOut (List.replicate b false) ↔
      (MultiTapePTM.ofDeterministic M).LocalIntervalStepData b x
        ((trueRun M b q x u.val).blockIndex b) (σ u)
        (controlData ((trueRun M b q x u.val).blockControl b))
        (fun h => windowCells b
          ((trueRun M b q x u.val).windowContents b ((trueRun M b q x u.val).blockIndex b) h))
        cOut wOut (List.replicate b false) := by
  obtain ⟨hin_lo, hin_hi, hxwin_eq⟩ := inputHead_shift_bounds hb_pos (trueRun M b q x u.val)
  have hwIn_eq : assembleWorkWindow State b prev_u workOpts = fun h => windowCells b
      ((trueRun M b q x u.val).windowContents b (scheduleBlock σ u.val) h) :=
    funext fun h => workWindow_eq_of_prevProviders M hb_pos x σ u prev_u workOpts
      hblk_eq hprev_eq hprov_win h
  rw [hcIn_eq, hwIn_eq, ← hblk_eq u.val le_rfl, hxwin_eq]
  exact localIntervalStepData_shift_iff (MultiTapePTM.ofDeterministic M) hb_pos x
    ((trueRun M b q x u.val).blockIndex b) (σ u) _ _ cOut wOut (by simp) (ZMod.val_lt _)
    hin_lo hin_hi

private lemma checkLocalEpoch_sound {k b q : ℕ} {State : Type}
    [Finite State] [DecidableEq State] [NeZero b] (M : MultiTapeTM k Bool State)
    (hb_pos : 0 < b) (x : List Bool) (σ : Schedule k q) (u : Fin q)
    (prev_u : Fin k × Fin 3 → Option (ℕ × Fin 3))
    (outRaw : List Bool) (ctrlOpt : Option (List Bool))
    (workOpts : Fin k × Fin 3 → Option (List Bool))
    (hcheck : checkLocalEpoch M ⟨b, scheduleBlock σ u.val, σ u, u.val, prev_u,
      extractXWin x b (scheduleBlock σ u.val none), outRaw, ctrlOpt, workOpts⟩ = true)
    (hprev_eq : ∀ h d, prev_u (h, d) = (prevSlot σ u h d).map fun p => (p.1.val, p.2))
    (hctrl_prov : u.val ≠ 0 → ∀ raw, ctrlOpt = some raw →
      (∀ j : Fin q, j.val < u.val → trueSched M b q x j = σ j) ∧
      ((decoderEpochView k State).decode raw).ctrl =
        controlData ((trueRun M b q x u.val).blockControl b))
    (hwork_prov : ∀ h d u' d', prevSlot σ u h d = some (u', d') →
      ∀ raw, workOpts (h, d) = some raw →
        ((decoderEpochView k State).decode raw).win h = (trueView M b q x σ u').win h) :
    (∀ j : Fin q, j.val ≤ u.val → trueSched M b q x j = σ j) ∧
    (decoderEpochView k State).decode outRaw = trueView M b q x σ u := by
  let D := decoderEpochView k State
  unfold checkLocalEpoch at hcheck
  simp only [hb_pos.ne', ↓reduceIte, Bool.not_eq_true'] at hcheck
  split at hcheck
  · cases hcheck
  split at hcheck
  · cases hcheck
  rename_i hctrl_none hwork_none
  have hctrl_isSome : ctrlOpt.isSome = true := by
    simpa only [Bool.eq_false_iff, not_not] using hctrl_none
  have hwork_isSome (h : Fin k) (d : Fin 3) : (workOpts (h, d)).isSome = true := by
    simp only [Bool.eq_false_iff, not_not, List.all_eq_true, List.mem_finRange,
      true_implies] at hwork_none
    exact hwork_none h d
  rw [decide_eq_true_eq] at hcheck
  obtain ⟨hsched_lt, hcIn_eq⟩ :
      (∀ j : Fin q, j.val < u.val → trueSched M b q x j = σ j) ∧
      (if u.val = 0 then (⟨some M.q₀, fun _ => 0, .empty⟩ : ControlData k State)
        else (D.decode (ctrlOpt.getD [])).ctrl) =
        controlData ((trueRun M b q x u.val).blockControl b) := by
    by_cases hu0 : u.val = 0
    · exact ⟨fun j hj => by omega, by simp only [hu0, ↓reduceIte, controlData_trueRun_zero]⟩
    · obtain ⟨raw, hraw⟩ := Option.isSome_iff_exists.mp hctrl_isSome
      simp only [hu0, ↓reduceIte, hraw, Option.getD_some]
      exact hctrl_prov hu0 raw hraw
  have hblk_eq (i' : ℕ) (hi' : i' ≤ u.val) :
      (trueRun M b q x i').blockIndex b = scheduleBlock σ i' :=
    (MultiTapePTM.ofDeterministic M).blockIndex_intervalStart_eq_scheduleBlock b
      (List.replicate (q * b) false) σ (hi'.trans u.isLt.le) fun j hj =>
        hsched_lt j (hj.trans_le hi')
  have hstep_full := (localIntervalStepData_of_providers M hb_pos x σ u prev_u ctrlOpt workOpts
    (D.decode outRaw).ctrl (D.decode outRaw).win hblk_eq hprev_eq hcIn_eq
    fun h' d' u' d'' hpv => by
      obtain ⟨raw, hraw⟩ := Option.isSome_iff_exists.mp (hwork_isSome h' d')
      exact ⟨raw, hraw, hwork_prov h' d' u' d'' hpv raw hraw⟩).mp hcheck
  have htrue_local := trueRun_localIntervalStepData M hb_pos x u
  rw [LocalIntervalStepData] at hstep_full htrue_local
  have hhead_eq (head : Option (Fin k)) := signType_eq_of_block_eq (hstep_full.2.2.1 head).1
    (htrue_local.2.2.1 head).1 ((hstep_full.2.2.1 head).2.symm.trans (htrue_local.2.2.1 head).2)
  refine ⟨fun j hj => (Nat.lt_or_eq_of_le hj).elim (hsched_lt j) fun heq =>
      (Fin.ext heq : j = u) ▸ funext fun head => (hhead_eq head).1,
    congrArg₂ EpochView.mk
      (ControlData.ext (hstep_full.1.symm.trans htrue_local.1)
        (funext fun head => (hhead_eq head).2) (hstep_full.2.1.symm.trans htrue_local.2.1))
      (funext fun h => (hblk_eq u.val le_rfl).symm ▸
        (hstep_full.2.2.2 h).symm.trans (htrue_local.2.2.2 h))⟩

/-- Completeness of `checkLocalEpoch` on honest `trueView` encodings along `trueSched M b q x`. -/
lemma checkLocalEpoch_complete {k b q : ℕ} {State : Type}
    [Finite State] [DecidableEq State] [NeZero b] (M : MultiTapeTM k Bool State)
    (hb_pos : 0 < b) (x : List Bool) (u : Fin q)
    (prev_u : Fin k × Fin 3 → Option (ℕ × Fin 3))
    (ctrlOpt : Option (List Bool)) (workOpts : Fin k × Fin 3 → Option (List Bool))
    (hprev_eq : ∀ h d, prev_u (h, d) =
      (prevSlot (trueSched M b q x) u h d).map fun p => (p.1.val, p.2))
    (hctrl_eq : ctrlOpt = (if u.val = 0 then some []
      else some (encEpochView (trueView M b q x (trueSched M b q x) ⟨u.val - 1, by omega⟩))))
    (hwork_some_eq : ∀ h d u' d', prevSlot (trueSched M b q x) u h d = some (u', d') →
      workOpts (h, d) = some (encEpochView (trueView M b q x (trueSched M b q x) u')))
    (hwork_none_eq : ∀ h d, prevSlot (trueSched M b q x) u h d = none →
      workOpts (h, d) = some []) :
    checkLocalEpoch M ⟨b, scheduleBlock (trueSched M b q x) u.val, trueSched M b q x u, u.val,
      prev_u, extractXWin x b (scheduleBlock (trueSched M b q x) u.val none),
      encEpochView (trueView M b q x (trueSched M b q x) u), ctrlOpt, workOpts⟩ = true := by
  let σ := trueSched M b q x
  have hctrl_some : ctrlOpt.isSome = true := by
    rw [hctrl_eq]
    split_ifs <;> rfl
  have hallW : ((List.finRange k).all fun h =>
      (List.finRange 3).all fun d => (workOpts (h, d)).isSome) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro h d
    cases hpv : prevSlot σ u h d with
    | none =>
      rw [hwork_none_eq h d hpv]
      rfl
    | some p' =>
      rw [hwork_some_eq h d p'.1 p'.2 hpv]
      rfl
  unfold checkLocalEpoch
  simp only [Nat.ne_of_gt hb_pos, ↓reduceIte, hctrl_some, hallW,
    Bool.not_true, Bool.false_eq_true, decide_eq_true_eq, (decoderEpochView k State).decode_enc]
  have hcIn_eq : (if u.val = 0 then (⟨some M.q₀, fun _ => 0, .empty⟩ : ControlData k State)
      else ((decoderEpochView k State).decode (ctrlOpt.getD [])).ctrl) =
      controlData ((trueRun M b q x u.val).blockControl b) := by
    rw [hctrl_eq]
    by_cases hu0 : u.val = 0
    · simp only [hu0, ↓reduceIte, controlData_trueRun_zero]
    · simp only [hu0, ↓reduceIte, Option.getD_some, (decoderEpochView k State).decode_enc,
        trueView, show u.val - 1 + 1 = u.val by omega]
  have hblk_eq (i' : ℕ) (hi' : i' ≤ u.val) :
      (trueRun M b q x i').blockIndex b = scheduleBlock σ i' :=
    (MultiTapePTM.ofDeterministic M).blockIndex_intervalStart_eq_scheduleBlock b
      (List.replicate (q * b) false) σ (hi'.trans u.isLt.le) fun _ _ => rfl
  refine (localIntervalStepData_of_providers M hb_pos x σ u prev_u ctrlOpt workOpts
    (trueView M b q x σ u).ctrl (trueView M b q x σ u).win hblk_eq hprev_eq hcIn_eq
    fun h' d' u' d'' hpv => ⟨encEpochView (trueView M b q x σ u'),
      hwork_some_eq h' d' u' d'' hpv, by rw [(decoderEpochView k State).decode_enc]⟩).mpr ?_
  simpa only [trueView, ← hblk_eq u.val le_rfl] using trueRun_localIntervalStepData M hb_pos x u

/-! ### Part 3: Layered `ppstCore` inversions and full verifier soundness -/

private lemma ppstCore_header_of_true {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) {U : PPSTUnpacked} (h : ppstCore M U = true) :
    0 < U.b ∧ 0 < U.σFrames.length ∧
    (∃ posLast, findPosByVal (U.σFrames.length - 1) U.JIdx = some posLast ∧
      checkAcceptRaw k State (fetchAt U.JViews posLast) = true) ∧
    ppstChallenge M U = true := by
  unfold ppstCore at h
  split_ifs at h with hb0 hq0
  cases hlk : lookupInTable (U.σFrames.length - 1) U.JIdx U.JViews with
  | none => simp [hlk] at h
  | some lastRaw =>
    rw [hlk, Option.elim_some] at h
    split_ifs at h with hacc
    obtain ⟨posLast, hfind, rfl⟩ := lookupInTable_eq_some_iff.mp hlk
    exact ⟨Nat.pos_of_ne_zero hb0, Nat.pos_of_ne_zero hq0,
      ⟨posLast, hfind, by simpa using hacc⟩, h⟩

private lemma ppstChallenge_v_in_A_of_true {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) {U : PPSTUnpacked} (h : ppstChallenge M U = true)
    (hidxJ : U.idxJ < U.JIdx.length)
    (hv : ofBits (fetchAt U.JIdx U.idxJ) < U.σFrames.length) :
    (∃ posAv, findPosByVal (ofBits (fetchAt U.JIdx U.idxJ)) U.AIdx = some posAv ∧
      fetchAt U.AViews posAv = fetchAt U.JViews U.idxJ) ∧
    ppstStep5 M U = true := by
  unfold ppstChallenge ppstStep4 at h
  simp only [hidxJ, hv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hlkA : lookupInTable (ofBits (fetchAt U.JIdx U.idxJ)) U.AIdx U.AViews with
  | none => simp [hlkA] at h
  | some vARaw =>
    rw [hlkA, Option.elim_some] at h
    split_ifs at h with heq
    obtain ⟨posAv, hfa, rfl⟩ := lookupInTable_eq_some_iff.mp hlkA
    exact ⟨⟨posAv, hfa, by simpa using heq⟩, h⟩

private lemma ppstVerifier_sound_inner {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (x u₁ w₂ u₃ : List Bool) (L b v posJ : ℕ)
    (σFrames JIdx JViews AIdx AViews : List (List Bool))
    (hb_pos : 0 < b) (hAIdx_le_L : AIdx.length ≤ L)
    (hposJ_lt : posJ < JIdx.length) (hvalJ : ofBits JIdx[posJ] = v) (hv : v < σFrames.length)
    (hunp : ∀ w₄ : List Bool, unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩) =
      ⟨x, b, σFrames, JIdx, JViews, AIdx, AViews, posJ, ofBits w₄⟩)
    (hu₃_all : ∀ w₄ : List Bool, w₄.length = L → ppstVerifier M (x, ⟨u₁, w₂, u₃, w₄⟩) = true)
    (ihJ : ∀ w < v, ∀ hw : w < σFrames.length, ∀ pJ, findPosByVal w JIdx = some pJ →
      (∀ j : Fin σFrames.length, j.val ≤ w →
        trueSched M b σFrames.length x j = scheduleOfFrames k σFrames j) ∧
      (decoderEpochView k State).decode (fetchAt JViews pJ) =
        trueView M b σFrames.length x (scheduleOfFrames k σFrames) ⟨w, hw⟩) :
    ∀ u, ∀ huv : u ≤ v, ∀ posA, findPosByVal u AIdx = some posA →
      (∀ j : Fin σFrames.length, j.val ≤ u →
        trueSched M b σFrames.length x j = scheduleOfFrames k σFrames j) ∧
      (decoderEpochView k State).decode (fetchAt AViews posA) =
        trueView M b σFrames.length x (scheduleOfFrames k σFrames)
          ⟨u, Nat.lt_of_le_of_lt huv hv⟩ := by
  have : NeZero b := ⟨Nat.ne_of_gt hb_pos⟩
  let q := σFrames.length
  let σ := scheduleOfFrames k σFrames
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ihA =>
    intro huv posA hfindA
    have hu_lt_q : u < q := Nat.lt_of_le_of_lt huv hv
    obtain ⟨hposA_lt, hvalA, -⟩ := findPosByVal_eq_some_iff.mp hfindA
    obtain ⟨w₄, hw₄_len, hw₄_bits⟩ := exists_padded_encNat (hposA_lt.trans_le hAIdx_le_L)
    have hcore := hu₃_all w₄ hw₄_len
    rw [ppstVerifier, hunp w₄, hw₄_bits] at hcore
    have hst5 := (ppstChallenge_v_in_A_of_true M (ppstCore_header_of_true M hcore).2.2.2 hposJ_lt
      (by rwa [fetchAt_eq_getElem hposJ_lt, hvalJ])).2
    have hcheck : checkLocalEpoch M (ppstLocalBundle k
        ⟨x, b, σFrames, JIdx, JViews, AIdx, AViews, posJ, posA⟩) = true := by
      unfold ppstStep5 at hst5
      simpa only [hposA_lt, fetchAt_eq_getElem hposJ_lt, fetchAt_eq_getElem hposA_lt, hvalJ, hvalA,
        huv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hst5
    obtain ⟨hJu_eq, hδu_eq⟩ := (scanPosAt_spec k σFrames u).2 hu_lt_q
    have hprev_eq (h : Fin k) (d : Fin 3) := scanPrevAt_eq_prevSlot k σFrames ⟨u, hu_lt_q⟩ h d
    have hprov (w : ℕ) (hwu : w < u) (raw : List Bool)
        (hraw : lookupProvider w JIdx JViews AIdx AViews = some raw) :
        (∀ j : Fin q, j.val ≤ w → trueSched M b q x j = σ j) ∧
        (decoderEpochView k State).decode raw = trueView M b q x σ ⟨w, by omega⟩ := by
      unfold lookupProvider at hraw
      cases hJ : lookupInTable w JIdx JViews with
      | some r =>
        rw [hJ, Option.some.injEq] at hraw
        obtain ⟨pJ, hfpJ, rfl⟩ := lookupInTable_eq_some_iff.mp hJ
        exact hraw ▸ ihJ w (by omega) (by omega) pJ hfpJ
      | none =>
        rw [hJ] at hraw
        obtain ⟨pA, hfpA, rfl⟩ := lookupInTable_eq_some_iff.mp hraw
        exact ihA w hwu (by omega) pA hfpA
    simp only [ppstLocalBundle, ppstCtrlOpt, fetchAt_eq_getElem hposA_lt, hvalA,
      hJu_eq, hδu_eq] at hcheck
    refine checkLocalEpoch_sound M hb_pos x σ ⟨u, hu_lt_q⟩ _ _ _ _ hcheck hprev_eq
      (fun hu0 raw hraw => ?_) (fun h d u' d' hpv raw hraw => ?_)
    · dsimp only at hu0
      simp only [hu0, ↓reduceIte] at hraw
      obtain ⟨hsch, hvw⟩ := hprov (u - 1) (by omega) raw hraw
      refine ⟨fun j hj => hsch j (by
          change j.val < u at hj
          omega), ?_⟩
      change ((decoderEpochView k State).decode raw).ctrl =
        controlData ((trueRun M b q x u).blockControl b)
      rw [hvw]
      simp only [trueView, show u - 1 + 1 = u by omega]
    · have hpv' : scanPrevAt k u (fun h' => scheduleBlock σ u (some h')) σFrames (h, d) =
          some (u'.val, d') := by
        rw [hprev_eq h d, hpv]
        rfl
      dsimp only [σ] at hpv'
      simp only [hpv'] at hraw
      exact congrFun (congrArg EpochView.win
        (hprov u'.val (prevSlot_eq_some_iff.mp hpv).1 raw hraw).2) h

/-- Soundness of `ppstVerifier M`: whenever `u₁` (`|u₁| ≤ L`) withstands all universal challenges
`w₂, w₄` of length `L`, `M` emits `[true]` after `q * b` steps, hence `x ∈ A`. -/
theorem ppstVerifier_sound {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    {A : Set (List Bool)} (M : MultiTapeTM k Bool State) {T_M : List Bool → ℕ}
    (hM : ∀ x, M.ComputesInTimeAndSpace x (encBool (indicator A x)) (T_M x) (T_M x))
    (x : List Bool) (L : ℕ) (u₁ : List Bool) (hu₁_len : u₁.length ≤ L)
    (hall : ∀ w₂ : List Bool, w₂.length = L →
      ∃ u₃ : List Bool, u₃.length ≤ L ∧
        ∀ w₄ : List Bool, w₄.length = L → ppstVerifier M (x, ⟨u₁, w₂, u₃, w₄⟩) = true) :
    x ∈ A := by
  let b := ofBits (undelimit u₁)
  let r₁ := dropDelimited u₁
  let σFrames := frames (undelimit r₁)
  let r₂ := dropDelimited r₁
  let JIdx := frames (undelimit r₂)
  let JViews := frames (dropDelimited r₂)
  let q := σFrames.length
  let σ := scheduleOfFrames k σFrames
  obtain ⟨u₃_0, -, hu₃_0⟩ := hall (List.replicate L false) List.length_replicate
  obtain ⟨hb_pos, hq_pos, ⟨posLast, hfl, haccl⟩, -⟩ :=
    ppstCore_header_of_true M (hu₃_0 (List.replicate L false) List.length_replicate)
  change 0 < b at hb_pos
  change 0 < q at hq_pos
  change findPosByVal (q - 1) JIdx = some posLast at hfl
  change checkAcceptRaw k State (fetchAt JViews posLast) = true at haccl
  have : NeZero b := ⟨Nat.ne_of_gt hb_pos⟩
  have hJIdx_le_L : JIdx.length ≤ L :=
    (length_frames_le _).trans ((length_undelimit_le _).trans
      ((length_dropDelimited_le _).trans ((length_dropDelimited_le _).trans hu₁_len)))
  have hOuter : ∀ v : ℕ, ∀ hv : v < q, ∀ posJ, findPosByVal v JIdx = some posJ →
      (∀ j : Fin q, j.val ≤ v → trueSched M b q x j = σ j) ∧
      (decoderEpochView k State).decode (fetchAt JViews posJ) = trueView M b q x σ ⟨v, hv⟩ := by
    intro v
    induction v using Nat.strong_induction_on with
    | ind v ihJ =>
      intro hv posJ hfindJ
      obtain ⟨hposJ_lt, hvalJ, -⟩ := findPosByVal_eq_some_iff.mp hfindJ
      obtain ⟨w₂, hw₂_len, hw₂_bits⟩ := exists_padded_encNat (hposJ_lt.trans_le hJIdx_le_L)
      obtain ⟨u₃, hu₃_len, hu₃_all⟩ := hall w₂ hw₂_len
      let AIdx := frames (undelimit u₃)
      let AViews := frames (dropDelimited u₃)
      have hunp (w₄ : List Bool) : unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩) =
          ⟨x, b, σFrames, JIdx, JViews, AIdx, AViews, posJ, ofBits w₄⟩ := by
        simp only [unpackPPST, hw₂_bits, b, r₁, σFrames, r₂, JIdx, JViews, AIdx, AViews]
      have htest := hu₃_all (List.replicate L false) List.length_replicate
      rw [ppstVerifier, hunp _] at htest
      obtain ⟨⟨posAv, hfav, heqv⟩, -⟩ := ppstChallenge_v_in_A_of_true M
        (ppstCore_header_of_true M htest).2.2.2 hposJ_lt
        (by rwa [fetchAt_eq_getElem hposJ_lt, hvalJ])
      rw [fetchAt_eq_getElem hposJ_lt, hvalJ] at hfav
      have hres := ppstVerifier_sound_inner M x u₁ w₂ u₃ L b v posJ σFrames JIdx JViews AIdx
        AViews hb_pos ((length_frames_le _).trans ((length_undelimit_le _).trans hu₃_len))
        hposJ_lt hvalJ hv hunp hu₃_all ihJ v le_rfl posAv hfav
      rwa [heqv] at hres
  obtain ⟨-, hviewLast⟩ := hOuter (q - 1) (by omega) posLast hfl
  have htrack : OutputSummary.ofList (trueRun M b q x q).output = OutputSummary.accept := by
    rw [checkAcceptRaw, decide_eq_true_eq] at haccl
    change ((decoderEpochView k State).decode (fetchAt JViews posLast)).ctrl.track = _ at haccl
    rw [hviewLast] at haccl
    simpa only [trueView, controlData, Cfg.blockControl, show q - 1 + 1 = q by omega] using haccl
  have hout_true : (M.runFrom (Cfg.init M.q₀ x) (q * b)).output = [true] := by
    rw [← BlockComputation.boundary_ofDeterministic (input := x) (b := b) (q := q) M le_rfl]
    exact OutputSummary.ofList_eq_accept_iff.mp htrack
  have hpre := (hM x).output_runFrom_prefix (q * b)
  rw [show M.initCfg x = Cfg.init M.q₀ x from rfl, hout_true, encBool_apply] at hpre
  obtain ⟨_, hsuf⟩ := hpre
  have hind : indicator A x = true := (List.cons.inj hsuf).1.symm
  by_contra hxA
  simp [indicator, hxA] at hind

end

end Cslib.Complexity.PPST
