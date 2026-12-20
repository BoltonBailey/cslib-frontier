/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.SharedMemory
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.SpanningForestAndPRAM.CREWToWordRAM

/-!
# Embedding static CREW stages in synchronous shared memory

Inactive processors become idle lanes. Active processors use constant store addresses,
and out-of-bounds indirect reads preserve the zero fallback of `ParallelMSF.CREWOp`.

`ofCREWSchedule_run` relates the execution of an entire schedule to `crewRunMem` and
`crewActiveWork`. It uses the same reachable-state non-overflow condition as the
sequential compiler. No extra shared addresses are needed.
-/

public section

namespace Cslib.PRAM

open Cslib.Circuits.Boolean.ParallelMSF
open Cslib.WordRAM (Fits fits_zero)

private def embedOp {M : ℕ} : CREWOp M → Expr
  | .const v => .literal v
  | .copy src => Expr.readAt src
  | .bin op lhs rhs => .bin op (Expr.readAt lhs) (Expr.readAt rhs)
  | .loadIndirect ptr => .load (Expr.readAt ptr) (some 0)
  | .condSelect lhs rhs isLt yes no =>
    -- On a one-cell memory even a zero-bit word suffices. Avoid materializing a Boolean.
    if yes = no then Expr.readAt yes
    else .select ((if isLt then Expr.less else Expr.equal) (Expr.readAt lhs) (Expr.readAt rhs))
      (Expr.readAt yes) (Expr.readAt no)

/-- Embed a static CREW stage into the synchronous shared-memory model. -/
def ofCREWStage {P M : ℕ} (stage : CREWStage P M) : Stage P where
  lane p := if stage.active p then .store (.literal (stage.writeAddr p).val) (embedOp (stage.op p))
    else .idle

private def snapshot {M w : ℕ} (mem : ℕ → ℕ) (hmem : ∀ a < M, Fits w (mem a)) :
    Memory M w :=
  fun a => ⟨mem a.val, hmem a.val a.isLt⟩

private theorem readAt_eval {M w : ℕ} (memory : Memory M w) (hM : M ≤ 2 ^ w) (a : Fin M) :
    (Expr.readAt a).eval memory = some ⟨memory a, 2, 1⟩ :=
  Expr.eval_readAt memory a (a.isLt.trans_le hM)

private theorem embedOp_eval {M w : ℕ} (op : CREWOp M) (mem : ℕ → ℕ)
    (hM : M ≤ 2 ^ w) (hmem : ∀ a < M, Fits w (mem a)) (hop : op.FitsOn w mem) :
    ∃ result, (embedOp op).eval (snapshot mem hmem) = some result ∧
      result.value.val = op.eval mem ∧ result.steps ≤ 8 ∧ result.registers ≤ 2 := by
  cases op with
  | const v =>
    exact ⟨⟨⟨v, hop⟩, 1, 1⟩, Expr.eval_literal _ hop, rfl, by dsimp; decide⟩
  | copy a =>
    exact ⟨⟨snapshot mem hmem a, 2, 1⟩, readAt_eval _ hM a, rfl, by dsimp; decide⟩
  | bin op lhs rhs =>
    change Fits w (op.eval (mem lhs.val) (mem rhs.val)) at hop
    refine ⟨⟨⟨op.eval (mem lhs.val) (mem rhs.val), hop⟩, 5, 2⟩, ?_, rfl, by dsimp; decide⟩
    exact Expr.eval_bin_of_eval (readAt_eval _ hM lhs) (readAt_eval _ hM rhs) hop
  | loadIndirect a =>
    by_cases haddr : mem a.val < M
    · refine ⟨⟨⟨mem (mem a.val), hmem _ haddr⟩, 3, 1⟩, ?_, ?_, by dsimp; decide⟩
      · exact Expr.eval_load_of_eval (readAt_eval _ hM a) haddr
      · simp only [CREWOp.eval, ite_eq_left haddr]
    · refine ⟨⟨⟨0, fits_zero w⟩, 3, 1⟩, ?_, ?_, by dsimp; decide⟩
      · exact Expr.eval_load_fallback_of_eval (readAt_eval _ hM a) (Nat.le_of_not_gt haddr)
          (fits_zero w)
      · simp only [CREWOp.eval, ite_eq_right haddr]
  | condSelect lhs rhs isLt yes no =>
    by_cases same : yes = no
    · subst no
      refine ⟨⟨snapshot mem hmem yes, 2, 1⟩, ?_, ?_, by dsimp; decide⟩
      · simp only [embedOp, ite_true]
        exact readAt_eval _ hM yes
      · simp [CREWOp.eval, snapshot]
    let flag : Prop := if isLt then mem lhs.val < mem rhs.val else mem lhs.val = mem rhs.val
    let flagDecidable : Decidable flag := by
      cases isLt <;> dsimp [flag] <;> infer_instance
    let condition := (if isLt then Expr.less else Expr.equal) (Expr.readAt lhs) (Expr.readAt rhs)
    have hone : Fits w 1 := lt_of_lt_of_le (show 1 < M by
      by_contra! small
      exact same (Fin.ext (by omega))) hM
    have hfit : Fits w (if flag then 1 else 0) :=
      hone.of_le (by split <;> decide)
    have hcondition : condition.eval (snapshot mem hmem) =
        some ⟨⟨if flag then 1 else 0, hfit⟩, 5, 2⟩ := by
      cases isLt
      · exact Expr.eval_equal_of_eval (readAt_eval (snapshot mem hmem) hM lhs)
          (readAt_eval _ hM rhs) hfit
      · exact Expr.eval_less_of_eval (readAt_eval (snapshot mem hmem) hM lhs)
          (readAt_eval _ hM rhs) hfit
    let selected := if flag then yes else no
    refine ⟨⟨snapshot mem hmem selected, 8, 2⟩, ?_, ?_, by dsimp; decide⟩
    · rw [embedOp, ite_eq_right same]
      refine Expr.eval_select_of_eval (result := ⟨snapshot mem hmem selected, 2, 1⟩)
        hcondition ?_
      by_cases hflag : flag <;>
        simpa [hflag, selected] using readAt_eval (snapshot mem hmem) hM selected
    · cases isLt <;>
        simp only [selected, flag, snapshot, CREWOp.eval, Bool.false_eq_true,
          ite_false, ite_true, decide_eq_true_eq] <;> split <;> rfl

private theorem embedLane_eval {P M w : ℕ} (stage : CREWStage P M) (p : Fin P)
    (mem : ℕ → ℕ) (hM : M ≤ 2 ^ w) (hmem : ∀ a < M, Fits w (mem a))
    (hop : stage.active p = true → (stage.op p).FitsOn w mem) :
    ∃ result, ((ofCREWStage stage).lane p).eval (snapshot mem hmem) = some result ∧
      result.value.map (fun wr => (wr.address, wr.word.val)) =
        (if stage.active p then some (stage.writeAddr p, (stage.op p).eval mem) else none) ∧
      result.steps ≤ (if stage.active p then 10 else 0) ∧
      result.registers ≤ (if stage.active p then 3 else 0) := by
  cases hactive : stage.active p with
  | false =>
    refine ⟨⟨none, 0, 0⟩, ?_, rfl, by dsimp; decide⟩
    simpa only [ofCREWStage, hactive, Bool.false_eq_true, ite_false] using
      Lane.eval_idle (snapshot mem hmem)
  | true =>
    obtain ⟨result, heval, hword, hsteps, hregisters⟩ :=
      embedOp_eval (stage.op p) mem hM hmem (hop hactive)
    refine ⟨⟨some ⟨stage.writeAddr p, result.value⟩, 1 + result.steps + 1,
      max 1 (result.registers + 1)⟩, ?_, ?_, ?_, ?_⟩
    · simp only [ofCREWStage, hactive, ite_true]
      exact Lane.eval_store_of_eval (Expr.eval_literal _ ((stage.writeAddr p).isLt.trans_le hM))
        heval (stage.writeAddr p).isLt
    · simp [hword]
    · simpa using (show 1 + result.steps + 1 ≤ 10 by omega)
    · change max 1 (result.registers + 1) ≤ 3
      exact max_le (by decide) (by omega)

/-- Static CREW execution agrees on each shared word with its embedding. Each
embedded stage takes at most eleven parallel steps. Each active processor adds
at most ten instructions to the barrier and uses at most three local words. -/
theorem ofCREWStage_run {P M w : ℕ} (stage : CREWStage P M) (mem : ℕ → ℕ)
    (hM : M ≤ 2 ^ w) (hmem : ∀ a < M, Fits w (mem a))
    (hop : ∀ p, stage.active p = true → (stage.op p).FitsOn w mem) :
    ∃ result, (ofCREWStage stage).run .crew (fun a => ⟨mem a.val, hmem a.val a.isLt⟩) =
        some result ∧
      (∀ a : Fin M, (result.memory a).val = crewStageMem stage mem a.val) ∧
      result.usage.time ≤ 11 ∧ result.usage.work ≤ 1 + 10 * crewStageWork stage ∧
      result.usage.liveWords ≤ M + 3 * crewStageWork stage := by
  classical
  choose results hrs hval hsteps hregs using fun p => embedLane_eval stage p mem hM hmem (hop p)
  have submitted {p : Fin P} {wr : Write M w} (hw : (results p).value = some wr) :
      stage.active p = true ∧ wr.address = stage.writeAddr p ∧
        wr.word.val = (stage.op p).eval mem := by
    have h := hval p
    rw [hw, Option.map_some] at h
    split at h
    · exact ⟨‹_›, Prod.mk.inj (Option.some.inj h)⟩
    · contradiction
  have exclusive : Stage.Exclusive results := by
    intro p q a b ha hb hEq
    obtain ⟨hp, hpAddr, _⟩ := submitted ha
    obtain ⟨hq, hqAddr, _⟩ := submitted hb
    exact stage.disjoint_writes p q hp hq (hpAddr.symm.trans (hEq.trans hqAddr))
  obtain ⟨out, run, spec, usage⟩ :=
    Stage.run_spec (rule := .crew) results hrs (fun _ => exclusive)
  have ⟨time, work, space⟩ := Stage.usageOf_le (M := M) results stage.active 10 3 hsteps hregs
  refine ⟨out, run, ?_, ?_⟩
  · intro a
    by_cases target : ∃ p, stage.active p = true ∧ stage.writeAddr p = a
    · obtain ⟨p, active, rfl⟩ := target
      have h := hval p
      rw [ite_eq_left active] at h
      obtain ⟨wr, hw, _⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨_, addr, word⟩ := submitted hw
      rw [crewStageMem_write stage mem active, ← addr, spec.written exclusive hw, word]
    · have absent (p : Fin P) (hp : stage.active p = true) : (stage.writeAddr p).val ≠ a.val :=
        fun eq => target ⟨p, hp, Fin.ext eq⟩
      rw [crewStageMem_unwritten stage mem absent]
      suffices out.memory a = snapshot mem hmem a from congrArg Subtype.val this
      apply spec.untouched
      intro p wr hw eq
      obtain ⟨active, addr, _⟩ := submitted hw
      exact target ⟨p, active, addr.symm.trans eq⟩
  · rw [usage]
    exact ⟨time, by simpa only [crewStageWork, Nat.mul_comm 10] using work,
      by simpa only [crewStageWork, Nat.mul_comm 3] using space⟩

variable {P M T w : ℕ}

private def stageList (sched : Fin T → CREWStage P M) (ts : List (Fin T)) : Program P :=
  ts.foldr (fun t rest => (Program.stage (ofCREWStage (sched t))).seq rest) .skip

/-- Run an existing static CREW schedule as a sequence of synchronous stages. -/
def ofCREWSchedule (sched : Fin T → CREWStage P M) : Program P :=
  stageList sched (List.finRange T)

private theorem stageList_run (sched : Fin T → CREWStage P M) (ts : List (Fin T))
    (mem : ℕ → ℕ) (hM : M ≤ 2 ^ w) (hmem : ∀ a < M, Fits w (mem a))
    (fits : ∀ (i : ℕ) (hi : i < ts.length) (p : Fin P),
      (sched ts[i]).active p = true →
      ((sched ts[i]).op p).FitsOn w
        ((ts.take i).foldl (fun acc t => crewStageMem (sched t) acc) mem)) :
    ∃ out, (stageList sched ts).run .crew (snapshot mem hmem) = some out ∧
      (∀ a : Fin M, (out.memory a).val =
        (ts.foldl (fun acc t => crewStageMem (sched t) acc) mem) a.val) ∧
      out.usage.time ≤ 11 * ts.length ∧
      out.usage.work ≤ ts.length + 10 * (ts.map fun t => crewStageWork (sched t)).sum ∧
      out.usage.liveWords ≤ M + 3 * P := by
  induction ts generalizing mem with
  | nil =>
    exact ⟨_, Program.run_skip _ _, fun _ => rfl, le_rfl, le_rfl, Nat.le_add_right _ _⟩
  | cons t ts ih =>
    have current : ∀ p, (sched t).active p = true → ((sched t).op p).FitsOn w mem :=
      fits 0 (Nat.zero_lt_succ ts.length)
    obtain ⟨mid, run, agree, time, work, space⟩ :=
      ofCREWStage_run (sched t) mem hM hmem current
    have next := crewStageMem_fits (sched t) hmem current
    have eq : snapshot _ next = mid.memory := funext fun a => Subtype.ext (agree a).symm
    obtain ⟨out, tail, final, time', work', space'⟩ := ih _ next
      (fun i hi p hp => fits (i + 1) (Nat.succ_lt_succ hi) p hp)
    rw [eq] at tail
    have active : crewStageWork (sched t) ≤ P := by
      simpa only [crewStageWork, List.length_finRange] using
        List.length_filter_le (sched t).active (List.finRange P)
    refine ⟨_, Program.run_seq ((Program.run_stage _ _ _).trans run) tail, final, ?_⟩
    simp only [Usage.thenDo, List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- The embedding preserves every shared word under the original reachable-state
fit condition. A schedule of `T` stages and `W` active operations takes at most
`11 * T` parallel steps and `T + 10 * W` work with at most three local words per
processor in addition to the shared memory. -/
theorem ofCREWSchedule_run (sched : Fin T → CREWStage P M) (mem : ℕ → ℕ)
    (hM : M ≤ 2 ^ w) (hmem : ∀ a < M, Fits w (mem a))
    (fits : CREWScheduleFits sched w mem) :
    ∃ out, (ofCREWSchedule sched).run .crew (fun a => ⟨mem a.val, hmem a.val a.isLt⟩) =
        some out ∧
      (∀ a : Fin M, (out.memory a).val = crewRunMem sched mem a.val) ∧
      out.usage.time ≤ 11 * T ∧ out.usage.work ≤ T + 10 * crewActiveWork sched ∧
      out.usage.liveWords ≤ M + 3 * P := by
  have ok (i : ℕ) (hi : i < (List.finRange T).length) (p : Fin P)
      (hp : (sched (List.finRange T)[i]).active p = true) :
      ((sched (List.finRange T)[i]).op p).FitsOn w (crewRunMemPrefix sched mem i) := by
    rw [List.getElem_finRange hi] at hp ⊢
    exact fits ⟨i, by simpa using hi⟩ p hp
  have result := stageList_run sched (List.finRange T) mem hM hmem ok
  rw [List.length_finRange] at result
  exact result

end Cslib.PRAM
