/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Scheduling.Precedence
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Algorithms.Lean.Scheduling.Brent
import CslibFrontier.Computability.WordRAM.CodeSize
import CslibFrontier.Tactic.WramOmega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size

/-!
# Synchronous `CREW` PRAM, Brent Scheduling, `WordRAM` Compiler & Pointer-Jumping

Write-conflict-free static-write synchronous `CREW` schedules (`CREWOp`, `CREWStage`,
`CREWScheduleFits`), Brent work-span scheduling bounds (`greedy_makespan_le_of_crewSchedule`,
`exists_brentSchedule_of_crewSchedule`) ([Brent1974], Lemma 2; [CLRS2009], Theorem 27.1),
two-pass per-schedule `WordRAM` unrolling (`size_compileCREWToWordRAM`,
`execWithin_compileCREWToWordRAM`), and `O(log n)`-round parallel pointer-jumping
(`crewRunMem_pointerJump_eq_iterate`, `pointerJump_converges_in_log_rounds`) [ChongHanLam2001].
-/

public section

namespace Cslib.Circuits.Boolean.ParallelMSF

open Cslib.Algorithms.Lean.Scheduling.Precedence Cslib.WordRAM

/-! ### Synchronous `CREW` Schedule Model and Brent Work-Span Bounds -/

/-- Elementary synchronous `CREW` PRAM word operation reading at most four shared-memory cells in
`[0, M)` from the stage's read-only memory snapshot. -/
inductive CREWOp (M : ℕ) where
  /-- Write a constant word `val`. -/
  | const (val : ℕ)
  /-- Copy shared memory cell `src`. -/
  | copy (src : Fin M)
  /-- Apply a `Cslib.WordRAM.BinOp` to shared cells `src₁` and `src₂`. -/
  | bin (f : BinOp) (src₁ src₂ : Fin M)
  /-- Bounds-checked indirect pointer jump: read `idx := mem[ptr]`, then read `mem[idx]` if
  `idx < M`, else `0`. -/
  | loadIndirect (ptr : Fin M)
  /-- Conditional selection: if `mem[condL] < mem[condR]` (`isLt = true`) or
  `mem[condL] = mem[condR]` (`isLt = false`), read `mem[thenSrc]`, else `mem[elseSrc]`. -/
  | condSelect (condL condR : Fin M) (isLt : Bool) (thenSrc elseSrc : Fin M)
  deriving DecidableEq, Repr

/-- Evaluate a `CREWOp M` on a read-only shared memory snapshot `mem : ℕ → ℕ`. -/
@[expose] def CREWOp.eval {M : ℕ} (mem : ℕ → ℕ) : CREWOp M → ℕ
  | .const v => v
  | .copy src => mem src.val
  | .bin f s₁ s₂ => f.eval (mem s₁.val) (mem s₂.val)
  | .loadIndirect ptr => if mem ptr.val < M then mem (mem ptr.val) else 0
  | .condSelect cL cR isLt tS eS =>
    let cond := if isLt then decide (mem cL.val < mem cR.val) else decide (mem cL.val = mem cR.val)
    if cond then mem tS.val else mem eS.val

/-- Word-width non-overflow condition for `CREWOp M` at word width `w`. -/
@[expose] def CREWOp.FitsOn {M : ℕ} (w : ℕ) (mem : ℕ → ℕ) : CREWOp M → Prop
  | .const v => Fits w v
  | .copy _ => True
  | .bin f s₁ s₂ => Fits w (f.eval (mem s₁.val) (mem s₂.val))
  | .loadIndirect _ => True
  | .condSelect _ _ _ _ _ => True

private theorem CREWOp.eval_congr {M : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ a, a < M → mem₁ a = mem₂ a) (op : CREWOp M) :
    op.eval mem₁ = op.eval mem₂ := by
  cases op with
  | const v => rfl
  | copy s => exact h s.val s.isLt
  | bin f s₁ s₂ => simp only [CREWOp.eval, h s₁.val s₁.isLt, h s₂.val s₂.isLt]
  | loadIndirect ptr =>
    dsimp only [CREWOp.eval]
    rw [h ptr.val ptr.isLt]
    split_ifs with hlt
    · exact h (mem₂ ptr.val) hlt
    · rfl
  | condSelect cL cR isLt tS eS =>
    simp only [CREWOp.eval, h cL.val cL.isLt, h cR.val cR.isLt, h tS.val tS.isLt, h eS.val eS.isLt]

private theorem CREWOp.fitsOn_congr {M w : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ a, a < M → mem₁ a = mem₂ a) {op : CREWOp M} :
    op.FitsOn w mem₁ ↔ op.FitsOn w mem₂ := by
  cases op with
  | const _ | copy _ | loadIndirect _ | condSelect _ _ _ _ _ => exact Iff.rfl
  | bin f s₁ s₂ => simp only [CREWOp.FitsOn, h s₁.val s₁.isLt, h s₂.val s₂.isLt]

private theorem CREWOp.fits_eval {M w : ℕ} {mem : ℕ → ℕ}
    (hmem : ∀ a, a < M → Fits w (mem a)) {op : CREWOp M} (hop : op.FitsOn w mem) :
    Fits w (op.eval mem) := by
  cases op with
  | const _ | bin _ _ _ => exact hop
  | copy s => exact hmem s.val s.isLt
  | loadIndirect ptr =>
    dsimp only [CREWOp.eval]
    split_ifs with hlt
    · exact hmem (mem ptr.val) hlt
    · exact fits_zero w
  | condSelect _ _ _ tS eS =>
    dsimp only [CREWOp.eval]
    split_ifs <;> first | exact hmem tS.val tS.isLt | exact hmem eS.val eS.isLt

/-- Synchronous write-conflict-free `CREW` stage descriptor over `M` shared words and `P`
processors. Activation flags (`active`), write targets (`writeAddr`), and instructions (`op`) are
static (data-independent): `CREWOp` supports one-level indirect reads (`loadIndirect`) and value
muxing (`condSelect`), but not indirect writes or runtime-conditional writes. Word-width
non-overflow is enforced per reachable state along a schedule (`CREWScheduleFits`) rather than
universally across all `w`-bit memories, so `.bin .add`, `.bin .mul`, and `.bin .shiftLeft` are
genuinely inhabitable on active processors. -/
structure CREWStage (P M : ℕ) where
  /-- Whether processor `p` is active in this stage. -/
  active : Fin P → Bool
  /-- Target shared-memory cell written by processor `p` when active. -/
  writeAddr : Fin P → Fin M
  /-- Elementary `CREW` operation evaluated by processor `p` on the pre-stage memory snapshot. -/
  op : Fin P → CREWOp M
  /-- Write-conflict freedom (`CREW`): distinct active processors target distinct cells. -/
  disjoint_writes : ∀ p₁ p₂ : Fin P,
    active p₁ = true → active p₂ = true → writeAddr p₁ = writeAddr p₂ → p₁ = p₂

/-- Single-stage synchronous `CREW` memory transition: active processors commit their evaluated
words simultaneously while unwritten cells are preserved. -/
@[expose] def crewStageMem {P M : ℕ} (stage : CREWStage P M) (mem : ℕ → ℕ) (a : ℕ) : ℕ :=
  match (List.finRange P).find? fun p => stage.active p && decide ((stage.writeAddr p).val = a) with
  | some p => (stage.op p).eval mem
  | none => mem a

/-- An active processor installs its operation's value at its fixed destination. -/
theorem crewStageMem_write {P M : ℕ} (stage : CREWStage P M) (mem : ℕ → ℕ)
    {p : Fin P} (hp : stage.active p = true) :
    crewStageMem stage mem (stage.writeAddr p).val = (stage.op p).eval mem := by
  dsimp only [crewStageMem]
  cases hf : (List.finRange P).find?
      (fun q => stage.active q && decide ((stage.writeAddr q).val = (stage.writeAddr p).val)) with
  | none =>
    have hnone := List.find?_eq_none.mp hf p (List.mem_finRange p)
    simp [hp] at hnone
  | some q =>
    have hq := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    rw [stage.disjoint_writes q p hq.1 hp (Fin.ext hq.2)]

/-- A cell targeted by no active processor retains its previous value. -/
theorem crewStageMem_unwritten {P M : ℕ} (stage : CREWStage P M) (mem : ℕ → ℕ)
    {a : ℕ} (h : ∀ p : Fin P, stage.active p = true → (stage.writeAddr p).val ≠ a) :
    crewStageMem stage mem a = mem a := by
  have hnone : ((List.finRange P).find? fun p =>
      stage.active p && decide ((stage.writeAddr p).val = a)) = none :=
    List.find?_eq_none.mpr fun p _ => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      exact h p
  simp only [crewStageMem, hnone]

/-- A stage preserves the word bound when its active operations fit on the input snapshot. -/
theorem crewStageMem_fits {P M w : ℕ} (stage : CREWStage P M) {mem : ℕ → ℕ}
    (hmem : ∀ a, a < M → Fits w (mem a))
    (hfits : ∀ p : Fin P, stage.active p = true → (stage.op p).FitsOn w mem) :
    ∀ a, a < M → Fits w (crewStageMem stage mem a) := fun a ha => by
  dsimp only [crewStageMem]
  cases hf : (List.finRange P).find?
      (fun p => stage.active p && decide ((stage.writeAddr p).val = a)) with
  | none => exact hmem a ha
  | some p =>
    have hp := List.find?_some hf
    rw [Bool.and_eq_true] at hp
    exact CREWOp.fits_eval hmem (hfits p hp.1)

/-- Shared-memory state after executing stages `0, …, k - 1` of a synchronous `CREW` schedule
`sched` starting from `mem`. -/
@[expose] def crewRunMemPrefix {P M T : ℕ} (sched : Fin T → CREWStage P M) (mem : ℕ → ℕ)
    (k : ℕ) : ℕ → ℕ :=
  ((List.finRange T).take k).foldl (fun acc t => crewStageMem (sched t) acc) mem

/-- Reachable-state word-width non-overflow condition for a `T`-stage `CREW` schedule `sched`
starting from `mem₀` at word width `w`: every active processor in every stage `t : Fin T`
satisfies `CREWOp.FitsOn w` on the reachable memory state `crewRunMemPrefix sched mem₀ t.val`. -/
@[expose] def CREWScheduleFits {P M T : ℕ} (sched : Fin T → CREWStage P M) (w : ℕ)
    (mem₀ : ℕ → ℕ) : Prop :=
  ∀ (t : Fin T) (p : Fin P), (sched t).active p = true →
    ((sched t).op p).FitsOn w (crewRunMemPrefix sched mem₀ t.val)

/-- Multi-stage synchronous `CREW` memory transition over `T` stages `0, …, T - 1`. -/
@[expose] def crewRunMem {P M T : ℕ} (sched : Fin T → CREWStage P M) (mem : ℕ → ℕ) : ℕ → ℕ :=
  (List.finRange T).foldl (fun acc t => crewStageMem (sched t) acc) mem

/-- Number of active processors in a single `CREW` stage. -/
@[expose] def crewStageWork {P M : ℕ} (stage : CREWStage P M) : ℕ :=
  ((List.finRange P).filter fun p => stage.active p).length

/-- Total active work `W` across all `T` stages of a `CREW` schedule. -/
@[expose] def crewActiveWork {P M T : ℕ} (sched : Fin T → CREWStage P M) : ℕ :=
  ((List.finRange T).map fun t => crewStageWork (sched t)).sum

/-- Active `(stage, processor)` tasks of a `CREW` schedule, forming a unit-time precedence DAG of
size `crewActiveWork sched` and span at most `T`. -/
abbrev ActiveTask {P M T : ℕ} (sched : Fin T → CREWStage P M) : Type :=
  {tp : Fin T × Fin P // (sched tp.fst).active tp.snd = true}

/-- Synchronous stage-barrier precedence relation on `ActiveTask sched`: every active task in
stage `t₁` precedes every active task in stage `t₂` for `t₁ < t₂`. -/
@[expose] def crewPrec {P M T : ℕ} (sched : Fin T → CREWStage P M)
    (x y : ActiveTask sched) : Prop :=
  x.val.fst < y.val.fst

private theorem card_activeTask {P M T : ℕ} (sched : Fin T → CREWStage P M) :
    Fintype.card (ActiveTask sched) = crewActiveWork sched := by
  have hcard : ∀ t : Fin T,
      (Finset.univ.filter fun p : Fin P => (sched t).active p = true).card =
        crewStageWork (sched t) := fun t => by
    rw [crewStageWork, ← List.toFinset_card_of_nodup ((List.nodup_finRange P).filter _)]
    congr 1
    ext p
    simp
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [← Finset.card_filter, hcard, crewActiveWork, Fin.sum_univ_def]

/-- **Brent greedy makespan bound for `CREW` schedules** ([Brent1974], Lemma 2; [CLRS2009],
Theorem 27.1): any greedy `p`-processor schedule of the active-task DAG of `sched` completes within
`crewActiveWork sched / p + T` parallel steps. -/
theorem greedy_makespan_le_of_crewSchedule {P M T p : ℕ}
    (sched : Fin T → CREWStage P M) (hp : 0 < p) {s : ActiveTask sched → ℕ}
    (hg : IsGreedy p (crewPrec sched) (fun _ => 1) s) :
    makespan (fun _ => 1) s ≤ crewActiveWork sched / p + T := by
  have h := hg.makespan_le_card_div_add_span hp
  rw [card_activeTask] at h
  have hspan : span (crewPrec sched) (fun _ => 1) ≤ (T : ℕ∞) :=
    span_unit_le_of_rank (fun x : ActiveTask sched => x.val.fst) (fun _ _ h => h)
  exact_mod_cast h.trans (add_le_add_right hspan _)

/-- **Brent's scheduling lemma for `CREW` schedules** ([Brent1974], Lemma 2): for every processor
count `p ≥ 1`, the active-task DAG of `sched` admits a feasible `p`-processor schedule satisfying
`p * makespan ≤ crewActiveWork sched + (p - 1) * T`. -/
theorem exists_brentSchedule_of_crewSchedule {P M T p : ℕ}
    (sched : Fin T → CREWStage P M) (hp : 0 < p) :
    ∃ s : ActiveTask sched → ℕ,
      IsFeasible p (crewPrec sched) (fun _ => 1) s ∧
      p * makespan (fun _ => 1) s ≤ crewActiveWork sched + (p - 1) * T := by
  simpa only [card_activeTask] using exists_isFeasible_mul_makespan_le_of_rank
    (prec := crewPrec sched) p hp (fun x : ActiveTask sched => x.val.fst) (fun _ _ h => h)

/-! ### Per-Schedule Two-Pass `WordRAM` Compiler -/

/-- Shared-memory representation invariant: cells `[0, M)` of `WordRAM.Data 12` hold `w`-bit
words. -/
@[expose] def MemRepresents (M w : ℕ) (d : Data 12) : Prop :=
  ∀ a : ℕ, a < M → Fits w (d.mem a)

private def rAddr : Fin 12 := 0
private def rVal : Fin 12 := 1
private def rX : Fin 12 := 2
private def rY : Fin 12 := 3

private def loadValAt (addr : ℕ) : Code Basis.standard 12 :=
  .seq (.op (.const rAddr addr)) (.op (.load rVal rAddr))

private def storeValAt (addr : ℕ) : Code Basis.standard 12 :=
  .seq (.op (.const rAddr addr)) (.op (.store rAddr rVal))

private def compileSeqList {α : Type*} (body : α → Code Basis.standard 12) :
    List α → Code Basis.standard 12
  | [] => .op (.copy 0 0)
  | x :: xs => .seq (body x) (compileSeqList body xs)

private theorem isRandFree_compileSeqList {α : Type*} {body : α → Code Basis.standard 12}
    (h : ∀ x, (body x).IsRandFree) : ∀ xs, (compileSeqList body xs).IsRandFree
  | [] => trivial
  | x :: xs => ⟨h x, isRandFree_compileSeqList h xs⟩

private theorem size_compileSeqList {α : Type*} (body : α → Code Basis.standard 12) :
    ∀ xs : List α, (compileSeqList body xs).size = (xs.map fun x => (body x).size).sum + 1
  | [] => by simp [compileSeqList]
  | x :: xs => by
    simp only [compileSeqList, Code.size_seq, List.map_cons, List.sum_cons,
      size_compileSeqList body xs]
    omega

private theorem sum_map_linear_bounds {α : Type*} (lo hi b : ℕ) (f g : α → ℕ)
    (h : ∀ x, lo * f x + b ≤ g x ∧ g x ≤ hi * f x + b) (xs : List α) :
    lo * (xs.map f).sum + b * xs.length ≤ (xs.map g).sum ∧
      (xs.map g).sum ≤ hi * (xs.map f).sum + b * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega

private theorem execWithin_loadValAt {w addr : ℕ} (ha : Fits w addr) (d : Data 12) :
    ∃ d' : Data 12,
      ExecWithin w (loadValAt addr) d d' 2 ∧ d'.mem = d.mem ∧ d'.regs rVal = d.mem addr := by
  let d₁ := d.set rAddr addr
  exact ⟨d₁.set rVal (d₁.mem (d₁.regs rAddr)),
    ExecWithin.seq (ExecWithin.const ha) ExecWithin.load, rfl, by simp [d₁, Data.set]⟩

private theorem execWithin_storeValAt {w addr : ℕ} (ha : Fits w addr) (d : Data 12) :
    ∃ d' : Data 12,
      ExecWithin w (storeValAt addr) d d' 2 ∧
      d'.mem = Function.update d.mem addr (d.regs rVal) := by
  let d₁ := d.set rAddr addr
  refine ⟨d₁.write (d₁.regs rAddr) (d₁.regs rVal),
    ExecWithin.seq (ExecWithin.const ha) ExecWithin.store, ?_⟩
  funext x
  simp [d₁, Data.set, Data.write, Function.update_of_ne (show rVal ≠ rAddr by decide)]

private theorem execWithin_loadReg_seq {M w k : ℕ} (hM : Fits w M) (rDst : Fin 12)
    (src : Fin M) (rest : Code Basis.standard 12) {d : Data 12} {P : Data 12 → Prop}
    (hrest : ∀ d₂ : Data 12, d₂.mem = d.mem → d₂.regs rDst = d.mem src.val →
      (∀ r, r ≠ rAddr → r ≠ rDst → d₂.regs r = d.regs r) →
      ∃ d', ExecWithin w rest d₂ d' k ∧ P d') :
    ∃ d', ExecWithin w
      (.seq (.op (.const rAddr src.val)) (.seq (.op (.load rDst rAddr)) rest))
      d d' (2 + k) ∧ P d' := by
  let d₁ := d.set rAddr src.val
  let d₂ := d₁.set rDst (d₁.mem (d₁.regs rAddr))
  obtain ⟨d', hex, hP⟩ := hrest d₂ rfl (by simp [d₂, d₁, Data.set]) fun r hra hrd => by
    simp [d₂, d₁, Data.set, Function.update_of_ne hrd, Function.update_of_ne hra]
  exact ⟨d', (ExecWithin.seq (ExecWithin.const (src.isLt.trans hM))
    (ExecWithin.seq ExecWithin.load hex)).mono (by omega), hP⟩

private theorem execWithin_loadPair_seq {M w k : ℕ} (hM : Fits w M) (s₁ s₂ : Fin M)
    (rest : Code Basis.standard 12) {d : Data 12} {P : Data 12 → Prop}
    (hrest : ∀ d₄ : Data 12, d₄.mem = d.mem → d₄.regs rX = d.mem s₁.val →
      d₄.regs rY = d.mem s₂.val → ∃ d', ExecWithin w rest d₄ d' k ∧ P d') :
    ∃ d', ExecWithin w
      (.seq (.op (.const rAddr s₁.val))
        (.seq (.op (.load rX rAddr))
          (.seq (.op (.const rAddr s₂.val))
            (.seq (.op (.load rY rAddr)) rest)))) d d' (4 + k) ∧ P d' := by
  obtain ⟨d', hex, hP⟩ := execWithin_loadReg_seq hM rX s₁
    (.seq (.op (.const rAddr s₂.val)) (.seq (.op (.load rY rAddr)) rest))
    (k := 2 + k) (d := d) (P := P) fun d₂ hmem₂ hrx₂ _ =>
      execWithin_loadReg_seq hM rY s₂ rest (k := k) (d := d₂) (P := P) fun d₄ hmem₄ hry₄ hoth₄ =>
        hrest d₄ (hmem₄.trans hmem₂)
          ((hoth₄ rX (by decide) (by decide)).trans hrx₂) (hmem₂ ▸ hry₄)
  exact ⟨d', hex.mono (by omega), hP⟩

private def compileCREWOp {M : ℕ} : CREWOp M → Code Basis.standard 12
  | .const v => .op (.const rVal v)
  | .copy src => loadValAt src.val
  | .bin f s₁ s₂ =>
    .seq (.op (.const rAddr s₁.val))
      (.seq (.op (.load rX rAddr))
        (.seq (.op (.const rAddr s₂.val))
          (.seq (.op (.load rY rAddr)) (.op (.bin f rVal rX rY)))))
  | .loadIndirect ptr =>
    .seq (.op (.const rAddr ptr.val))
      (.seq (.op (.load rX rAddr))
        (.seq (.op (.const rY M))
          (.branch (.lt rX rY) (.op (.load rVal rX)) (.op (.const rVal 0)))))
  | .condSelect cL cR isLt tS eS =>
    .seq (.op (.const rAddr cL.val))
      (.seq (.op (.load rX rAddr))
        (.seq (.op (.const rAddr cR.val))
          (.seq (.op (.load rY rAddr))
            (.branch (if isLt then .lt rX rY else .eq rX rY)
              (loadValAt tS.val) (loadValAt eS.val)))))

private theorem isRandFree_compileCREWOp {M : ℕ} (op : CREWOp M) :
    (compileCREWOp op).IsRandFree := by
  cases op <;> simp [compileCREWOp, loadValAt, Code.IsRandFree]

private theorem execWithin_compileCREWOp {M w : ℕ} (hM : Fits w M) (op : CREWOp M)
    (d : Data 12) (hop : op.FitsOn w d.mem) :
    ∃ d' : Data 12,
      ExecWithin w (compileCREWOp op) d d' 8 ∧
      d'.mem = d.mem ∧ d'.regs rVal = op.eval d.mem := by
  cases op with
  | const v =>
    exact ⟨d.set rVal v, (ExecWithin.const hop).mono (by omega), rfl,
      by simp [Data.set, CREWOp.eval]⟩
  | copy src =>
    obtain ⟨d', hex, hmem, hval⟩ := execWithin_loadValAt (src.isLt.trans hM) d
    exact ⟨d', hex.mono (by omega), hmem, hval⟩
  | bin f s₁ s₂ =>
    obtain ⟨d', hex, hmem, hval⟩ := execWithin_loadPair_seq hM s₁ s₂ (.op (.bin f rVal rX rY))
      (k := 1) (d := d)
      (P := fun d' => d'.mem = d.mem ∧ d'.regs rVal = (CREWOp.bin f s₁ s₂).eval d.mem)
      fun d₄ hmem₄ hrx hry =>
        ⟨d₄.set rVal (f.eval (d₄.regs rX) (d₄.regs rY)),
          ExecWithin.bin (by rwa [hrx, hry]), hmem₄, by simp [Data.set, hrx, hry, CREWOp.eval]⟩
    exact ⟨d', hex.mono (by omega), hmem, hval⟩
  | loadIndirect ptr =>
    obtain ⟨d', hex, hmem, hval⟩ := execWithin_loadReg_seq hM rX ptr
      (.seq (.op (.const rY M))
        (.branch (.lt rX rY) (.op (.load rVal rX)) (.op (.const rVal 0))))
      (k := 4) (d := d)
      (P := fun d' => d'.mem = d.mem ∧ d'.regs rVal = (CREWOp.loadIndirect ptr).eval d.mem)
      fun d₂ hmem₂ hrx₂ _ => by
        let d₃ := d₂.set rY M
        have hrx : d₃.regs rX = d.mem ptr.val := by
          simpa [d₃, Data.set, Function.update_of_ne (show rX ≠ rY by decide)] using hrx₂
        have hholds : (Cond.lt rX rY).Holds d₃ ↔ d.mem ptr.val < M := by
          dsimp only [Cond.Holds]
          rw [hrx]
          simp [d₃, Data.set]
        by_cases hc : (Cond.lt rX rY).Holds d₃
        · refine ⟨d₃.set rVal (d₃.mem (d₃.regs rX)),
            (ExecWithin.seq (ExecWithin.const hM) (ExecWithin.branch_pos hc ExecWithin.load)).mono
              (by omega), hmem₂, ?_⟩
          change d₃.mem (d₃.regs rX) = _
          rw [hrx]
          simp only [d₃, Data.set, hmem₂, CREWOp.eval, hholds.mp hc, ↓reduceIte]
        · exact ⟨d₃.set rVal 0,
            (ExecWithin.seq (ExecWithin.const hM)
              (ExecWithin.branch_neg hc (ExecWithin.const (fits_zero w)))).mono (by omega),
            hmem₂, by simp [d₃, Data.set, CREWOp.eval, mt hholds.mpr hc]⟩
    exact ⟨d', hex.mono (by omega), hmem, hval⟩
  | condSelect cL cR isLt tS eS =>
    obtain ⟨d', hex, hmem, hval⟩ := execWithin_loadPair_seq hM cL cR
      (.branch (if isLt then .lt rX rY else .eq rX rY) (loadValAt tS.val) (loadValAt eS.val))
      (k := 4) (d := d)
      (P := fun d' => d'.mem = d.mem ∧
        d'.regs rVal = (CREWOp.condSelect cL cR isLt tS eS).eval d.mem)
      fun d₄ hmem₄ hrx hry => by
        have hholds : (if isLt then Cond.lt rX rY else Cond.eq rX rY).Holds d₄ ↔
            (if isLt then decide (d.mem cL.val < d.mem cR.val)
              else decide (d.mem cL.val = d.mem cR.val)) = true := by
          cases isLt <;> simp [Cond.Holds, hrx, hry]
        by_cases hc : (if isLt then Cond.lt rX rY else Cond.eq rX rY).Holds d₄
        · obtain ⟨d₆, hex₆, hmem₆, hval₆⟩ := execWithin_loadValAt (tS.isLt.trans hM) d₄
          exact ⟨d₆, (ExecWithin.branch_pos hc hex₆).mono (by omega), hmem₆.trans hmem₄,
            by simp [hval₆, hmem₄, CREWOp.eval, hholds.mp hc]⟩
        · obtain ⟨d₆, hex₆, hmem₆, hval₆⟩ := execWithin_loadValAt (eS.isLt.trans hM) d₄
          exact ⟨d₆, (ExecWithin.branch_neg hc hex₆).mono (by omega), hmem₆.trans hmem₄,
            by simp [hval₆, hmem₄, CREWOp.eval, Bool.eq_false_iff.mpr (mt hholds.mpr hc)]⟩
    exact ⟨d', hex.mono (by omega), hmem, hval⟩

/-- Shared induction for a list of disjoint single-cell memory updates (`compilePass1Body` and
`compilePass2Body`): each element updates cell `dst x` to `val x` while preserving invariant `I`. -/
private theorem execWithin_memUpdateList {α : Type*} {w stepCost : ℕ}
    (body : α → Code Basis.standard 12) (dst val : α → ℕ) (I : (ℕ → ℕ) → Prop)
    (xs : List α) (hnd : (xs.map dst).Nodup)
    (hstep : ∀ x ∈ xs, ∀ d : Data 12, I d.mem →
      ∃ d' : Data 12, ExecWithin w (body x) d d' stepCost ∧
        d'.mem = Function.update d.mem (dst x) (val x) ∧ I d'.mem)
    (d : Data 12) (hI : I d.mem) :
    ∃ df : Data 12,
      ExecWithin w (compileSeqList body xs) d df (stepCost * xs.length + 1) ∧
      I df.mem ∧
      (∀ x ∈ xs, df.mem (dst x) = val x) ∧
      (∀ a, (∀ x ∈ xs, a ≠ dst x) → df.mem a = d.mem a) := by
  induction xs generalizing d with
  | nil =>
    exact ⟨d.set 0 (d.regs 0), ExecWithin.copy, hI, (fun _ h => by cases h), fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    obtain ⟨d₁, hex₁, hmem₁, hI₁⟩ := hstep x List.mem_cons_self d hI
    obtain ⟨df, hex₂, hIf, hwr, hpres⟩ :=
      ih hnd_xs (fun y hy => hstep y (List.mem_cons_of_mem _ hy)) d₁ hI₁
    have hsteps : stepCost + (stepCost * xs.length + 1) ≤ stepCost * (x :: xs).length + 1 := by
      simp only [List.length_cons, Nat.mul_succ]
      omega
    refine ⟨df, (ExecWithin.seq hex₁ hex₂).mono hsteps, hIf, fun y hy => ?_, fun a ha => ?_⟩
    · rcases List.mem_cons.mp hy with hyx | hys
      · subst hyx
        have hne : ∀ r ∈ xs, dst y ≠ dst r := fun r hr h =>
          hx_not (List.mem_map.mpr ⟨r, hr, h.symm⟩)
        rw [hpres (dst y) hne, hmem₁, Function.update_self]
      · exact hwr y hys
    · rw [hpres a (fun r hr => ha r (List.mem_cons_of_mem _ hr)), hmem₁,
        Function.update_of_ne (ha x List.mem_cons_self)]

private def compilePass1Body {P M : ℕ} (stage : CREWStage P M) (pk : Fin P × ℕ) :
    Code Basis.standard 12 :=
  .seq (compileCREWOp (stage.op pk.fst)) (storeValAt (M + pk.snd))

private def compilePass2Body {P M : ℕ} (stage : CREWStage P M) (pk : Fin P × ℕ) :
    Code Basis.standard 12 :=
  .seq (loadValAt (M + pk.snd)) (storeValAt (stage.writeAddr pk.fst).val)

private def compileStage {P M : ℕ} (stage : CREWStage P M) : Code Basis.standard 12 :=
  let ps := ((List.finRange P).filter fun p => stage.active p).zipIdx
  .seq (compileSeqList (compilePass1Body stage) ps) (compileSeqList (compilePass2Body stage) ps)

private theorem isRandFree_compileStage {P M : ℕ} (stage : CREWStage P M) :
    (compileStage stage).IsRandFree :=
  ⟨isRandFree_compileSeqList
      (fun _ => by simp [compilePass1Body, storeValAt, Code.IsRandFree, isRandFree_compileCREWOp])
      _,
    isRandFree_compileSeqList
      (fun _ => by simp [compilePass2Body, loadValAt, storeValAt, Code.IsRandFree]) _⟩

private theorem execWithin_pass1Body {P M w : ℕ} (stage : CREWStage P M)
    (hPM : P + M < 2 ^ w) (mem₀ : ℕ → ℕ) {pk : Fin P × ℕ} (hk : pk.snd < P)
    (hfit : (stage.op pk.fst).FitsOn w mem₀) (dc : Data 12) (hdc : ∀ a, a < M → dc.mem a = mem₀ a) :
    ∃ d' : Data 12, ExecWithin w (compilePass1Body stage pk) dc d' 10 ∧
      d'.mem = Function.update dc.mem (M + pk.snd) ((stage.op pk.fst).eval mem₀) ∧
      ∀ a, a < M → d'.mem a = mem₀ a := by
  have hM_fit : Fits w M := by wram_omega
  have hMk_fit : Fits w (M + pk.snd) := by wram_omega
  obtain ⟨d_op, hex_op, hmem_op, hval_op⟩ := execWithin_compileCREWOp hM_fit (stage.op pk.fst)
    dc ((CREWOp.fitsOn_congr hdc).mpr hfit)
  obtain ⟨d_st, hex_st, hmem_st⟩ := execWithin_storeValAt hMk_fit d_op
  have hupd : d_st.mem = Function.update dc.mem (M + pk.snd) ((stage.op pk.fst).eval mem₀) := by
    rw [hmem_st, hmem_op, hval_op, CREWOp.eval_congr hdc]
  exact ⟨d_st, (ExecWithin.seq hex_op hex_st).mono (by omega), hupd, fun a ha => by
    rw [hupd, Function.update_of_ne (by omega), hdc a ha]⟩

private theorem execWithin_pass2Body {P M w : ℕ} (stage : CREWStage P M)
    (hPM : P + M < 2 ^ w) (mem₀ : ℕ → ℕ) (ps : List (Fin P × ℕ)) {pk : Fin P × ℕ}
    (hpk : pk ∈ ps) (hk : pk.snd < P) (dc : Data 12)
    (hdc : ∀ q ∈ ps, dc.mem (M + q.snd) = (stage.op q.fst).eval mem₀) :
    ∃ d' : Data 12, ExecWithin w (compilePass2Body stage pk) dc d' 4 ∧
      d'.mem = Function.update dc.mem (stage.writeAddr pk.fst).val ((stage.op pk.fst).eval mem₀) ∧
      ∀ q ∈ ps, d'.mem (M + q.snd) = (stage.op q.fst).eval mem₀ := by
  have hMk_fit : Fits w (M + pk.snd) := by wram_omega
  have hw_fit : Fits w (stage.writeAddr pk.fst).val := by wram_omega [(stage.writeAddr pk.fst).isLt]
  obtain ⟨d_ld, hex_ld, hmem_ld, hval_ld⟩ := execWithin_loadValAt hMk_fit dc
  obtain ⟨d_st, hex_st, hmem_st⟩ := execWithin_storeValAt hw_fit d_ld
  have hupd : d_st.mem =
      Function.update dc.mem (stage.writeAddr pk.fst).val ((stage.op pk.fst).eval mem₀) := by
    rw [hmem_st, hmem_ld, hval_ld, hdc pk hpk]
  exact ⟨d_st, (ExecWithin.seq hex_ld hex_st).mono (by omega), hupd, fun q hq => by
    have hlt := (stage.writeAddr pk.fst).isLt
    rw [hupd, Function.update_of_ne (by omega), hdc q hq]⟩

private theorem execWithin_compileStage {P M w : ℕ} (stage : CREWStage P M)
    (hPM : P + M < 2 ^ w) (mem₀ : ℕ → ℕ)
    (hfits : ∀ p : Fin P, stage.active p = true → (stage.op p).FitsOn w mem₀)
    (d : Data 12) (hd : ∀ a, a < M → d.mem a = mem₀ a) :
    ∃ d' : Data 12,
      ExecWithin w (compileStage stage) d d' (14 * crewStageWork stage + 2) ∧
      ∀ a, a < M → d'.mem a = crewStageMem stage mem₀ a := by
  let acts := (List.finRange P).filter fun p => stage.active p
  let ps := acts.zipIdx
  have hlen_acts : acts.length ≤ P := by
    simpa only [List.length_finRange] using
      List.length_filter_le (fun p => stage.active p) (List.finRange P)
  have hact_ps : ∀ pk ∈ ps, stage.active pk.fst = true ∧ pk.snd < P := fun pk hpk => by
    obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hpk
    exact ⟨(List.mem_filter.mp (hget ▸ List.getElem_mem (by omega))).2, by omega⟩
  have hnd_p1 : (ps.map fun pk => M + pk.snd).Nodup := by
    have hmap : ps.map (fun pk => M + pk.snd) = (List.range acts.length).map (M + ·) :=
      List.ext_getElem (by simp [ps]) fun i hi _ => by simp [ps]
    exact hmap ▸ List.nodup_range.map (add_right_injective M)
  have hmap_fst : ps.map Prod.fst = acts := by simp [ps]
  have hnd_p2 : (ps.map fun pk => (stage.writeAddr pk.fst).val).Nodup := by
    rw [show (ps.map fun pk => (stage.writeAddr pk.fst).val) =
        acts.map fun p => (stage.writeAddr p).val by
      rw [← hmap_fst, List.map_map]
      rfl]
    exact ((List.nodup_finRange P).filter _).map_on fun p₁ hp₁ p₂ hp₂ heq =>
      stage.disjoint_writes p₁ p₂ (List.mem_filter.mp hp₁).2 (List.mem_filter.mp hp₂).2
        (Fin.ext heq)
  obtain ⟨d₁, hex₁, hlow₁, hbuf₁, _⟩ := execWithin_memUpdateList (w := w) (stepCost := 10)
    (compilePass1Body stage) (fun pk => M + pk.snd) (fun pk => (stage.op pk.fst).eval mem₀)
    (fun m => ∀ a, a < M → m a = mem₀ a) ps hnd_p1
    (fun pk hpk dc hdc => execWithin_pass1Body stage hPM mem₀ (hact_ps pk hpk).2
      (hfits pk.fst (hact_ps pk hpk).1) dc hdc) d hd
  obtain ⟨d₂, hex₂, _, hwr₂, hpres₂⟩ := execWithin_memUpdateList (w := w) (stepCost := 4)
    (compilePass2Body stage) (fun pk => (stage.writeAddr pk.fst).val)
    (fun pk => (stage.op pk.fst).eval mem₀)
    (fun m => ∀ pk ∈ ps, m (M + pk.snd) = (stage.op pk.fst).eval mem₀) ps hnd_p2
    (fun pk hpk dc hdc => execWithin_pass2Body stage hPM mem₀ ps hpk (hact_ps pk hpk).2 dc hdc)
    d₁ hbuf₁
  have hsteps : 10 * ps.length + 1 + (4 * ps.length + 1) ≤ 14 * crewStageWork stage + 2 := by
    have hlen_ps : ps.length = crewStageWork stage := List.length_zipIdx
    omega
  refine ⟨d₂, (ExecWithin.seq hex₁ hex₂).mono hsteps, fun a ha => ?_⟩
  by_cases hex : ∃ p : Fin P, stage.active p = true ∧ (stage.writeAddr p).val = a
  · obtain ⟨p, hp, hwa⟩ := hex
    have hp_mem : p ∈ ps.map Prod.fst := by
      rw [hmap_fst]
      exact List.mem_filter.mpr ⟨List.mem_finRange p, hp⟩
    obtain ⟨pk, hpk, hpfst⟩ := List.mem_map.mp hp_mem
    have hwr : d₂.mem a = (stage.op p).eval mem₀ := by
      rw [← hwa, ← hpfst]
      exact hwr₂ pk hpk
    rw [hwr, ← hwa, crewStageMem_write stage mem₀ hp]
  · push Not at hex
    rw [hpres₂ a (fun pk hpk heq => hex pk.fst (hact_ps pk hpk).1 heq.symm), hlow₁ a ha,
      crewStageMem_unwritten stage mem₀ hex]

private theorem execWithin_compileStageList {P M T w : ℕ} (sched : Fin T → CREWStage P M)
    (hPM : P + M < 2 ^ w) (ts : List (Fin T)) (mem₀ : ℕ → ℕ)
    (hmem₀ : ∀ a, a < M → Fits w (mem₀ a))
    (hfits : ∀ (i : ℕ) (hi : i < ts.length) (p : Fin P),
      (sched ts[i]).active p = true →
      ((sched ts[i]).op p).FitsOn w
        ((ts.take i).foldl (fun acc t => crewStageMem (sched t) acc) mem₀))
    (d : Data 12) (hd : ∀ a, a < M → d.mem a = mem₀ a) :
    ∃ d' : Data 12,
      ExecWithin w (compileSeqList (fun t => compileStage (sched t)) ts) d d'
        (14 * (ts.map fun t => crewStageWork (sched t)).sum + 2 * ts.length + 1) ∧
      (∀ a, a < M → Fits w (d'.mem a)) ∧
      ∀ a, a < M →
        d'.mem a = (ts.foldl (fun acc t => crewStageMem (sched t) acc) mem₀) a := by
  induction ts generalizing mem₀ d with
  | nil =>
    exact ⟨d.set 0 (d.regs 0), ExecWithin.copy, fun a ha => hd a ha ▸ hmem₀ a ha, hd⟩
  | cons t ts ih =>
    have hfits₀ : ∀ p : Fin P, (sched t).active p = true → ((sched t).op p).FitsOn w mem₀ :=
      fun p hp => hfits 0 (Nat.zero_lt_succ ts.length) p hp
    obtain ⟨d₁, hex₁, hmem₁⟩ := execWithin_compileStage (sched t) hPM mem₀ hfits₀ d hd
    obtain ⟨d₂, hex₂, hfits₂, hmem₂⟩ := ih (crewStageMem (sched t) mem₀)
      (crewStageMem_fits (sched t) hmem₀ hfits₀)
      (fun i hi p hp => hfits (i + 1) (Nat.succ_lt_succ hi) p hp) d₁ hmem₁
    refine ⟨d₂, (ExecWithin.seq hex₁ hex₂).mono ?_, hfits₂, hmem₂⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Per-schedule two-pass write-buffered unrolling of a static-write synchronous `CREW` schedule
into loop-free deterministic `rand`-free code. Inactive processors are filtered statically.
Indirect loads and conditional selects emit data-dependent branches. Pass 1 buffers outputs
in `[M, M + P)` while preserving `[0, M)`. -/
def compileCREWToWordRAM {P M T : ℕ}
    (sched : Fin T → CREWStage P M) : Code Basis.standard 12 :=
  compileSeqList (fun t => compileStage (sched t)) (List.finRange T)

private theorem size_compileStage {P M : ℕ} (stage : CREWStage P M) :
    7 * crewStageWork stage + 2 ≤ (compileStage stage).size ∧
      (compileStage stage).size ≤ 16 * crewStageWork stage + 2 := by
  let ps := ((List.finRange P).filter fun p => stage.active p).zipIdx
  have hb1 := sum_map_linear_bounds 3 12 0 (fun _ : Fin P × ℕ => 1)
    (fun pk => (compilePass1Body stage pk).size)
    (fun pk => by
      dsimp only [compilePass1Body]
      cases stage.op pk.fst <;>
        simp only [compileCREWOp, loadValAt, storeValAt,
          Code.size_seq, Code.size_op, Code.size_branch] <;>
        decide) ps
  have hp2 : (ps.map fun pk => (compilePass2Body stage pk).size).sum = 4 * ps.length := by
    have h4 : (ps.map fun pk => (compilePass2Body stage pk).size) = List.replicate ps.length 4 :=
      List.ext_getElem (by simp) fun i hi _ => by
        simp [compilePass2Body, loadValAt, storeValAt]
    simp [h4, Nat.mul_comm]
  simp only [compileStage, Code.size_seq, size_compileSeqList, hp2, List.map_const',
    List.sum_replicate, smul_eq_mul, mul_one, List.length_zipIdx, crewStageWork,
    Nat.zero_mul, Nat.add_zero, ps] at hb1 ⊢
  omega

/-- Assembled size counts both arms of each branch. Each active task costs 7 to 16
instructions, each stage has two pass terminators, and the schedule has a final no-op. -/
theorem size_compileCREWToWordRAM {P M T : ℕ} (sched : Fin T → CREWStage P M) :
    7 * crewActiveWork sched + 2 * T + 1 ≤ (compileCREWToWordRAM sched).size ∧
      (compileCREWToWordRAM sched).size ≤ 16 * crewActiveWork sched + 2 * T + 1 := by
  have h := sum_map_linear_bounds 7 16 2 (fun t => crewStageWork (sched t))
    (fun t => (compileStage (sched t)).size) (fun t => size_compileStage (sched t))
    (List.finRange T)
  simp only [compileCREWToWordRAM, size_compileSeqList, crewActiveWork,
    List.length_finRange] at h ⊢
  omega

/-- **Per-schedule work-time `WordRAM` lowering of static-write synchronous `CREW` schedules**
(original two-pass unroller implementing the work-time principle of [Brent1974], Lemma 2): for any
`T`-stage static-write `CREW` schedule of active work `W` (`active`, `writeAddr`, and `op` are
data-independent; no indirect or runtime-conditional writes), `compileCREWToWordRAM sched` unrolls
all `T` stages and `W` active operations into loop-free `rand`-free code with conditional
branches. See `size_compileCREWToWordRAM` for the separate code-size bound. On every initial
memory `initMem` satisfying `MemRepresents M w initMem`
and reachable-state non-overflow `CREWScheduleFits sched w initMem.mem`, it executes within
`14 * W + 2 * T + 1` instructions (`ExecWithin`), using `[M, M + P)` as a Pass 1 scratch buffer
while preserving `[0, M)` and computing the exact final memory state `crewRunMem`. -/
theorem execWithin_compileCREWToWordRAM {P M T w : ℕ}
    (sched : Fin T → CREWStage P M) (hfit : P + M < 2 ^ w) :
    (compileCREWToWordRAM sched).IsRandFree ∧
      ∀ initMem : Data 12, MemRepresents M w initMem →
        CREWScheduleFits sched w initMem.mem →
        ∃ finalMem : Data 12,
          ExecWithin w (compileCREWToWordRAM sched) initMem finalMem
            (14 * crewActiveWork sched + 2 * T + 1) ∧
          MemRepresents M w finalMem ∧
          ∀ a : Fin M, finalMem.mem a.val = crewRunMem sched initMem.mem a.val := by
  refine ⟨isRandFree_compileSeqList (fun _ => isRandFree_compileStage _) _,
    fun initMem hinit hsched => ?_⟩
  have hfits_list : ∀ (i : ℕ) (hi : i < (List.finRange T).length) (p : Fin P),
      (sched (List.finRange T)[i]).active p = true →
      ((sched (List.finRange T)[i]).op p).FitsOn w
        (((List.finRange T).take i).foldl (fun acc t => crewStageMem (sched t) acc)
          initMem.mem) := fun i hi p hp => by
    have hiT : i < T := by simpa only [List.length_finRange] using hi
    rw [List.getElem_finRange hi] at hp ⊢
    exact hsched ⟨i, hiT⟩ p hp
  obtain ⟨df, hex, hfits, hmem⟩ := execWithin_compileStageList sched hfit
    (List.finRange T) initMem.mem hinit hfits_list initMem (fun _ _ => rfl)
  refine ⟨df, ?_, hfits, fun a => hmem a.val a.isLt⟩
  simpa only [compileCREWToWordRAM, crewActiveWork, List.length_finRange] using hex

/-! ### Parallel Pointer-Jumping -/

/-- Single-round synchronous `CREW` pointer-jumping stage (`parent[v] := parent[parent[v]]`) over
`n` vertices in shared memory `[0, n)` [ChongHanLam2001]. -/
@[expose] def boruvkaPointerJumpStage (n : ℕ) : CREWStage n n where
  active _ := true
  writeAddr v := v
  op v := .loadIndirect v
  disjoint_writes _ _ _ _ h := h

/-- `R`-round parallel pointer-jumping `CREW` schedule over `n` vertices. -/
@[expose] def pointerJumpSchedule (n R : ℕ) : Fin R → CREWStage n n :=
  fun _ => boruvkaPointerJumpStage n

private theorem crewStageMem_pointerJump {n : ℕ} {mem : ℕ → ℕ}
    (hdom : ∀ v < n, mem v < n) {v : ℕ} (hv : v < n) :
    crewStageMem (boruvkaPointerJumpStage n) mem v = mem (mem v) := by
  simpa only [boruvkaPointerJumpStage, CREWOp.eval, hdom v hv, ↓reduceIte] using
    crewStageMem_write (boruvkaPointerJumpStage n) mem (p := ⟨v, hv⟩) rfl

/-- **`2^R`-doubling law for parallel pointer-jumping**: running `pointerJumpSchedule n R` on a
parent array `mem` over `[0, n)` has exact active work `n * R` and computes `mem^[2 ^ R] v` for
every vertex `v : Fin n`. -/
theorem crewRunMem_pointerJump_eq_iterate {n R : ℕ}
    (mem : ℕ → ℕ) (hdom : ∀ v < n, mem v < n) :
    crewActiveWork (pointerJumpSchedule n R) = n * R ∧
      ∀ v : Fin n, crewRunMem (pointerJumpSchedule n R) mem v.val = mem^[2 ^ R] v.val := by
  refine ⟨by simp [crewActiveWork, crewStageWork, pointerJumpSchedule, boruvkaPointerJumpStage,
      Nat.mul_comm], fun v => ?_⟩
  have hiter : ∀ k, (∀ x < n, (crewStageMem (boruvkaPointerJumpStage n))^[k] mem x < n) ∧
      ∀ x < n, (crewStageMem (boruvkaPointerJumpStage n))^[k] mem x = mem^[2 ^ k] x := fun k => by
    induction k with
    | zero => exact ⟨hdom, fun _ _ => rfl⟩
    | succ k ih =>
      refine ⟨fun x hx => by
          rw [Function.iterate_succ_apply', crewStageMem_pointerJump ih.1 hx]
          exact ih.1 _ (ih.1 x hx),
        fun x hx => by
          rw [Function.iterate_succ_apply', crewStageMem_pointerJump ih.1 hx,
            ih.2 _ (ih.1 x hx), ih.2 x hx, ← Function.iterate_add_apply, ← two_mul, ← pow_succ']⟩
  dsimp only [crewRunMem, pointerJumpSchedule]
  rw [List.foldl_const, List.length_finRange]
  exact (hiter R).2 v.val v.isLt

/-- **Intermediate `O(log n)`-round rooted-forest flattening step by parallel pointer-jumping**
(a standard PRAM forest-contraction subroutine, after [ChongHanLam2001]; does not prove
Chong–Han–Lam's `O(log n)`-time `EREW` PRAM optimal MST algorithm, which remains open): if every
vertex in `[0, n)` reaches a root (`mem r = r`) within `n` parent steps, then `Nat.size n` rounds
of `CREW` pointer-jumping map every vertex to its root with work `n * Nat.size n`. -/
theorem pointerJump_converges_in_log_rounds {n : ℕ}
    (mem : ℕ → ℕ) (hdom : ∀ v < n, mem v < n)
    (hroot : ∀ v < n, ∃ k ≤ n, mem (mem^[k] v) = mem^[k] v) :
    crewActiveWork (pointerJumpSchedule n (Nat.size n)) = n * Nat.size n ∧
      ∀ v : Fin n,
        let r := crewRunMem (pointerJumpSchedule n (Nat.size n)) mem v.val
        r < n ∧ mem r = r ∧ ∃ k ≤ n, mem^[k] v.val = r := by
  obtain ⟨hwork, hrun⟩ := crewRunMem_pointerJump_eq_iterate (R := Nat.size n) mem hdom
  refine ⟨hwork, fun v => ?_⟩
  dsimp only
  rw [hrun v]
  obtain ⟨k, hkn, hfix⟩ := hroot v.val v.isLt
  have hge : k ≤ 2 ^ Nat.size n := hkn.trans (Nat.lt_size_self n).le
  have hlt_iter : ∀ j, mem^[j] v.val < n := fun j => by
    induction j with
    | zero => exact v.isLt
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hdom _ ih
  rw [show 2 ^ Nat.size n = (2 ^ Nat.size n - k) + k by omega, Function.iterate_add_apply,
    Function.iterate_fixed hfix]
  exact ⟨hlt_iter k, hfix, k, hkn, rfl⟩

end Cslib.Circuits.Boolean.ParallelMSF
