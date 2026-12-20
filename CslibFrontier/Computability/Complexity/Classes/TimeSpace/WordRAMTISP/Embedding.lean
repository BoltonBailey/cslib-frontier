/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.Defs
import CslibFrontier.Computability.WordRAM.OfTuring.Space
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith

/-!
# `TISP` Embedding and Constant-Space `PALINDROME` Witness for `RAMTISP`

Lifts structured `Code` trace executions (`TraceExec`) into write-footprint-bounded word-RAM runs
(`RunsInWriteSet`), proves that every polynomial-space deterministic multi-tape Turing machine
decider embeds into `RAMTISP .additive` with the same asymptotic time and write-footprint space
(`TISP_subset_RAMTISP_additive`), and constructs the linear-time, zero-write-space additive word-RAM
decider for `palindromeLang` (`palindrome_mem_RAMTISP_additive_linear_const`).

## Main definitions

* `Cslib.WordRAM.palindromeLang`: binary palindrome language `{x : List Bool | x.reverse = x}`.

## Main results

* `Cslib.WordRAM.TISP_subset_RAMTISP_additive`: `TISP enc t s ⊆ RAMTISP .additive enc t s` for
  every polynomially bounded space bound `s`.
* `Cslib.WordRAM.palindrome_mem_RAMTISP_additive_linear_const`:
  `palindromeLang ∈ RAMTISP .additive encBits id (fun _ => 1)`.

## Implementation notes

* Structured `Code` programs without `Op.store` satisfy `Code.NoStore`, which yields an empty write
  footprint (`Probe.writes ts = ∅`) via `TraceExec.writes_eq_empty_of_noStore`.
* The multi-tape TM simulation reuses `WordRAM.OfTuring.simProgram` and bounds its write footprint
  by the contiguous interval `Finset.Ico (n + 1) (n + 1 + 2 * k * (s + 1))` of simulated tape cells.
-/

public section

namespace Cslib.WordRAM

open Turing Turing.MultiTapeTM Cslib.Complexity

variable {B : Basis} {r : ℕ} {α : Type} {enc : α ↪ List Bool}

/-! ### 1. Lifting structured `Code` traces into `RunsInWriteSet` -/

section StructuredCodeWriteSet

private theorem RunsInWriteSet.head_branch {w pc tgt pc' n : ℕ} {p : Program B r}
    {W : Finset ℕ} {cond : Cond r} {x : Data r} {e : State r}
    (hget : p[pc]? = some (.branch cond tgt))
    (hnext : pc' = if cond.Holds x then tgt else pc + 1)
    (hr : RunsInWriteSet w p W ⟨pc', x⟩ e n) :
    RunsInWriteSet w p W ⟨pc, x⟩ e (n + 1) :=
  hr.head (by simp [Next, step, hget, hnext]) (by simp [probes, hget, Probe.writes])

private theorem RunsInWriteSet.tail_jump {w pc tgt tgt' n : ℕ} {p : Program B r}
    {W : Finset ℕ} {s : State r} {y : Data r}
    (hr : RunsInWriteSet w p W s ⟨pc, y⟩ n)
    (hget : p[pc]? = some (.jump tgt)) (heq : tgt' = tgt) :
    RunsInWriteSet w p W s ⟨tgt', y⟩ (n + 1) :=
  hr.tail (by simp [Next, step, hget, heq]) (by simp [probes, hget, Probe.writes])

private theorem TraceExec.runsInWriteSet {w n pc : ℕ} {c : Code B r} {p : Program B r}
    {W : Finset ℕ} {x y : Data r} {ts : List Probe}
    (h : TraceExec w c x y n ts) (hW : Probe.writes ts ⊆ W)
    (hp : p.Contains pc (c.assemble pc)) :
    RunsInWriteSet w p W ⟨pc, x⟩ ⟨pc + c.size, y⟩ n := by
  induction h generalizing pc with
  | @skip x =>
    simpa only [Code.size, Cslib.Program.Code.size, Nat.add_zero] using
      RunsInWriteSet.refl (w := w) (p := p) (W := W) ⟨pc, x⟩
  | @op o x y ho =>
    exact .tail (.refl _) (step_op hp.head ho) (by simpa [probes, hp.head] using hW)
  | @seq c₁ c₂ x y z m n ts us _ _ ih₁ ih₂ =>
    rw [Probe.writes_append, Finset.union_subset_iff] at hW
    have h₂ := hp.append_right
    rw [Cslib.Program.Code.length_assemble] at h₂
    simpa only [Code.size, Cslib.Program.Code.size, Nat.add_assoc] using
      (ih₁ hW.1 hp.append_left).trans (ih₂ hW.2 h₂)
  | @branch_pos cond pos neg x y n ts hc _ ih =>
    have h1 := hp.cons_tail.append_right
    rw [Cslib.Program.Code.length_assemble] at h1
    have hpos := (show pc + 1 + neg.size + 1 = pc + neg.size + 2 by omega) ▸ h1.cons_tail
    rw [Code.size, Cslib.Program.Code.size,
      show pc + (neg.size + pos.size + 2) = pc + neg.size + 2 + pos.size by omega]
    exact (ih hW hpos).head_branch hp.head (by simp [hc])
  | @branch_neg cond pos neg x y n ts hnc _ ih =>
    have hjmp := hp.cons_tail.append_right
    rw [Cslib.Program.Code.length_assemble] at hjmp
    rw [Code.size, Cslib.Program.Code.size]
    exact ((ih hW hp.cons_tail.append_left).head_branch hp.head (by simp [hnc])).tail_jump
      hjmp.head (by dsimp only [Code.size]; omega)
  | @loop_exit cond body x hnc =>
    rw [Code.size, Cslib.Program.Code.size]
    exact ((RunsInWriteSet.refl _).head_branch hp.head (by simp [hnc])).tail_jump
      hp.cons_tail.head (by omega)
  | @loop_iter cond body x y z m n ts us hc _ _ ihb ihl =>
    rw [Probe.writes_append, Finset.union_subset_iff] at hW
    have hbody := (show pc + 1 + 1 = pc + 2 by omega) ▸ hp.cons_tail.cons_tail.append_left
    have hback := hp.cons_tail.cons_tail.append_right
    rw [Cslib.Program.Code.length_assemble,
      show pc + 1 + 1 + body.size = pc + 2 + body.size by omega] at hback
    exact (show m + 1 + 1 + n = m + n + 2 by omega) ▸
      (((ihb hW.1 hbody).head_branch hp.head (by simp [hc])).tail_jump hback.head rfl).trans
        (ihl hW.2 hp)
  | @loopUntil_exit cond body x hc =>
    simpa only [Code.size, Cslib.Program.Code.size] using
      (RunsInWriteSet.refl _).head_branch hp.head (by simp only [hc, ↓reduceIte]; omega)
  | @loopUntil_iter cond body x y z m n ts us hnc _ _ ihb ihl =>
    rw [Probe.writes_append, Finset.union_subset_iff] at hW
    have hback := hp.cons_tail.append_right
    rw [Cslib.Program.Code.length_assemble] at hback
    exact (show m + 1 + 1 + n = m + n + 2 by omega) ▸
      (((ihb hW.1 hp.cons_tail.append_left).head_branch hp.head (by simp [hnc])).tail_jump
        hback.head rfl).trans (ihl hW.2 hp)

private theorem TraceExec.executesInWriteSpace {w n : ℕ} {c : Code B r} {W : Finset ℕ}
    {x y : Data r} {ts : List Probe} (h : TraceExec w c x y n ts) (hW : Probe.writes ts ⊆ W)
    (out : Fin r) :
    ExecutesInWriteSpace w (c.program out) W ⟨0, x⟩ (y.regs out) (n + 1) :=
  ⟨⟨0 + c.size, y⟩, n, h.runsInWriteSet hW (Program.Contains.self _).append_left,
    step_halt (by simp [Code.program]), rfl⟩

/-- Syntactic predicate that a structured program contains no `Op.store` instructions. -/
private def Code.NoStore : Code B r → Prop
  | .skip => True
  | .op (.store _ _) => False
  | .op _ => True
  | .seq c₁ c₂ => c₁.NoStore ∧ c₂.NoStore
  | .branch _ pos neg => pos.NoStore ∧ neg.NoStore
  | .loop _ body => body.NoStore
  | .loopUntil _ body => body.NoStore
  | .rand _ _ => True

private theorem TraceExec.writes_eq_empty_of_noStore {w n : ℕ} {c : Code B r} {x y : Data r}
    {ts : List Probe} (h : TraceExec w c x y n ts) (hno : c.NoStore) : Probe.writes ts = ∅ := by
  induction h with
  | skip | loop_exit | loopUntil_exit => rfl
  | @op o _ _ _ =>
    cases o with
    | store _ _ => exact False.elim hno
    | _ => simp [Op.probes, Probe.writes]
  | seq _ _ ih₁ ih₂ =>
    rw [Probe.writes_append, ih₁ hno.1, ih₂ hno.2, Finset.empty_union]
  | branch_pos _ _ ih => exact ih hno.1
  | branch_neg _ _ ih => exact ih hno.2
  | loop_iter _ _ _ ihb ihl | loopUntil_iter _ _ _ ihb ihl =>
    rw [Probe.writes_append, ihb hno, ihl hno, Finset.empty_union]

end StructuredCodeWriteSet

/-! ### 2. Embedding multi-tape `TISP` into `RAMTISP .additive` -/

section OfTuringWriteSpace

open OfTuring

private theorem noStore_setupTapes {k : ℕ} : ∀ L : List (Fin k), (setupTapes L).NoStore
  | [] => trivial
  | _ :: L => ⟨trivial, trivial, noStore_setupTapes L⟩

private theorem noStore_setupCode {k m : ℕ} {Q : Type} (q₀ : Q) (e : Q ≃ Fin m) :
    (setupCode (k := k) q₀ e).NoStore :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    noStore_setupTapes _⟩

private theorem noStore_moveCode {k : ℕ} (i : Fin k) (d : SignType) : (moveCode i d).NoStore := by
  cases d <;> simp [moveCode, moveLeft, moveRight, addC, subC, Op.addAdditive, Code.NoStore]

private theorem noStore_headCode {k : ℕ} (d : SignType) : (headCode (k := k) d).NoStore := by
  cases d <;> simp [headCode, addC, subC, Op.addAdditive, Code.NoStore]

private theorem noStore_outCode {k : ℕ} (o : Option Bool) : (outCode (k := k) o).NoStore := by
  cases o with
  | none => trivial
  | some b => cases b <;> simp [outCode, addC, Op.addAdditive, Code.NoStore]

private theorem preserves_moveCode_other {k : ℕ} (i j : Fin k) (hij : j ≠ i) (d : SignType) :
    (moveCode i d).Preserves (rAdr j) := by
  have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h).symm
  cases d <;>
    simp [moveCode, moveLeft, moveRight, addC, subC, Op.addAdditive, Code.Preserves, Op.dest,
      rAdr, rSgn, rZero, Fin.ext_iff] <;>
    omega

private theorem preserves_writeCode_adr {k : ℕ} (i j : Fin k) (wr : Option (Option Bool)) :
    (writeCode i wr).Preserves (rAdr j) := by
  cases wr <;> simp [writeCode, Code.Preserves, Op.dest, rAdr, rTmp, rZero, Fin.ext_iff] <;> omega

private theorem traceExec_seq_noStore_writes {k w n : ℕ} {c₁ c₂ : Code .additive (regs k)}
    {x y : Data (regs k)} {ts : List Probe} {W : Finset ℕ}
    (hx : ∀ i : Fin k, x.regs (rAdr i) ∈ W)
    (h : TraceExec w (.seq c₁ c₂) x y n ts)
    (hno : c₁.NoStore) (hpres : ∀ i : Fin k, c₁.Preserves (rAdr i))
    (h₂ : ∀ {y₁ m us}, (∀ i : Fin k, y₁.regs (rAdr i) ∈ W) →
      TraceExec w c₂ y₁ y m us → Probe.writes us ⊆ W) :
    Probe.writes ts ⊆ W := by
  cases h with
  | seq h₁ h₂' =>
    rw [Probe.writes_append, h₁.writes_eq_empty_of_noStore hno, Finset.empty_union]
    exact h₂ (fun i => h₁.exec.regs_eq (hpres i) ▸ hx i) h₂'

private theorem traceExec_writeCode_writes {k w n : ℕ} {i : Fin k} {wr : Option (Option Bool)}
    {x y : Data (regs k)} {ts : List Probe} {W : Finset ℕ}
    (hx : x.regs (rAdr i) ∈ W) (h : TraceExec w (writeCode i wr) x y n ts) :
    Probe.writes ts ⊆ W := by
  cases wr with
  | none => simp [h.writes_eq_empty_of_noStore (by simp [writeCode, Code.NoStore])]
  | some s =>
    cases h with
    | seq h₁ h₂ =>
      cases h₁ with
      | op hconst =>
        obtain ⟨_, rfl⟩ := Data.put_eq_some.mp hconst
        cases h₂ with
        | op _ =>
          have hne : rAdr i ≠ rTmp := by fin_index
          simp [Op.probes, Probe.writes, Data.set, Function.update_of_ne hne, hx]

private theorem traceExec_tapesCode_writes {k : ℕ} {Q : Type} (act : Action k Bool Q)
    {w : ℕ} {W : Finset ℕ} :
    ∀ (L : List (Fin k)), L.Nodup → ∀ {x y : Data (regs k)} {n : ℕ} {ts : List Probe},
      (∀ i ∈ L, x.regs (rAdr i) ∈ W) → TraceExec w (tapesCode act L) x y n ts →
      Probe.writes ts ⊆ W
  | [], _, _, _, _, _, _, h => by
    cases h with
    | op _ => simp [Op.probes, Probe.writes]
  | i :: rest, hnod, _, _, _, _, hx, h => by
    obtain ⟨hi_not, hrest_nod⟩ := List.nodup_cons.mp hnod
    cases h with
    | @seq _ _ _ y₁ _ _ _ _ _ h1 h2 =>
      cases h1 with
      | seq hwr hmv =>
        have hkeep : ∀ j ∈ rest, y₁.regs (rAdr j) ∈ W := fun j hj => by
          have hji : j ≠ i := fun h => hi_not (h ▸ hj)
          rw [hmv.exec.regs_eq (preserves_moveCode_other i j hji _),
            hwr.exec.regs_eq (preserves_writeCode_adr i j _)]
          exact hx j (List.mem_cons_of_mem i hj)
        rw [Probe.writes_append, Probe.writes_append,
          hmv.writes_eq_empty_of_noStore (noStore_moveCode i _), Finset.union_empty]
        exact Finset.union_subset (traceExec_writeCode_writes (hx i List.mem_cons_self) hwr)
          (traceExec_tapesCode_writes act rest hrest_nod hkeep h2)

private theorem traceExec_actionCode_writes {k m w n : ℕ} {Q : Type} (e : Q ≃ Fin m)
    (act : Action k Bool Q) {x y : Data (regs k)} {ts : List Probe} {W : Finset ℕ}
    (hx : ∀ i : Fin k, x.regs (rAdr i) ∈ W) (h : TraceExec w (actionCode e act) x y n ts) :
    Probe.writes ts ⊆ W := by
  cases h with
  | seq htapes hrest =>
    cases hrest with
    | seq hhead hrest2 =>
      cases hrest2 with
      | seq hout hst =>
        have hw1 := traceExec_tapesCode_writes act (List.finRange k) (List.nodup_finRange k)
          (fun i _ => hx i) htapes
        simp [Probe.writes_append, hhead.writes_eq_empty_of_noStore (noStore_headCode _),
          hout.writes_eq_empty_of_noStore (noStore_outCode _),
          hst.writes_eq_empty_of_noStore (by simp [Code.NoStore]), hw1]

private theorem traceExec_tapesTree_writes {k w : ℕ}
    {next : (Fin k → Option Bool) → Code .additive (regs k)} {W : Finset ℕ}
    (hnext : ∀ acc x y n ts, (∀ i : Fin k, x.regs (rAdr i) ∈ W) →
      TraceExec w (next acc) x y n ts → Probe.writes ts ⊆ W) :
    ∀ rem acc {x y : Data (regs k)} {n : ℕ} {ts : List Probe},
      (∀ i : Fin k, x.regs (rAdr i) ∈ W) → TraceExec w (tapesTree next rem acc) x y n ts →
      Probe.writes ts ⊆ W
  | 0, acc, _, _, _, _, hx, h => hnext acc _ _ _ _ hx h
  | rem + 1, acc, _, _, _, _, hx, h => by
    unfold tapesTree at h
    split_ifs at h with hlt
    · refine traceExec_seq_noStore_writes hx h trivial
        (fun i => by
          simp only [Code.Preserves, Op.dest, ne_eq, Option.some.injEq]
          fin_index) fun hx' hbr => ?_
      cases hbr with
      | branch_pos _ ht => exact traceExec_tapesTree_writes hnext rem _ hx' ht
      | branch_neg _ hbr2 =>
        cases hbr2 with
        | branch_pos _ ht | branch_neg _ ht => exact traceExec_tapesTree_writes hnext rem _ hx' ht
    · simp [h.writes_eq_empty_of_noStore trivial]

private theorem traceExec_inputTree_writes {k w : ℕ}
    {next : Option Bool → Code .additive (regs k)} {W : Finset ℕ}
    (hnext : ∀ a x y n ts, (∀ i : Fin k, x.regs (rAdr i) ∈ W) →
      TraceExec w (next a) x y n ts → Probe.writes ts ⊆ W)
    {x y : Data (regs k)} {n : ℕ} {ts : List Probe}
    (hx : ∀ i : Fin k, x.regs (rAdr i) ∈ W) (h : TraceExec w (inputTree next) x y n ts) :
    Probe.writes ts ⊆ W := by
  cases h with
  | branch_pos _ ht => exact hnext none _ _ _ _ hx ht
  | branch_neg _ h2 =>
    cases h2 with
    | branch_pos _ ht => exact hnext none _ _ _ _ hx ht
    | branch_neg _ h3 =>
      refine traceExec_seq_noStore_writes hx h3 trivial
        (fun i => by
          simp only [Code.Preserves, Op.dest, ne_eq, Option.some.injEq]
          fin_index) fun hx' hbr => ?_
      cases hbr with
      | branch_pos _ ht => exact hnext (some false) _ _ _ _ hx' ht
      | branch_neg _ ht => exact hnext (some true) _ _ _ _ hx' ht

private theorem traceExec_dispatch_writes {k w : ℕ} {reg : Fin (regs k)}
    {body : ℕ → Code .additive (regs k)} {W : Finset ℕ}
    (hbody : ∀ j x y n ts, (∀ i : Fin k, x.regs (rAdr i) ∈ W) →
      TraceExec w (body j) x y n ts → Probe.writes ts ⊆ W) :
    ∀ N {x y : Data (regs k)} {n : ℕ} {ts : List Probe},
      (∀ i : Fin k, x.regs (rAdr i) ∈ W) → TraceExec w (OfTuring.dispatch reg body N) x y n ts →
      Probe.writes ts ⊆ W
  | 0, _, _, _, _, _, h => by
    cases h with
    | op _ => simp [Op.probes, Probe.writes]
  | N + 1, _, _, _, _, hx, h =>
    traceExec_seq_noStore_writes hx h trivial
      (fun i => by
        simp only [Code.Preserves, Op.dest, ne_eq, Option.some.injEq]
        fin_index) fun hx' hbr => by
        cases hbr with
        | branch_pos _ ht => exact hbody N _ _ _ _ hx' ht
        | branch_neg _ ht => exact traceExec_dispatch_writes hbody N hx' ht

private theorem traceExec_stepCode_writes {k m w n : ℕ} {Q : Type}
    (δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q) (e : Q ≃ Fin m)
    {x y : Data (regs k)} {ts : List Probe} {W : Finset ℕ}
    (hx : ∀ i : Fin k, x.regs (rAdr i) ∈ W) (h : TraceExec w (stepCode δ e) x y n ts) :
    Probe.writes ts ⊆ W := by
  unfold stepCode stepCodeWith at h
  refine traceExec_dispatch_writes (fun j _ _ _ _ hx hj => ?_) m hx h
  split_ifs at hj with hjm
  · exact traceExec_inputTree_writes (fun _ _ _ _ _ hx ha =>
      traceExec_tapesTree_writes (fun _ _ _ _ _ hx hacc =>
        traceExec_actionCode_writes e _ hx hacc) k _ hx ha) hx hj
  · simp [hj.writes_eq_empty_of_noStore trivial]

private theorem executesInWriteSpace_simProgram_of_runsInSpace {k m : ℕ} {Q : Type}
    {tm : MultiTapeTM k Bool Q} {inp : List Bool}
    {δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q}
    (hδ : ∀ q a s, tm.tr q a s = δ q a s) (e : Q ≃ Fin m) {t s : ℕ}
    (ht : (tm.runFrom (tm.initCfg inp) t).state = none) (hs : tm.RunsInSpace inp s) {w : ℕ}
    (hw : simBound k m inp.length s < 2 ^ w)
    (hout : (tm.runFrom (tm.initCfg inp) t).output.length < w) :
    ∃ n ≤ simTime k m t,
      ExecutesInWriteSpace w (simProgram δ tm.q₀ e)
        (Finset.Ico (inp.length + 1) (inp.length + 1 + 2 * k * (s + 1)))
        (State.init (inp.map Bool.toNat))
        (BitString.lsbValue (tm.runFrom (tm.initCfg inp) t).output) n := by
  set W := Finset.Ico (inp.length + 1) (inp.length + 1 + 2 * k * (s + 1))
  obtain ⟨t₀, ht₀, hhalts⟩ := MultiTapeTM.exists_haltsAt ht
  have hk : 2 * k ≤ 2 * k * (s + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hbound : inp.length + 2 * k + m + 2 < 2 ^ w := by wram_omega [hw]
  have hmemW : ∀ j i,
      tapeAddr k inp.length i ((tm.runFrom (tm.initCfg inp) j).workTapePos i) ∈ W := fun j i =>
    Finset.mem_Ico.mpr ⟨lt_tapeAddr k inp.length i _,
      tapeAddr_lt i (MultiTapeTM.natAbs_workTapePos_runFrom_le_of_runsInSpace hs j i)⟩
  have hfit : ∀ j i,
      Fits w (tapeAddr k inp.length i ((tm.runFrom (tm.initCfg inp) j).workTapePos i)) :=
    fun j i => by
      have := tapeAddr_lt (n := inp.length) i
        (MultiTapeTM.natAbs_workTapePos_runFrom_le_of_runsInSpace hs j i)
      wram_omega [hw]
  obtain ⟨x, ⟨n₁, hn₁, hx₁⟩, hsx⟩ := setupCode_spec (e := e) (w := w) tm.q₀ inp hbound
  obtain ⟨ts₁, hts₁⟩ := hx₁.exists_trace
  have hts₁W : Probe.writes ts₁ ⊆ W := by
    simp [hts₁.writes_eq_empty_of_noStore (noStore_setupCode tm.q₀ e)]
  have hloop : ∀ d j (x' : Data (regs k)), j + d = t₀ → Sim e x' (tm.runFrom (tm.initCfg inp) j) →
      ∃ y n₂ ts₂, n₂ ≤ d * (stepCost k m + 2) + 2 ∧
        TraceExec w (.loop (.lt rState rStates) (stepCode δ e)) x' y n₂ ts₂ ∧
        Probe.writes ts₂ ⊆ W ∧ Sim e y (tm.runFrom (tm.initCfg inp) t₀) := by
    intro d
    induction d with
    | zero =>
      intro j x' hj hx'
      simp only [Nat.add_zero] at hj
      subst hj
      refine ⟨x', 2, [], by omega, .loop_exit ?_, by simp [Probe.writes], hx'⟩
      simp only [Cond.holds_lt, hx'.state, hx'.consts.states, hhalts.halted, stateCode]
      omega
    | succ d ih =>
      intro j x' hj hx'
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 (hhalts.not_halted (by omega : j < t₀))
      have hstep : tm.runFrom (tm.initCfg inp) (j + 1) =
          (δ q (tm.runFrom (tm.initCfg inp) j).inputSymbol
            (tm.runFrom (tm.initCfg inp) j).workTapeSymbols).apply
            (tm.runFrom (tm.initCfg inp) j) := by
        rw [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_state hq, hδ]
      obtain ⟨y₁, ⟨ns, hns, hst⟩, hy₁⟩ := stepCode_spec δ hq hx'
        (hstep ▸ hfit (j + 1)) hbound
        (hstep ▸ lt_of_le_of_lt (length_output_runFrom_mono _ (by omega : j + 1 ≤ t)) hout)
      obtain ⟨tss, htss⟩ := hst.exists_trace
      have htssW := traceExec_stepCode_writes δ e (fun i => hx'.tapes.adr i ▸ hmemW j i) htss
      obtain ⟨y, n₂, ts₂, hn₂, htr₂, hW₂, hsy⟩ := ih (j + 1) y₁ (by omega) (hstep ▸ hy₁)
      refine ⟨y, ns + n₂ + 2, tss ++ ts₂, by
          rw [Nat.succ_mul]
          omega,
        .loop_iter ?_ htss htr₂, (Probe.writes_append _ _).symm ▸ Finset.union_subset htssW hW₂,
        hsy⟩
      simp only [Cond.holds_lt, hx'.state, hx'.consts.states, hq, stateCode]
      exact (e q).isLt
  obtain ⟨y, n₂, ts₂, hn₂, htr₂, hW₂, hsy⟩ := hloop t₀ 0 x (Nat.zero_add t₀) hsx
  have hex := (TraceExec.seq hts₁ htr₂).executesInWriteSpace
    ((Probe.writes_append _ _).symm ▸ Finset.union_subset hts₁W hW₂) rVal
  rw [hsy.val, ← hhalts.runFrom_eq ht₀] at hex
  refine ⟨n₁ + n₂ + 1, ?_, hex⟩
  have := Nat.mul_le_mul_right (stepCost k m + 2) ht₀
  dsimp only [simTime]
  omega

end OfTuringWriteSpace

/-- Sequential multi-tape `TISP` with polynomially bounded work space embeds into
`RAMTISP .additive` with the same time and space bounds. -/
theorem TISP_subset_RAMTISP_additive {t s : ℕ → ℕ} (hs : Cslib.PolynomiallyBounded s) :
    TISP enc t s ⊆ RAMTISP .additive enc t s := by
  open OfTuring in
  intro A hA
  obtain ⟨c₁, ⟨K, Q, hfin, tm, htm⟩, -⟩ := mem_TISP_iff_computableInO.mp hA
  have := Fintype.ofFinite Q
  set M := Fintype.card Q
  obtain ⟨Ds, es, hDs⟩ := Cslib.polynomiallyBounded_iff_le.1 hs
  set D := c₁ * Ds + c₁
  set D' := 2 * K * D + 2 * K + M + 3
  set C := (c₁ + c₁) * (stepCost K M + 2) + 2 * K * (c₁ + c₁ + 1) + 13
  refine ⟨C, D' + (es + 1) + 2, by omega, regs K,
    simProgram tm.tr tm.q₀ (Fintype.equivFin Q), fun a w hw _ => ?_,
    inputAdmissible_of_widthIndependent _ _⟩
  dsimp only at hw ⊢
  obtain ⟨hhalt, hout⟩ := (htm a).runFrom_of_le le_rfl
  set n := (enc a).length
  have h1 : 1 ≤ (n + 1) ^ es := Nat.one_le_pow _ _ (by omega)
  have hs_poly : c₁ * (s n + 1) ≤ D * (n + 1) ^ es := by
    have h2 := Nat.mul_le_mul_left c₁ (hDs n)
    dsimp only [D]
    nlinarith
  have hpoly : simBound K M n (c₁ * (s n + 1)) ≤ D' * (n + 1) ^ (es + 1) := by
    have h3 : (n + 1) ^ es ≤ (n + 1) ^ (es + 1) :=
      pow_succ (n + 1) es ▸ Nat.le_mul_of_pos_right _ (by omega)
    have h4 : n + 1 ≤ (n + 1) ^ (es + 1) := pow_succ (n + 1) es ▸ Nat.le_mul_of_pos_left _ h1
    have h5 := Nat.mul_le_mul_left (2 * K) (hs_poly.trans (Nat.mul_le_mul_left _ h3))
    have h6 := Nat.mul_le_mul_left (2 * K + M + 2) (h1.trans h3)
    unfold simBound
    dsimp only [D']
    nlinarith
  have hb : simBound K M n (c₁ * (s n + 1)) < 2 ^ w :=
    calc _ ≤ D' * (n + 1) ^ (es + 1) := hpoly
      _ < 2 ^ logWidth (D' + (es + 1)) n := OfTuring.lt_two_pow_logWidth D' (es + 1) n
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide)
        ((logWidth_mono (by omega) le_rfl).trans hw)
  obtain ⟨steps, hsteps, hex⟩ := executesInWriteSpace_simProgram_of_runsInSpace
    (fun _ _ _ => rfl) (Fintype.equivFin Q) hhalt (htm a).2.2 hb
    (by
      rw [hout, encBool_apply, List.length_singleton]
      unfold logWidth at hw
      nlinarith)
  rw [hout, encBool_apply, BitString.lsbValue_singleton] at hex
  refine ⟨(indicator A a).toNat, steps, Finset.Ico (n + 1) (n + 1 + 2 * K * (c₁ * (s n + 1) + 1)),
    hex, hsteps.trans ?_, ?_, Bool.toNat_le _, ?_⟩
  · unfold simTime
    dsimp only [C, M, n]
    nlinarith [Nat.zero_le (c₁ * (stepCost K (Fintype.card Q) + 2) * t (enc a).length),
      Nat.zero_le (c₁ * (stepCost K (Fintype.card Q) + 2)),
      Nat.zero_le ((2 * K * (c₁ + c₁ + 1) + 13) * t (enc a).length)]
  · rw [Nat.card_Ico, Nat.add_sub_cancel_left]
    dsimp only [C, n]
    nlinarith [Nat.zero_le ((c₁ + c₁) * (stepCost K M + 2) * s (enc a).length),
      Nat.zero_le (2 * K * (c₁ + 1) * s (enc a).length), Nat.zero_le (2 * K * c₁)]
  · by_cases ha : a ∈ A <;> simp [indicator, ha]

/-! ### 3. Binary `PALINDROME` constant-space linear-time witness -/

/-- The binary palindrome language `{x : List Bool | x.reverse = x}`. -/
@[expose] def palindromeLang : Set (List Bool) :=
  {x | x.reverse = x}

section PalindromeProgram

private abbrev palR0 : Fin 7 := ⟨0, by decide⟩
private abbrev palROne : Fin 7 := ⟨1, by decide⟩
private abbrev palRLeft : Fin 7 := ⟨2, by decide⟩
private abbrev palRRight : Fin 7 := ⟨3, by decide⟩
private abbrev palRA : Fin 7 := ⟨4, by decide⟩
private abbrev palRB : Fin 7 := ⟨5, by decide⟩
private abbrev palRAns : Fin 7 := ⟨6, by decide⟩

private abbrev palAdd (d i j : Fin 7) : Code .additive 7 := .op (Op.addAdditive d i j)
private abbrev palSub (d i j : Fin 7) : Code .additive 7 :=
  .op (.alu ⟨.bin .sub, by decide⟩ d ![i, j])

private def palindromeBody : Code .additive 7 :=
  .seq (.op (.load palRA palRLeft)) <|
  .seq (.op (.load palRB palRRight)) <|
  .seq (.branch (.eq palRA palRB) (.op (.copy palR0 palR0)) (.op (.const palRAns 0))) <|
  .seq (palAdd palRLeft palRLeft palROne) (palSub palRRight palRRight palROne)

private def palindromeCode : Code .additive 7 :=
  .seq (.op (.const palROne 1)) <|
  .seq (.op (.const palRAns 1)) <|
  .seq (.op (.load palRRight palR0)) <|
  .seq (.op (.const palRLeft 1)) (.loop (.lt palRLeft palRRight) palindromeBody)

private theorem noStore_palindromeCode : palindromeCode.NoStore := by
  simp [palindromeCode, palindromeBody, palAdd, palSub, Op.addAdditive, Code.NoStore]

private theorem palindrome_prefix_iff_reverse {x : List Bool} {l r : ℕ}
    (hl1 : 1 ≤ l) (hsum : l + r = x.length + 1) (hge : ¬ l < r) :
    (∀ j < l - 1, x.getD j false = x.getD (x.length - 1 - j) false) ↔ x.reverse = x := by
  rw [List.ext_getElem_iff]
  simp only [List.length_reverse, true_and, List.getElem_reverse]
  constructor
  · intro hall j hj _
    have hmir_lt : x.length - 1 - j < x.length := by omega
    by_cases hjl : j < l - 1
    · simpa [List.getD_eq_getElem?_getD, hj, hmir_lt] using (hall j hjl).symm
    · by_cases hmir : x.length - 1 - j < l - 1
      · simpa [List.getD_eq_getElem?_getD, hj, hmir_lt,
          show x.length - 1 - (x.length - 1 - j) = j by omega] using hall (x.length - 1 - j) hmir
      · congr 1
        omega
  · intro hrev j hj
    have hjx : j < x.length := by omega
    have hmirx : x.length - 1 - j < x.length := by omega
    simpa [List.getD_eq_getElem?_getD, hjx, hmirx] using (hrev j hjx hjx).symm

private theorem palindrome_body_spec {w l r : ℕ} {x : List Bool} {d0 : Data 7}
    (hfit : InputFits w (x.map Bool.toNat)) (hl1 : 1 ≤ l) (hlt : l < r) (hrn : r ≤ x.length)
    (hmem : d0.mem = (Data.init (x.map Bool.toNat) : Data 7).mem)
    (hr0 : d0.regs palR0 = 0) (hr1 : d0.regs palROne = 1)
    (hl : d0.regs palRLeft = l) (hr : d0.regs palRRight = r) (hans : d0.regs palRAns ≤ 1) :
    ∃ d1, ExecWithin w palindromeBody d0 d1 8 ∧
      d1.mem = d0.mem ∧ d1.regs palR0 = 0 ∧ d1.regs palROne = 1 ∧
      d1.regs palRLeft = l + 1 ∧ d1.regs palRRight = r - 1 ∧ d1.regs palRAns ≤ 1 ∧
      (d1.regs palRAns = 1 ↔
        d0.regs palRAns = 1 ∧ x[l - 1]'(by omega) = x[r - 1]'(by omega)) := by
  have hlen : x.length < 2 ^ w := by simpa only [Fits, List.length_map] using hfit.1
  have hmem_at : ∀ {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ x.length),
      d0.mem k = (x[k - 1]'(by omega)).toNat := fun {k} hk1 hkn => by
    conv_lhs => rw [hmem, show k = (k - 1) + 1 by omega]
    simp [Data.init_mem_succ, List.getD_eq_getElem?_getD, show k - 1 < x.length by omega]
  have hml := hmem_at hl1 (by omega)
  have hmr := hmem_at (by omega) hrn
  apply WP.exists_execWithin
  wram_exec [palindromeBody, palAdd, palSub, hr0, hr1, hl, hr, hml, hmr]
  · have hxe : x[l - 1]'(by omega) = x[r - 1]'(by omega) := by
      cases h1 : x[l - 1]'(by omega) <;> cases h2 : x[r - 1]'(by omega) <;> simp_all
    wram_simp [hr0, hr1, hans]
    simp [hxe]
  · wram_simp [hr0, hr1]
    simp [mt (congrArg Bool.toNat) hc]

private theorem palindrome_loop_spec {w : ℕ} {x : List Bool}
    (hfit : InputFits w (x.map Bool.toNat)) :
    ∀ (d : ℕ) (l r : ℕ) (d0 : Data 7),
      r - l ≤ d → 1 ≤ l → r ≤ x.length → l + r = x.length + 1 →
      d0.mem = (Data.init (x.map Bool.toNat) : Data 7).mem →
      d0.regs palR0 = 0 → d0.regs palROne = 1 →
      d0.regs palRLeft = l → d0.regs palRRight = r → d0.regs palRAns ≤ 1 →
      (d0.regs palRAns = 1 ↔ ∀ j < l - 1, x.getD j false = x.getD (x.length - 1 - j) false) →
      ∃ y, ExecWithin w (.loop (.lt palRLeft palRRight) palindromeBody) d0 y (10 * d + 2) ∧
        y.regs palRAns ≤ 1 ∧ (y.regs palRAns = 1 ↔ x.reverse = x) := by
  intro d
  induction d with
  | zero =>
    intro l r d0 hdiff hl1 hrn hsum _ _ _ hl hr hans hiff
    exact ⟨d0, (ExecWithin.loop_exit (by simp only [Cond.holds_lt, hl, hr]; omega)).mono (by omega),
      hans, hiff.trans (palindrome_prefix_iff_reverse hl1 hsum (by omega))⟩
  | succ d ih =>
    intro l r d0 hdiff hl1 hrn hsum hmem hr0 hr1 hl hr hans hiff
    by_cases hlt : l < r
    · obtain ⟨d1, hb_ex, hm1, h01, h11, hl1', hr1', hans1, hiff1⟩ :=
        palindrome_body_spec hfit hl1 hlt hrn hmem hr0 hr1 hl hr hans
      have hiff_next : d1.regs palRAns = 1 ↔
          ∀ j < (l + 1) - 1, x.getD j false = x.getD (x.length - 1 - j) false := by
        have hcur_iff : (x[l - 1]'(by omega) = x[r - 1]'(by omega)) ↔
            x.getD (l - 1) false = x.getD (x.length - 1 - (l - 1)) false := by
          simp [show x.length - 1 - (l - 1) = r - 1 by omega, List.getD_eq_getElem?_getD,
            show l - 1 < x.length by omega, show r - 1 < x.length by omega]
        rw [hiff1, hiff, hcur_iff]
        grind
      obtain ⟨y, hloop_y, hy_le, hy_iff⟩ := ih (l + 1) (r - 1) d1 (by omega) (by omega) (by omega)
        (by omega) (hm1.trans hmem) h01 h11 hl1' hr1' hans1 hiff_next
      exact ⟨y, (ExecWithin.loop_iter (by simpa [Cond.holds_lt, hl, hr] using hlt)
        hb_ex hloop_y).mono (by omega), hy_le, hy_iff⟩
    · exact ⟨d0,
        (ExecWithin.loop_exit (by simpa [Cond.holds_lt, hl, hr] using hlt)).mono (by omega),
        hans, hiff.trans (palindrome_prefix_iff_reverse hl1 hsum hlt)⟩

end PalindromeProgram

/-- Binary palindromes are decided on an additive word RAM in linear time and constant write space
(performing zero memory writes). -/
theorem palindrome_mem_RAMTISP_additive_linear_const :
    palindromeLang ∈ RAMTISP .additive encBits id (fun _ => 1) := by
  refine ⟨10, 1, by omega, 7, palindromeCode.program palRAns, fun x w hw hfit => ?_,
    inputAdmissible_of_widthIndependent _ _⟩
  dsimp only [encBits_apply, id_eq] at hw hfit ⊢
  have hw1 : Fits w 1 := fits_one (by
    unfold logWidth at hw
    omega)
  have hcode :
      ∃ y, ExecWithin w palindromeCode (Data.init (x.map Bool.toNat)) y (10 * x.length + 6) ∧
      y.regs palRAns ≤ 1 ∧ (y.regs palRAns = 1 ↔ x.reverse = x) := by
    apply WP.exists_execWithin
    wram_exec [palindromeCode, hw1]
    refine WP.name fun d0 hd0 => ?_
    obtain ⟨y, hloop, hy_le, hy_iff⟩ := palindrome_loop_spec hfit x.length 1 x.length d0
      (by omega) le_rfl le_rfl (by omega) (hd0 ▸ rfl) (by wram_simp [hd0, Data.init_regs])
      (by wram_simp [hd0]) (by wram_simp [hd0])
      (by wram_simp [hd0, Data.init_regs, Data.init_mem_zero, List.length_map]) (by wram_simp [hd0])
      (by simp [hd0, wram_simps])
    exact WP.of_execWithin hloop ⟨by omega, hy_le, hy_iff⟩
  obtain ⟨y, ⟨n, hn, hex⟩, hy_le, hy_iff⟩ := hcode
  obtain ⟨ts, hts⟩ := hex.exists_trace
  exact ⟨y.regs palRAns, n + 1, ∅,
    hts.executesInWriteSpace (by simp [hts.writes_eq_empty_of_noStore noStore_palindromeCode])
      palRAns,
    by omega, by simp, hy_le, hy_iff⟩

end Cslib.WordRAM
