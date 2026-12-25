/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.AuxPDA.Sequential
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputPrefix
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindWork
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.MarkWork
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordMoves
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.HaltingTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FrameMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelOnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes.Run
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.FinCases

/-!
# Deterministic queries on stored registers and read-only input

A query runs a deterministic machine on an input split between a stored prefix and the
physical input. The counting auxiliary pushdown automaton preserves its stack throughout
the query. `exists_logspaceWordWriter` writes a logarithmically bounded result from physical input,
preserving the stack and output and returning the input head to the left sentinel.
`exists_prefixQuery_of_inSpace` gives a polynomial clock and a logarithmic
visited-cell bound starting with the prefix prepared. The answer is buffered on a rewound
work tape. Framing the register has its own linear clock and visited-cell bound. The
composed framing and query theorem certifies the clock and unique occurrence trace.
-/

public section

namespace Turing.CountingAuxPDA

variable {k : ℕ} {Symbol StackSym : Type} {input : List Symbol}

open MultiTapeTM in
/-- Run a deterministic tape query on selected work tapes of a counting auxiliary pushdown
automaton. The last selected tape supplies a prepared prefix followed by the physical input. -/
noncomputable def prefixQuery {Q : Type} {m : ℕ} (tm : MultiTapeTM k Symbol Q)
    (layout : Fin (k + 1) ↪ Fin m) : CountingAuxPDA m Symbol StackSym (InputPrefix.Control Q) :=
  ofMultiTapeCTM (MultiTapeCTM.ofDeterministic ((InputPrefix.machine tm).extendTapes layout))

open MultiTapeTM in
/-- The initial state of a prefix query reads from the prepared prefix. -/
theorem prefixQuery_q₀ {Q : Type} {m : ℕ} (tm : MultiTapeTM k Symbol Q)
    (layout : Fin (k + 1) ↪ Fin m) :
    (prefixQuery (StackSym := StackSym) tm layout).q₀ = .run .stored tm.q₀ := by
  simp [prefixQuery, ofMultiTapeCTM, MultiTapeCTM.ofDeterministic, InputPrefix.machine_q₀,
    MultiTapeTM.extendTapes, MultiTapeTM.adapt]

open MultiTapeTM in
/-- A prefix query offers at most one transition occurrence at every configuration. -/
theorem prefixQuery_actions_length_le_one {Q : Type} {m : ℕ} (tm : MultiTapeTM k Symbol Q)
    (layout : Fin (k + 1) ↪ Fin m)
    (cfg : AuxPDA.Cfg m Symbol StackSym (InputPrefix.Control Q) input) :
    ((prefixQuery tm layout).actions cfg).length ≤ 1 :=
  ofDeterministic_actions_length_le_one _ cfg

private theorem existsUnique_runBranch_ofDeterministic_of_runFrom {Q : Type} {m : ℕ}
    (tm : MultiTapeTM m Symbol Q) (cfg : AuxPDA.Cfg m Symbol StackSym Q input) (fuel : ℕ)
    {finish : Cfg m Symbol Q input} (hrun : tm.runFrom cfg.tapes fuel = finish)
    (hhalt : finish.Halted) :
    ∃! indices : List ℕ, indices.length ≤ fuel ∧
      (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic tm)).runBranch cfg indices =
        some ⟨finish, cfg.stack⟩ := by
  have hh : (tm.runFrom cfg.tapes fuel).Halted := hrun.symm ▸ hhalt
  simpa only [hrun] using existsUnique_runBranch_ofDeterministic tm cfg fuel hh

open MultiTapeTM in
/-- Every branch of the query halts within the doubled clock. Its unique complete trace
retains the auxiliary stack and the unselected work tapes. -/
theorem prefixQuery_runBranch {Q : Type} {m : ℕ} (tm : MultiTapeTM k Symbol Q)
    (pre : List Symbol) (cfg : Cfg k Symbol Q (pre ++ input))
    (layout : Fin (k + 1) ↪ Fin m) (tapes : Fin m → ℤ → Option Symbol) (heads : Fin m → ℤ)
    (stack : List StackSym)
    {t : ℕ} (ht : (tm.runFrom cfg t).Halted) :
    let start := embed layout (InputPrefix.config pre cfg) tapes heads
    let final := embed layout (InputPrefix.config pre (tm.runFrom cfg t)) tapes heads
    (prefixQuery tm layout).HaltsWithin (2 * t) ⟨start, stack⟩ ∧
      ∃! indices : List ℕ, indices.length ≤ 2 * t ∧
        (prefixQuery tm layout).runBranch ⟨start, stack⟩ indices = some ⟨final, stack⟩ := by
  let embedded := (InputPrefix.machine tm).extendTapes layout
  have hr : embedded.runFrom (embed layout (InputPrefix.config pre cfg) tapes heads) (2 * t) =
      embed layout (InputPrefix.config pre (tm.runFrom cfg t)) tapes heads := by
    rw [runFrom_embed, InputPrefix.runFrom_config]
  have hhalt : (embed layout (InputPrefix.config pre (tm.runFrom cfg t)) tapes heads).Halted :=
    (InputPrefix.config_halted_iff pre _).mpr ht
  exact ⟨(ofMultiTapeCTM_haltsWithin_iff _ _ _ _).mpr
      ((MultiTapeCTM.haltsWithin_ofDeterministic_iff embedded _ _).mpr (hr.symm ▸ hhalt)),
    existsUnique_runBranch_ofDeterministic_of_runFrom embedded ⟨_, stack⟩ (2 * t) hr hhalt⟩

open MultiTapeTM in
/-- A bound on the simulator's visited cells adds to a bound on the starting head coordinates
to bound every occurrence prefix of the query. -/
theorem prefixQuery_abs_workTapePos_le_of_space {Q : Type} {m : ℕ} {input : List Symbol}
    (tm : MultiTapeTM k Symbol Q) (layout : Fin (k + 1) ↪ Fin m)
    {cfg out : AuxPDA.Cfg m Symbol StackSym (InputPrefix.Control Q) input}
    {fuel r s : ℕ} {indices : List ℕ}
    (hclock : (prefixQuery tm layout).HaltsWithin fuel cfg)
    (hspace : (MultiTapeNTM.RunPath.ofDeterministic
      ((InputPrefix.machine tm).extendTapes layout) cfg.tapes fuel).space ≤ s)
    (h : (prefixQuery tm layout).runBranch cfg indices = some out) (i : Fin m)
    (hpos : |cfg.tapes.workTapePos i| ≤ (r : ℤ)) :
    |out.tapes.workTapePos i| ≤ (r + s : ℕ) := by
  have hb := ofDeterministic_abs_workTapePos_sub_le_space _ cfg out hclock hspace h i
  have ht := abs_add_le (out.tapes.workTapePos i - cfg.tapes.workTapePos i)
    (cfg.tapes.workTapePos i)
  rw [sub_add_cancel] at ht
  omega

open MultiTapeTM in
/-- Starting a query puts the stored-prefix head at one and the other selected heads at zero.
Unselected work heads retain their starting positions. -/
theorem prefixQuery_initial_abs_workTapePos_le {Q : Type} {m : ℕ}
    (tm : MultiTapeTM k Symbol Q) (pre : List Symbol) (hpre : pre ≠ [])
    (layout : Fin (k + 1) ↪ Fin m) (tapes : Fin m → ℤ → Option Symbol) (heads : Fin m → ℤ)
    {r : ℕ} (hr : ∀ i, |heads i| ≤ (r : ℤ)) (i : Fin m) :
    |(embed layout (InputPrefix.config pre (tm.initCfg (pre ++ input)))
      tapes heads).workTapePos i| ≤ (max 1 r : ℕ) := by
  by_cases hi : i ∈ Set.range layout
  · obtain ⟨j, rfl⟩ := hi
    rw [embed_workTapePos_embed, tm.initCfg_eq_wordsCfg, InputPrefix.config_wordsCfg pre hpre]
    cases j using Fin.lastCases with
    | last => simp
    | cast j => simp
  · rw [embed_workTapePos_of_notMem_range _ _ _ _ hi]
    exact (hr i).trans (Int.ofNat_le.mpr (le_max_right _ _))

private lemma add_le_mul_of_le_mul {a c d L : ℕ} (h : a ≤ d * L) (hL : 0 < L) :
    a + c ≤ (d + c) * L :=
  (Nat.add_le_add h (Nat.le_mul_of_pos_right c hL)).trans_eq (by ring)

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput in
/-- A workspace certificate for a query on registers and read-only input gives a reusable
native query routine on the live register values. The selected machine clears its scratch
tapes and returns both input heads to their entry positions, leaving only the buffered answer.
The clock is polynomial in the physical input length and the visited work cells are logarithmic. -/
theorem exists_prefixQuery_of_inSpace {ρ α β : Type}
    {encR : ρ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : ρ × α → β} {S : ρ × α → ℕ} (live : ρ × α → Prop) (s : ℕ)
    (h : ComputableInSpaceWithOutput f (encProd encR encA) encB S)
    (hctx : CoversContext encR encA S)
    (hbudget : ∀ p, live p → S p ≤ s * (Nat.log2 (encA p.2).length + 1)) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (k + 1) Bool Q) (C d W : ℕ),
      ∀ p, live p →
        let input := encA p.2
        let pre := delimit (encR p.1)
        let cfg := InputPrefix.config pre (tm.initCfg (pre ++ input))
        let done := InputPrefix.config pre
          (wordsCfg (pre ++ input) none
            (Function.update (fun _ => []) (Fin.last k) (encB (f p))) [] : Cfg (k + 1) Bool Q _)
        ∃ t, 2 * t ≤ C * (input.length + 1) ^ d ∧
          ∀ {m : ℕ} (layout : Fin (k + 1 + 1) ↪ Fin m)
              (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ),
            (MultiTapeNTM.RunPath.ofDeterministic
              ((InputPrefix.machine tm).extendTapes layout)
              (embed layout cfg tapes heads) (2 * t)).space ≤
                W * (Nat.log2 input.length + 1) + (m - (k + 1 + 1)) ∧
            ∀ {StackSym : Type} (stack : List StackSym),
              (prefixQuery tm layout).HaltsWithin (2 * t) ⟨embed layout cfg tapes heads, stack⟩ ∧
                ∃! indices : List ℕ, indices.length ≤ 2 * t ∧
                  (prefixQuery tm layout).runBranch ⟨embed layout cfg tapes heads, stack⟩ indices =
                    some ⟨embed layout done tapes heads, stack⟩ := by
  obtain ⟨time, c, ⟨j, Q, hQ, raw, hr⟩, hresult⟩ := h
  have := hQ
  obtain ⟨b, hb⟩ := hctx
  let B := b * (s + 1)
  let V := c * (s + 1)
  obtain ⟨d, hd⟩ := raw.toMultiTapeNTM.exists_runsInTime_polynomial_of_runsInSpace_log V
  let tm := (tidy false true raw).outputToWord
  let D := (2 * (2 * B + 3)) ^ d
  refine ⟨j + j, _, inferInstance, tm, 2 * (4 * D + 4 * V + 2 * j + 6), d + 1,
    4 * V + 2 * j * (3 * V + 2 * j + 3) + 2 * j + 2 * B + 7, fun p hp => ?_⟩
  let w := encA p.2
  let pre := delimit (encR p.1)
  let L := Nat.log2 w.length + 1
  let v := c * (S p + 1)
  let m := (pre ++ w).length
  have hS : S p + 1 ≤ (s + 1) * L := add_le_mul_of_le_mul (hbudget p hp) (Nat.succ_pos _)
  have hv : v ≤ V * L := (Nat.mul_le_mul_left c hS).trans_eq (Nat.mul_assoc ..).symm
  have hout : (encB (f p)).length ≤ V * L := (hresult p).trans hv
  have hR : (encR p.1).length ≤ B * L := (Nat.le_add_right _ _).trans ((hb p).trans
    ((Nat.mul_le_mul_left b hS).trans_eq (Nat.mul_assoc ..).symm))
  have hpre : pre.length ≤ 2 * (B * L) + 1 := by enc_len [pre]
  have hL : L ≤ w.length + 1 := Nat.succ_le_succ (Nat.log2_le_self _)
  have hpacked : m + 1 ≤ (2 * B + 3) * (w.length + 1) := by
    have := Nat.mul_le_mul_left (2 * B) hL
    simp only [m, List.length_append, Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at *
    omega
  obtain ⟨hOut, hTime, hSpace⟩ : raw.ComputesInTimeAndSpace (pre ++ w) _ _ v := hr p
  obtain ⟨_, _, ⟨rfl, rfl⟩, path, hhead, hlast, htime, hspace⟩ :=
    (transformsTapes_iff_nil_output.mp ((ComputesInTimeAndSpace.computesTidily_tidy
      (by decide : false ≠ true) ⟨hOut, hd (hSpace.mono (hv.trans (Nat.mul_le_mul_left _
        (Nat.succ_le_succ ((Nat.log2_eq_log_two (n := w.length)).trans_le
          ((Nat.log_mono_right (by simp [w])).trans_eq (Nat.log2_eq_log_two ..).symm))))))
        hTime, hSpace⟩).outputToWord)) (pre ++ w) (fun _ => []) ⟨rfl, rfl⟩
  have hstart : path.head = tm.initCfg (pre ++ w) := hhead.trans (initCfg_eq_wordsCfg _).symm
  have hend := hstart ▸ (runPath_last_eq_runFrom path).symm.trans hlast
  refine ⟨path.time, ?_, fun layout tapes heads => ⟨?_, fun stack => ?_⟩⟩
  · let E := (w.length + 1) ^ (d + 1)
    have hC : polyClock d m ≤ 2 * (D * E) := Nat.mul_le_mul_left 2
      (((Nat.pow_le_pow_left ((Nat.mul_le_mul_left 2 hpacked).trans_eq (Nat.mul_assoc ..).symm)
        d).trans_eq (Nat.mul_pow ..)).trans (Nat.mul_le_mul_left D
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d))))
    have hVL : V * L ≤ V * E := Nat.mul_le_mul_left V <| hL.trans (Nat.le_self_pow (by omega) _)
    change path.time ≤ 2 * polyClock d m + 3 * v + 2 * j + 4 + (encB (f p)).length + 2 at htime
    exact (Nat.mul_le_mul_left 2 ((by omega : path.time ≤ 4 * (D * E) + 4 * (V * E) +
      (2 * j + 6)).trans (add_le_mul_of_le_mul (d := 4 * D + 4 * V) (L := E)
        (le_of_eq (by ring)) (pow_pos (Nat.succ_pos _) _)))).trans_eq (by ring)
  · rw [← embedHom_apply, ← MultiTapeNTM.RunPath.map_ofDeterministic]
    refine (space_map_embedHom_le (InputPrefix.machine tm) layout tapes heads _).trans
      (Nat.add_le_add_right ((InputPrefix.space_runPath_le tm pre _ path.time).trans ?_) _)
    rw [show MultiTapeNTM.RunPath.ofDeterministic tm _ path.time = path from
      hstart ▸ path.eq_ofDeterministic.symm]
    have hB : 2 * j * (3 * v + 2 * j + 3) ≤ 2 * j * ((3 * V + 2 * j + 3) * L) :=
      Nat.mul_le_mul_left (2 * j) ((Nat.add_assoc (3 * v) (2 * j) 3).le.trans
        ((add_le_mul_of_le_mul ((Nat.mul_le_mul_left 3 hv).trans_eq (Nat.mul_assoc ..).symm)
          (Nat.succ_pos _)).trans_eq (by ring)))
    exact ((by omega : _ ≤ 4 * (V * L) + 2 * j * ((3 * V + 2 * j + 3) * L) + 2 * (B * L) +
      (2 * j + 7)).trans (add_le_mul_of_le_mul (d := 4 * V + 2 * j * (3 * V + 2 * j + 3) + 2 * B)
        (L := L) (le_of_eq (by ring)) (Nat.succ_pos _))).trans_eq (by ring)
  · exact hend ▸ prefixQuery_runBranch tm pre _ layout tapes heads stack (hend.symm ▸ rfl)

private def moveWriterInput (k : ℕ) (d : SignType) : MultiTapeTM k Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ => ⟨d, fun _ => (none, 0), none, none⟩

open MultiTapeTM in
private theorem runsBetween_moveWriterInput {input : List Bool} {k : ℕ}
    (c c' : Cfg k Bool Unit input) (d : SignType)
    (hp : moveInputPos c.inputPos d = c'.inputPos)
    (ht : c.workTapes = c'.workTapes) (hh : c.workTapePos = c'.workTapePos)
    (ho : c.output = c'.output) :
    RunsBetween (moveWriterInput k d) c c' 1 (k * (1 + 1)) := by
  apply RunsBetween.of_runFrom
  rw [runFrom_one, step_of_state rfl]
  simp only [moveWriterInput, MultiTapeTM.tr_ofTr]
  refine Cfg.ext rfl hp ht ?_ ?_
  · simpa only [Turing.Action.apply, Cfg.withState, Int.add_zero, SignType.coe_zero] using hh
  · simpa only [Turing.Action.apply, Cfg.withState, Option.toList_none, List.append_nil] using ho

open MultiTapeTM in
/-- Compile a logarithmic-space function into a deterministic auxiliary tape routine.
It reads the physical input directly, preserves the existing stack and output, and leaves
the encoded result on its last tape with every work head rewound and the other tapes blank. -/
theorem exists_logspaceWordWriter {A B Stack : Type}
    {encA : A ↪ List Bool} {encB : B ↪ List Bool} {f : A → B}
    (hf : ComputableInSpaceWithOutput f encA encB (fun a => (encA a).length.log2)) :
    ∃ (scratch : ℕ) (Q : Type) (writer : CountingAuxPDA (scratch + 1) Bool Stack Q)
      (clock : ℕ → ℕ) (spaceFactor : ℕ),
      Finite Q ∧ Cslib.PolynomiallyBounded clock ∧
      (∀ {input : List Bool} (cfg : AuxPDA.Cfg (scratch + 1) Bool Stack Q input),
        (writer.actions cfg).length ≤ 1) ∧
      ∀ a (stack : List Stack) (out : List Bool),
        let input := encA a
        let start : AuxPDA.Cfg (scratch + 1) Bool Stack Q input :=
          ⟨wordsCfgAt input 0 (some writer.q₀) (fun _ => []) out, stack⟩
        let done : AuxPDA.Cfg (scratch + 1) Bool Stack Q input :=
          ⟨wordsCfgAt input 0 none
            (Function.update (fun _ => []) (Fin.last scratch) (encB (f a))) out, stack⟩
        writer.HaltsWithin (clock input.length) start ∧
          (∃ trace, writer.runBranch start trace = some done) ∧
          ∀ trace reached, writer.runBranch start trace = some reached →
            ∀ i, |reached.tapes.workTapePos i| ≤ (spaceFactor * (input.length.log2 + 1) : ℕ) := by
  obtain ⟨originalTime, wordFactor, hOriginal, hLength⟩ := hf
  obtain ⟨time, workFactor, ⟨budget, hBudgetPoly, hBudget⟩, hmachine⟩ :=
    ComputableInLogSpace.exists_polyBounded_time ⟨originalTime, wordFactor, hOriginal⟩
  obtain ⟨constant, _, scratch, Q, hFinite, tm, hTidy⟩ := Internal.NormalForm.exactBounds hmachine
  have := hFinite
  let program := ((moveWriterInput (scratch + 1) 1).seq tm.outputToWord).seq
    (moveWriterInput (scratch + 1) (-1))
  let writer := ofMultiTapeCTM (StackSym := Stack) (MultiTapeCTM.ofDeterministic program)
  let overhead := scratch + 4 + 4 * (scratch + 1)
  have hDet {input : List Bool} (c) := ofDeterministic_actions_length_le_one
    (Stack := Stack) (input := input) program c
  refine ⟨scratch, _, writer,
    fun n => constant * (budget n + 1) + wordFactor * (n.log2 + 1) + 4,
    constant * (workFactor + 1) + 2 * wordFactor + overhead, inferInstance,
    (((Cslib.PolynomiallyBounded.const constant).mul
      (hBudgetPoly.add (.const 1))).add
      (Cslib.polynomiallyBounded_mul_log2_add_one wordFactor)).add (.const 4),
    hDet, fun a stack out => ?_⟩
  intro input start done
  let L := input.length.log2 + 1
  let res := Function.update (fun _ => []) (Fin.last scratch) (encB (f a))
  obtain ⟨_, _, he, ⟨rfl, rfl⟩, hs⟩ :=
    transformsTapes_iff_runFrom.mp (hTidy a).outputToWord input (fun _ => []) out ⟨rfl, rfl⟩
  have hRun := ((runsBetween_moveWriterInput (k := scratch + 1)
    (wordsCfgAt input 0 none (fun _ => []) out) (wordsCfg input none (fun _ => []) out) 1
    (Fin.ext (by simp [wordsCfgAt, wordsCfg, val_moveInputPos_pos])) rfl rfl rfl).seq
    (show RunsBetween tm.outputToWord (wordsCfg input none (fun _ => []) out)
      (wordsCfg input none res out) (constant * (time a + 1) + (encB (f a)).length + 2)
      (constant * (workFactor * L + 1) + 2 * (encB (f a)).length + scratch + 4) from
      ⟨by simpa only [List.append_nil, wordsCfg, Cfg.withState] using he, hs⟩)).seq
    (runsBetween_moveWriterInput (k := scratch + 1) (wordsCfg input none res out)
      (wordsCfgAt input 0 none res out) (-1)
      (Fin.ext (by simp [wordsCfgAt, wordsCfg])) rfl rfl rfl)
  obtain ⟨trace, ⟨hLen, hTrace⟩, _⟩ :=
    existsUnique_runBranch_ofDeterministic_of_runFrom program start _ hRun.1 rfl
  have hFuel : writer.HaltsWithin _ start :=
    (haltsWithin_of_runBranch_of_actions_length_le_one writer hDet hTrace rfl).mono hLen
  have hTime : 1 + (constant * (time a + 1) + (encB (f a)).length + 2) + 1 ≤
      constant * (budget input.length + 1) + wordFactor * L + 4 := by
    have hb : time a ≤ budget input.length := hBudget a
    have := Nat.mul_le_mul_left constant (Nat.add_le_add_right hb 1)
    have : (encB (f a)).length ≤ wordFactor * L := hLength a
    omega
  have hSpace : (scratch + 1) * (1 + 1) +
      (constant * (workFactor * L + 1) + 2 * (encB (f a)).length + scratch + 4) +
      (scratch + 1) * (1 + 1) ≤ (constant * (workFactor + 1) + 2 * wordFactor + overhead) * L := by
    have h₁ : constant * (workFactor * L + 1) ≤ constant * (workFactor + 1) * L :=
      (Nat.mul_le_mul_left constant (add_le_mul_of_le_mul (c := 1) (d := workFactor) le_rfl
        (Nat.succ_pos _))).trans_eq (Nat.mul_assoc ..).symm
    have h₂ : 2 * (encB (f a)).length ≤ 2 * (wordFactor * L) := Nat.mul_le_mul_left 2 (hLength a)
    exact ((by
      dsimp only [overhead]
      omega : _ ≤ constant * (workFactor + 1) * L + 2 * (wordFactor * L) + overhead).trans
      (add_le_mul_of_le_mul (d := constant * (workFactor + 1) + 2 * wordFactor) (L := L)
        (le_of_eq (by ring)) (Nat.succ_pos _))).trans_eq (by ring)
  refine ⟨hFuel.mono hTime, ⟨trace, hTrace⟩, fun _ reached hr i => ?_⟩
  simpa only [show start.tapes.workTapePos i = 0 from rfl, sub_zero] using
    (ofDeterministic_abs_workTapePos_sub_le_space program start reached hFuel hRun.2 hr i).trans
      (Int.ofNat_le.mpr hSpace)

end Turing.CountingAuxPDA

namespace Turing.MultiTapeTM

/-- Read a word on work tape `1`, writing its frame on blank work tape `0`.
Tape `2` is blank scratch. The physical input head is stationary. -/
noncomputable def frameWorkWord :
    MultiTapeTM 3 Bool
      (MarkWorkState ⊕ (((Unit × Option Bool × Bool) ⊕ RewindState) ⊕ RewindWorkState) ⊕
        MarkWorkState) :=
  ((Encodings.frameT.toTM.seq (rewindInput Bool)).onWords true).freezeInput

/-- Framing uses linear time and work cells and preserves the source word and physical
input cursor. Both word heads finish at their entry coordinates, which can be chosen
independently. -/
theorem runsBetween_frameWorkWord {input : List Bool} (pos : Fin (input.length + 2))
    (word : List Bool) (origins : Fin 3 → ℤ) (out : List Bool) :
    RunsBetween frameWorkWord
      ((wordsCfgAt input pos (some ()) ![[], word, []] out).shift origins)
      ((wordsCfgAt input pos (some ()) ![delimit word, word, []] out).shift origins)
      (6 * word.length + 15) (6 * word.length + 20) := by
  have htidy := Encodings.frameT.computesTidily word
  rw [show Encodings.frameT.q₀ = () from rfl, Encodings.frameT_run] at htidy
  obtain ⟨pos', ws', _, hrun, ⟨rfl, hwords, rfl⟩, hspace⟩ :=
    (htidy.onWords true).freezeInput input pos ![[], word, []] out
      (funext fun i => by fin_cases i <;> simp [Function.update])
  have hout : ws' = ![delimit word, word, []] := by
    rw [hwords]
    exact funext fun i => by fin_cases i <;> simp [Function.update]
  have htime : 4 * word.length + 8 + (delimit word).length + 6 = 6 * word.length + 15 := by enc_len
  rw [hout, htime] at hrun
  rw [htime] at hspace
  apply RunsBetween.shift
  refine ⟨by simpa only [frameWorkWord, wordsCfgAt, Cfg.withState, List.append_nil] using hrun, ?_⟩
  simp only [frameWorkWord, wordsCfgAt, Cfg.withState]
  exact hspace.trans (by enc_len)

/-- Select the framed parent and the destination holding the second word. -/
private def pairWorkTapes : Fin 2 ↪ Fin 4 :=
  ⟨![0, 3], by decide⟩

/-- Form the framed encoding of two raw words on work tapes 1 and 3. Tapes 0 and 2
are blank scratch. The joined word replaces the second word and its left endpoint
moves left by the framed first word's length. -/
noncomputable def packWorkPair :=
  (frameWorkWord.extendTapes (Fin.castSuccEmb : Fin 3 ↪ Fin 4)).seq
    ((prependWorkWord Bool).extendTapes pairWorkTapes)

/-- With the heads on the first cells of the two words and their blank scratch tapes,
the packing machine preserves the first word and physical input cursor. Its time and
visited work cells are linear in the length of the first word. -/
theorem runsBetween_packWorkPair {input : List Bool} (pos : Fin (input.length + 2))
    (first second : List Bool) (origins : Fin 4 → ℤ) (out : List Bool) :
    let start := FreezeInput.atPos pos (tapesCfg [] ![[], first, [], second] origins origins out)
    let finalOrigins := Function.update origins 3 (origins 3 - (delimit first).length)
    let finish := FreezeInput.atPos pos
      (tapesCfg [] ![[], first, [], encProd encBits encBits (first, second)] finalOrigins
        finalOrigins out)
    let steps := 6 * first.length + 15 + ((delimit first).length + 1 + ((delimit first).length + 2))
    RunsBetween packWorkPair start finish steps (4 * (steps + 1)) := by
  let e : Fin 3 ↪ Fin 4 := Fin.castSuccEmb
  let onInput {n : ℕ} (c : Cfg n Bool Unit []) := FreezeInput.atPos pos c
  let start := tapesCfg [] ![[], first, [], second] origins origins out
  let middle := tapesCfg [] ![delimit first, first, [], second] origins origins out
  let ends := Function.update origins 3 (origins 3 - (delimit first).length)
  have hwords (x : List Bool) :
      onInput (viewCfg e (tapesCfg [] ![x, first, [], second] origins origins out)) =
        (wordsCfgAt input pos (none : Option Unit) ![x, first, []] out).shift (origins ∘ e) :=
    Cfg.ext rfl rfl (funext fun i => funext fun _ => by fin_cases i <;> rfl)
      (funext fun i => (zero_add (origins (e i))).symm) rfl
  have hframe' := (show RunsBetween frameWorkWord (onInput (viewCfg e start))
      (onInput (viewCfg e middle)) (6 * first.length + 15) (6 * first.length + 20) by
    simp only [start, middle, hwords]
    exact runsBetween_frameWorkWord pos first (origins ∘ e) out).extendTapes e (c := onInput start)
  have hmid : embed e (viewCfg e middle) start.workTapes start.workTapePos = middle := by
    rw [viewCfg_tapesCfg]
    exact embed_tapesCfg e (fun _ => ⟨rfl, rfl, rfl⟩) fun j hj => by
      fin_cases j
      · exact (hj ⟨0, rfl⟩).elim
      · exact (hj ⟨1, rfl⟩).elim
      · exact (hj ⟨2, rfl⟩).elim
      · exact ⟨rfl, rfl, rfl⟩
  change RunsBetween (frameWorkWord.extendTapes e) (onInput start)
    (onInput (embed e (viewCfg e middle) start.workTapes start.workTapePos)) _ _ at hframe'
  rw [hmid] at hframe'
  let pairEnds := ![origins 0, origins 3 - (delimit first).length]
  let joined := tapesCfg [] ![[], delimit first ++ second] pairEnds pairEnds out
  have hview : viewCfg pairWorkTapes middle =
      tapesCfg [] ![delimit first, second] ![origins 0, origins 3] ![origins 0, origins 3] out :=
    Cfg.ext rfl rfl (funext fun i => funext fun _ => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl) rfl
  have hjoin' := (show RunsBetween (prependWorkWord Bool) (onInput (viewCfg pairWorkTapes middle))
      (onInput joined) _ _ by
    simpa only [hview] using
      runsBetween_prependWorkWord (delimit first) second (origins 0) (origins 3) pos out
    ).extendTapes pairWorkTapes (c := onInput middle)
  have hfinal : embed pairWorkTapes joined middle.workTapes middle.workTapePos =
      tapesCfg [] ![[], first, [], delimit first ++ second] ends ends out :=
    embed_tapesCfg (ws := ![delimit first, first, [], second]) (o := origins) (h := origins)
      pairWorkTapes (fun j => by fin_cases j <;> simp [pairWorkTapes, pairEnds, ends])
      fun j hj => by
        fin_cases j
        · exact (hj ⟨0, rfl⟩).elim
        · simp [ends]
        · simp [ends]
        · exact (hj ⟨1, rfl⟩).elim
  change RunsBetween ((prependWorkWord Bool).extendTapes pairWorkTapes) (onInput middle)
    (onInput (embed pairWorkTapes joined middle.workTapes middle.workTapePos)) _ _ at hjoin'
  rw [hfinal] at hjoin'
  exact RunsBetween.of_runFrom (hframe'.seq hjoin').1

end Turing.MultiTapeTM

namespace Turing.CountingAuxPDA

open MultiTapeTM

variable {k m : ℕ} {Symbol StackSym : Type}

/-- Rewind the selected work word while leaving the auxiliary stack in place. -/
noncomputable def rewindAuxWorkWord (tape : Fin k) :
    CountingAuxPDA k Symbol StackSym RewindWorkState :=
  ofMultiTapeCTM (MultiTapeCTM.ofDeterministic ((rewindWork Symbol).extendTapes (tapeEmb tape)))

/-- The word rewind is deterministic at the level of transition occurrences. -/
theorem rewindAuxWorkWord_actions_length_le_one {input : List Symbol} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Symbol StackSym RewindWorkState input) :
    ((rewindAuxWorkWord tape).actions cfg).length ≤ 1 :=
  ofDeterministic_actions_length_le_one _ cfg

/-- The selected word head returns to zero. All tape contents, the physical input cursor,
the output, and the stack are preserved. -/
theorem rewindAuxWorkWord_runBranch {State : Type} {input : List Symbol} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) (word : List Symbol) (p : ℕ)
    (hword : cfg.tapes.workTapes tape = tapeOfList word)
    (hpos : cfg.tapes.workTapePos tape = p) (hp : p ≤ word.length) :
    let phase := rewindAuxWorkWord (Symbol := Symbol) (StackSym := StackSym) tape
    let finish : AuxPDA.Cfg k Symbol StackSym RewindWorkState input :=
      ⟨{ cfg.tapes.withState none with
        workTapePos := Function.update cfg.tapes.workTapePos tape 0 }, cfg.stack⟩
    ∃! trace, trace.length ≤ p + 2 ∧
      phase.runBranch (Sequential.start phase cfg) trace = some finish := by
  let tm := (rewindWork Symbol).extendTapes (tapeEmb tape)
  have hrun : tm.runFrom (cfg.tapes.withState (some tm.q₀)) (p + 2) =
      { cfg.tapes.withState none with
        workTapePos := Function.update cfg.tapes.workTapePos tape 0 } := by
    rw [runFrom_tapeEmb, show oneTapeCfg tape (cfg.tapes.withState (some tm.q₀)) =
      ⟨some (rewindWork Symbol).q₀, cfg.tapes.inputPos, fun _ => tapeOfList word,
        fun _ => (p : ℤ), cfg.tapes.output⟩ from
      Cfg.ext rfl rfl (funext fun _ => hword) (funext fun _ => hpos) rfl,
      runFrom_rewindWork_none _ _ _ rfl hp, embed_tapeEmb]
    simp [Cfg.withState, ← hword]
  exact existsUnique_runBranch_ofDeterministic_of_runFrom tm (Sequential.start _ cfg) (p + 2)
    hrun rfl

variable {input : List Bool}

/-- Frame a live register on the selected prefix tape and then run the query on that prefix.
The framing and query share the prefix tape, and the query's other selected tapes start blank.
The live register begins at `origin` with its head on the first cell. The two phases have a
single complete occurrence trace and leave the auxiliary stack unchanged. The work heads
stay within the larger of the query bound and the entry bound plus the framing clock. -/
theorem frameWorkWord_prefixQuery_runBranch {Q : Type}
    (tm : MultiTapeTM k Bool Q) (layout : Fin (k + 1) ↪ Fin m)
    (e : Fin 3 ↪ Fin m) (hshared : e 0 = layout (Fin.last k))
    (hsep : ∀ i : Fin k, layout i.castSucc ∉ Set.range e)
    (word : List Bool) (origin : ℤ) (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (hblank : ∀ i : Fin k, tapes (layout i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin k, heads (layout i.castSucc) = 0) (stack : List StackSym) :
    let before := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, origin, 0]
    let after := (wordsCfgAt input 0 (some ()) ![delimit word, word, []] []).shift ![1, origin, 0]
    let ready := embed e after tapes heads
    let prep := ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (frameWorkWord.extendTapes e))
    let query := prefixQuery tm layout
    let init := InputPrefix.config (delimit word) (tm.initCfg (delimit word ++ input))
    let starting : AuxPDA.Cfg m Bool StackSym _ input :=
      ⟨(embed e before tapes heads).withState (some prep.q₀), stack⟩
    let entry := Sequential.left query starting
    ∀ {indices out},
      query.runBranch ⟨embed layout init ready.workTapes ready.workTapePos, stack⟩ indices =
        some ⟨out, stack⟩ → out.Halted →
      (prep.seq query).HaltsWithin (6 * word.length + 15 + indices.length) entry ∧
        (∃! trace, (prep.seq query).runBranch entry trace =
          some (Sequential.right (⟨out, stack⟩ : AuxPDA.Cfg m Bool StackSym _ input))) ∧
        ∀ {r q : ℕ}, (∀ i, |starting.tapes.workTapePos i| ≤ (r : ℤ)) →
          (∀ choices result,
            query.runBranch ⟨embed layout init ready.workTapes ready.workTapePos, stack⟩
              choices = some result → ∀ i, |result.tapes.workTapePos i| ≤ (q : ℤ)) →
          ∀ choices result, (prep.seq query).runBranch entry choices = some result →
            ∀ i, |result.tapes.workTapePos i| ≤ (max (r + (6 * word.length + 15)) q : ℕ) := by
  intro before after ready prep query init starting entry indices out hrun hhalt
  have hinit : init =
      ⟨some (.run .stored tm.q₀), 0, Fin.lastCases (fun z => tapeOfList (delimit word) (z - 1))
        (fun _ => fun _ => none), Fin.lastCases 1 (fun _ => 0), []⟩ := by
    dsimp only [init]
    rw [initCfg_eq_wordsCfg, InputPrefix.config_wordsCfg _ (delimit_ne_nil word)]
    simp only [tapeOfList_nil, Option.map_some]
  have hf : (frameWorkWord.extendTapes e).runFrom starting.tapes (6 * word.length + 15) =
      ready.withState none :=
    (runFrom_embed frameWorkWord e _ tapes heads _).trans
      (congrArg (embed e · tapes heads) (runsBetween_frameWorkWord (input := input) 0 word
        ![1, origin, 0] []).1)
  have hentry : embed layout init ready.workTapes ready.workTapePos =
      ready.withState (some query.q₀) := by
    rw [embed_eq_of_forall_embed layout init
      (fun i => by
        cases i using Fin.lastCases with
        | last =>
          rw [← hshared, embed_workTapes_embed, hinit]
          simp [after, Cfg.shift, wordsCfgAt]
        | cast i =>
          rw [embed_workTapes_of_notMem_range _ _ _ _ (hsep i), hblank i, hinit]
          simp)
      (fun i => by
        cases i using Fin.lastCases with
        | last =>
          rw [← hshared, embed_workTapePos_embed, hinit]
          simp [after, Cfg.shift, wordsCfgAt]
        | cast i =>
          rw [embed_workTapePos_of_notMem_range _ _ _ _ (hsep i), hhead i, hinit]
          simp)]
    exact Cfg.ext (hinit ▸ congrArg some (prefixQuery_q₀ (StackSym := StackSym) tm layout).symm)
      (hinit ▸ rfl) rfl rfl (hinit ▸ rfl)
  rw [hentry] at hrun
  obtain ⟨trace, ⟨htrace, hprep⟩, _⟩ :=
    existsUnique_runBranch_ofDeterministic_of_runFrom (frameWorkWord.extendTapes e) starting _
      hf rfl
  have hfull := Sequential.runBranch_append prep query hprep rfl hrun
  have hh' {First : Type} :
      (Sequential.right (First := First)
        (⟨out, stack⟩ : AuxPDA.Cfg m Bool StackSym _ input)).Halted :=
    Option.map_eq_none_iff.mpr hhalt
  have hdet := seq_actions_length_le_one (input := input) prep query
    (ofDeterministic_actions_length_le_one _) (prefixQuery_actions_length_le_one tm layout)
  refine ⟨(haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hfull hh').mono
      ((List.length_append ..).trans_le (Nat.add_le_add_right htrace _)),
    ⟨trace ++ indices, hfull, fun _ hr =>
      runBranch_unique_of_actions_length_le_one _ hdet hr hfull hh' hh'⟩,
    fun hstart hqueryBound _ _ hr =>
      Sequential.abs_workTapePos_le_of_deterministic_first prep query
        (ofDeterministic_actions_length_le_one _) hprep rfl htrace hstart
        (fun a o ho => hqueryBound a o (hentry.symm ▸ ho)) hr⟩

/-- Use the packing tapes for the prefix, packed register and framing scratch, in that order. -/
private def pairPrefixTapes (e : Fin 4 ↪ Fin m) : Fin 3 ↪ Fin m :=
  (⟨![0, 3, 2], by decide⟩ : Fin 3 ↪ Fin 4).trans e

/-- Pack two live word registers, frame them on the query's prefix tape, and run the query. -/
noncomputable def packedPrefixQuery {Q : Type} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin m) (e : Fin 4 ↪ Fin m) (StackSym : Type) :=
  (ofMultiTapeCTM (StackSym := StackSym)
    (MultiTapeCTM.ofDeterministic (packWorkPair.extendTapes e))).seq
    ((ofMultiTapeCTM (MultiTapeCTM.ofDeterministic
      (frameWorkWord.extendTapes (pairPrefixTapes e)))).seq (prefixQuery tm layout))

/-- Packing, framing and querying offer at most one transition occurrence at every step. -/
theorem packedPrefixQuery_actions_length_le_one {Q : Type} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin m) (e : Fin 4 ↪ Fin m)
    (cfg : AuxPDA.Cfg m Bool StackSym _ input) :
    ((packedPrefixQuery tm layout e StackSym).actions cfg).length ≤ 1 := by
  unfold packedPrefixQuery
  exact seq_actions_length_le_one _ _
    (ofDeterministic_actions_length_le_one (packWorkPair.extendTapes e))
    (seq_actions_length_le_one _ _
      (ofDeterministic_actions_length_le_one (frameWorkWord.extendTapes (pairPrefixTapes e)))
      (prefixQuery_actions_length_le_one tm layout)) cfg

/-- The tapes at the handoff to a packed query, before the query starts. The prefix
begins at cell one, the joined word is retained, and the untouched tapes keep their contents. -/
def packedPrefixQueryReady (e : Fin 4 ↪ Fin m) (first second : List Bool)
    (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) : Cfg m Bool Unit input :=
  let word := encProd encBits encBits (first, second)
  let origin : ℤ := -((delimit first).length : ℤ)
  let packedData := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], first, [], word] ![1, 0, 0, origin] ![1, 0, 0, origin] [])
  let packed := embed e packedData tapes heads
  embed (pairPrefixTapes e)
    ((wordsCfgAt input 0 (some ()) ![delimit word, word, []] []).shift ![1, origin, 0])
    packed.workTapes packed.workTapePos

private theorem pairPrefixTapes_notMem_range {i : Fin m} (e : Fin 4 ↪ Fin m)
    (hi : i ∉ Set.range e) : i ∉ Set.range (pairPrefixTapes e) :=
  fun ⟨j, hj⟩ => hi ⟨(⟨![0, 3, 2], by decide⟩ : Fin 3 ↪ Fin 4) j, hj⟩

/-- The packer changes only its four selected work tapes. -/
theorem packedPrefixQueryReady_preserves {i : Fin m} (e : Fin 4 ↪ Fin m)
    (first second : List Bool) (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (hi : i ∉ Set.range e) :
    let c := packedPrefixQueryReady (input := input) e first second tapes heads
    c.workTapes i = tapes i ∧ c.workTapePos i = heads i := by
  have hprefix := pairPrefixTapes_notMem_range e hi
  dsimp only [packedPrefixQueryReady]
  rw [embed_workTapes_of_notMem_range _ _ _ _ hprefix,
    embed_workTapePos_of_notMem_range _ _ _ _ hprefix,
    embed_workTapes_of_notMem_range _ _ _ _ hi, embed_workTapePos_of_notMem_range _ _ _ _ hi]
  exact ⟨rfl, rfl⟩

open MultiTapeTM in
/-- The packed register begins just to the left of the original second word, whose letters
start at cell zero. The first word and the blank framing scratch are retained at cell zero. -/
theorem packedPrefixQueryReady_registers (e : Fin 4 ↪ Fin m) (first second : List Bool)
    (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) :
    let c := packedPrefixQueryReady (input := input) e first second tapes heads
    c.workTapes (e 3) =
      (fun z => tapeOfList (delimit first ++ second) (z + (delimit first).length)) ∧
      c.workTapePos (e 3) = -(delimit first).length ∧
      c.workTapes (e 2) = tapeOfList [] ∧ c.workTapePos (e 2) = 0 ∧
      c.workTapes (e 1) = tapeOfList first ∧ c.workTapePos (e 1) = 0 := by
  have hfirst : e 1 ∉ Set.range (pairPrefixTapes e) := by
    rintro ⟨i, hi⟩
    have ht := e.injective (show e ((⟨![0, 3, 2], by decide⟩ : Fin 3 ↪ Fin 4) i) = e 1
      from hi)
    fin_cases i
    · exact (by decide : (0 : Fin 4) ≠ 1) ht
    · exact (by decide : (3 : Fin 4) ≠ 1) ht
    · exact (by decide : (2 : Fin 4) ≠ 1) ht
  dsimp only [packedPrefixQueryReady]
  rw [embed_workTapes_of_notMem_range _ _ _ _ hfirst,
    embed_workTapePos_of_notMem_range _ _ _ _ hfirst, embed_workTapes_embed,
    embed_workTapePos_embed]
  rw [show e 3 = pairPrefixTapes e 1 from rfl, show e 2 = pairPrefixTapes e 2 from rfl,
    embed_workTapes_embed, embed_workTapePos_embed, embed_workTapes_embed, embed_workTapePos_embed]
  refine ⟨funext fun z => ?_, zero_add _, funext fun z => ?_, rfl,
    funext fun z => ?_, rfl⟩
  · change tapeOfList (delimit first ++ second) (z - -(delimit first).length) = _
    rw [sub_neg_eq_add]
  · change tapeOfList [] (z - 0) = tapeOfList [] z
    rw [sub_zero]
  · change tapeOfList first (z - 0) = tapeOfList first z
    rw [sub_zero]

/-- Packing only adds a leftward offset of at most the first frame's length.
Unselected heads still satisfy the background radius. -/
theorem packedPrefixQueryReady_abs_workTapePos_le (e : Fin 4 ↪ Fin m)
    (first second : List Bool) (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    {r : ℕ} (hr : ∀ i, |heads i| ≤ (r : ℤ)) (i : Fin m) :
    |(packedPrefixQueryReady (input := input) e first second tapes heads).workTapePos i| ≤
      (max r (delimit first).length : ℕ) := by
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    obtain ⟨_, h3, _, h2, _, h1⟩ :=
      packedPrefixQueryReady_registers (input := input) e first second tapes heads
    have h0 : (packedPrefixQueryReady (input := input) e first second tapes heads).workTapePos
        (e 0) = 1 := by
      dsimp only [packedPrefixQueryReady]
      rw [show e 0 = pairPrefixTapes e 0 from rfl, embed_workTapePos_embed]
      rfl
    match j with
    | 0 =>
      rw [h0, abs_one, ← Int.natCast_one, Int.ofNat_le]
      exact (Nat.succ_le_of_lt (List.length_pos_of_ne_nil (delimit_ne_nil first))).trans
        (le_max_right _ _)
    | 1 =>
      rw [h1, abs_zero]
      exact Int.natCast_nonneg _
    | 2 =>
      rw [h2, abs_zero]
      exact Int.natCast_nonneg _
    | 3 =>
      rw [h3, abs_neg, abs_of_nonneg (Int.natCast_nonneg _), Int.ofNat_le]
      exact le_max_right _ _
  · rw [(packedPrefixQueryReady_preserves (input := input) e first second tapes heads hi).2]
    exact (hr i).trans (Int.ofNat_le.mpr (le_max_left _ _))

/-- The packed query starts on two raw words on tapes `e 1` and `e 3` at cell zero.
It uses `e 0` as the prefix tape, `e 2` as blank scratch, and leaves the existing stack intact.
The linear preparation cost adds to the query's occurrence clock. -/
theorem packedPrefixQuery_runBranch {Q : Type} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin m) (e : Fin 4 ↪ Fin m)
    (hshared : e 0 = layout (Fin.last k))
    (hsep : ∀ i : Fin k, layout i.castSucc ∉ Set.range e)
    (first second : List Bool) (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (hblank : ∀ i : Fin k, tapes (layout i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin k, heads (layout i.castSucc) = 0) (stack : List StackSym) :
    let word := encProd encBits encBits (first, second)
    let startData := FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], first, [], second] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
    let ready := packedPrefixQueryReady (input := input) e first second tapes heads
    let pre := delimit word
    let init := InputPrefix.config pre (tm.initCfg (pre ++ input))
    let query := prefixQuery tm layout
    let machine := packedPrefixQuery tm layout e StackSym
    let cfg := ⟨(embed e startData tapes heads).withState (some machine.q₀), stack⟩
    let packSteps := 6 * first.length + 15 + ((delimit first).length + 1 +
      ((delimit first).length + 2))
    ∀ {indices out},
      query.runBranch ⟨embed layout init ready.workTapes ready.workTapePos, stack⟩ indices =
        some ⟨out, stack⟩ → out.Halted →
      machine.HaltsWithin (packSteps + (6 * word.length + 15 + indices.length)) cfg ∧
        (∃! trace, ∃ final, machine.runBranch cfg trace = some final ∧ final.Halted ∧
          final.tapes.workTapes = out.workTapes ∧ final.tapes.workTapePos = out.workTapePos ∧
          final.stack = stack ∧ final.tapes.inputPos = out.inputPos ∧
          final.tapes.output = out.output) ∧
        ∀ {r q : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (r : ℤ)) →
          (∀ choices result,
            query.runBranch ⟨embed layout init ready.workTapes ready.workTapePos, stack⟩
              choices = some result → ∀ i, |result.tapes.workTapePos i| ≤ (q : ℤ)) →
          ∀ choices result, machine.runBranch cfg choices = some result →
            ∀ i, |result.tapes.workTapePos i| ≤
              (max (r + packSteps + (6 * word.length + 15)) q : ℕ) := by
  intro word startData ready pre init query machine cfg packSteps indices out hquery hhalt
  let origin : ℤ := -((delimit first).length : ℤ)
  let packed := embed e (FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], first, [], word] ![1, 0, 0, origin] ![1, 0, 0, origin] [])) tapes heads
  let entry := embed e startData tapes heads
  let packTM := packWorkPair.extendTapes e
  let pack := ofMultiTapeCTM (StackSym := StackSym) (MultiTapeCTM.ofDeterministic packTM)
  let fr := pairPrefixTapes e
  let framing := ofMultiTapeCTM (StackSym := StackSym)
    (MultiTapeCTM.ofDeterministic (frameWorkWord.extendTapes fr))
  have hup : Function.update (![1, 0, 0, 0] : Fin 4 → ℤ) 3
      ((![1, 0, 0, 0] : Fin 4 → ℤ) 3 - (delimit first).length) = ![1, 0, 0, origin] :=
    funext fun i => by fin_cases i <;> simp [origin]
  have hrun : packTM.runFrom (entry.withState (some packTM.q₀)) packSteps = packed.withState none :=
    (runFrom_embed packWorkPair e (startData.withState (some packWorkPair.q₀)) tapes heads
      packSteps).trans (congrArg (embed e · tapes heads) (by simpa only [hup] using
        (runsBetween_packWorkPair (input := input) 0 first second ![1, 0, 0, 0] []).1))
  obtain ⟨preTrace, ⟨hpreLen, hpre⟩, _⟩ := existsUnique_runBranch_ofDeterministic_of_runFrom
    packTM ⟨entry.withState (some packTM.q₀), stack⟩ packSteps hrun rfl
  let raw := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, origin, 0]
  let frCfg := embed fr raw packed.workTapes packed.workTapePos
  have hp : frCfg = packed.withState (some ()) := embed_eq_of_forall_embed fr raw
    (fun i => by fin_cases i <;> rw [show fr _ = e _ from rfl, embed_workTapes_embed] <;> rfl)
    (fun i => by fin_cases i <;> rw [show fr _ = e _ from rfl, embed_workTapePos_embed] <;>
      first | rfl | exact (zero_add origin).symm)
  obtain ⟨hframeClock, ⟨tail, htail, _⟩, hframeBound⟩ := frameWorkWord_prefixQuery_runBranch
    tm layout fr hshared (fun i => pairPrefixTapes_notMem_range e (hsep i)) word origin
    packed.workTapes packed.workTapePos
    (fun i => (embed_workTapes_of_notMem_range e _ tapes heads (hsep i)).trans (hblank i))
    (fun i => (embed_workTapePos_of_notMem_range e _ tapes heads (hsep i)).trans (hhead i))
    stack hquery hhalt
  have hstart : Sequential.left query ⟨frCfg.withState (some framing.q₀), stack⟩ =
      Sequential.start (framing.seq query) ⟨packed, stack⟩ := by
    simp only [hp, Sequential.start, Sequential.left, Cfg.withState, Cfg.mapState, seq_q₀,
      Option.elim_some]
  have hstop {A B : Type} : (Sequential.right (First := A) (Sequential.right (First := B)
      (⟨out, stack⟩ : AuxPDA.Cfg m Bool StackSym _ input))).Halted :=
    Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr hhalt)
  have hentry : Sequential.left (framing.seq query) ⟨entry.withState (some packTM.q₀), stack⟩ =
      cfg := by
    simp only [cfg, entry, machine, packedPrefixQuery, seq_q₀, Sequential.left, Cfg.withState,
      Cfg.mapState, Option.elim_some, packTM, ofMultiTapeCTM, MultiTapeCTM.ofDeterministic]
  have hseq : machine.runBranch cfg (preTrace ++ tail) = some (Sequential.right (Sequential.right
      (⟨out, stack⟩ : AuxPDA.Cfg m Bool StackSym _ input))) := hentry ▸ Sequential.runBranch_append
    pack (framing.seq query) hpre rfl
    (hstart ▸ (htail : (framing.seq query).runBranch (Sequential.left query _) tail = _))
  have hdet := @packedPrefixQuery_actions_length_le_one _ _ StackSym input _ tm layout e
  exact ⟨(haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hseq hstop).mono
      ((List.length_append ..).trans_le (Nat.add_le_add hpreLen (hframeClock.length_le htail))),
    ⟨preTrace ++ tail, ⟨_, hseq, hstop, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ ⟨_, hr, ht, _⟩ => runBranch_unique_of_actions_length_le_one _ hdet hr hseq ht hstop⟩,
    fun hstarts hqueryBound _ _ hr i =>
      (Sequential.abs_workTapePos_le_of_deterministic_first pack (framing.seq query)
        (ofDeterministic_actions_length_le_one packTM) hpre rfl hpreLen hstarts
        (fun js o ho => hframeBound (fun j => Eq.mp (congrArg (fun c => |c.workTapePos j| ≤ _)
          hp.symm) (abs_workTapePos_le_of_length_le hpre hstarts hpreLen j)) hqueryBound js o
          (hstart.symm ▸ ho))
        (hentry.symm ▸ (hr : (pack.seq (framing.seq query)).runBranch cfg _ = _)) i).trans
        (Int.ofNat_le.mpr (max_le ((Nat.le_add_right _ _).trans (le_max_left _ _)) le_rfl))⟩

end Turing.CountingAuxPDA
