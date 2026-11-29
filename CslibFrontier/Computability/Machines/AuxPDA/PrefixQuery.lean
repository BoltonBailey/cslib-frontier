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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordMoves
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.HaltingTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FrameMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelOnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import Mathlib.Data.Nat.Log

/-!
# Deterministic queries on stored registers and read-only input

A query runs a deterministic machine on an input split between a stored prefix and the
physical input. The counting auxiliary pushdown automaton preserves its stack throughout
the query. `exists_prefixQuery_of_inSpace` gives a polynomial clock and a logarithmic
visited-cell bound starting with the prefix prepared. The answer is buffered on a rewound
work tape. Framing the register has its own linear clock and visited-cell bound. The
composed framing and query theorem certifies the clock and unique occurrence trace.
Two raw work words can be packed and framed as a live pair before the same query runs.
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
  let body := InputPrefix.machine tm
  let start := InputPrefix.config pre cfg
  let final := InputPrefix.config pre (tm.runFrom cfg t)
  let embedded := body.extendTapes layout
  have hr : embedded.runFrom (embed layout start tapes heads) (2 * t) =
      embed layout final tapes heads := by
    dsimp only [embedded]
    rw [← embedHom_apply body, runFrom_map, embedHom_apply,
      show body.runFrom start (2 * t) = final from InputPrefix.runFrom_config tm pre cfg t]
  have hhalt : (embedded.runFrom (embed layout start tapes heads) (2 * t)).Halted := by
    rw [hr]
    exact (InputPrefix.config_halted_iff pre _).mpr ht
  refine ⟨?_, ?_⟩
  · exact (ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic embedded)
      (2 * t) (embed layout start tapes heads) stack).mpr
      ((MultiTapeCTM.haltsWithin_ofDeterministic_iff embedded _ _).mpr hhalt)
  · simpa only [hr, prefixQuery, embedded, body, start, final] using
      (CountingAuxPDA.existsUnique_runBranch_ofDeterministic embedded
        (⟨embed layout start tapes heads, stack⟩ : AuxPDA.Cfg m Symbol StackSym _ input) _ hhalt)

open MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- A workspace certificate for a query on registers and read-only input gives a reusable
native query routine on the live register values. The selected machine clears its scratch
tapes and returns both input heads to their entry positions, leaving only the buffered answer.
The clock is polynomial in the physical input length and the visited work cells are logarithmic. -/
theorem exists_prefixQuery_of_inSpace {ρ α β : Type}
    {encR : ρ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : ρ × α → β} {S : ρ × α → ℕ} (live : ρ × α → Prop) (s : ℕ)
    (h : ComputableInSpace f (encPair encR encA) encB S)
    (hctx : CoversContext encR encA S)
    (hbudget : ∀ p, live p → S p ≤ s * (Nat.log2 (encA p.2).length + 1)) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (k + 1) Bool Q) (C d W : ℕ),
      ∀ p, live p →
        let input := encA p.2
        let pre := frame (encR p.1)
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
  let _ : Finite Q := hQ
  obtain ⟨b, hb⟩ := hctx
  let B := b * (s + 1)
  let V := c * (s + 1)
  let A := 2 * B + 2
  obtain ⟨d, hd⟩ := raw.toMultiTapeNTM.exists_runsInTime_polynomial_of_runsInSpace_log V
  let tm := (tidy false true raw).outputToWord
  let D := (2 * (A + 1)) ^ d
  let W := 4 * V + 2 * j * (3 * V + 2 * j + 3) + 2 * j + 2 * B + 7
  refine ⟨j + j, _, inferInstance, tm, 2 * (4 * D + 4 * V + 2 * j + 6), d + 1, W,
    ?_⟩
  intro p hp
  let w := encA p.2
  let pre := frame (encR p.1)
  let L := Nat.log2 w.length + 1
  let v := c * (S p + 1)
  let m := (pre ++ w).length
  have hS : S p + 1 ≤ (s + 1) * L := by
    rw [Nat.add_mul, Nat.one_mul]
    have := hbudget p hp
    dsimp only [L, w] at *
    omega
  have hv : v ≤ V * L := by
    simpa only [v, V, Nat.mul_assoc] using Nat.mul_le_mul_left c hS
  have hR : (encR p.1).length ≤ B * L := by
    have hp' := hb p
    change (encR p.1).length + Nat.log2 w.length ≤ b * (S p + 1) at hp'
    exact (Nat.le_add_right _ _).trans (hp'.trans (by
      simpa only [B, Nat.mul_assoc] using Nat.mul_le_mul_left b hS))
  have hpre : pre.length ≤ 2 * (B * L) + 1 := by
    rw [length_frame]
    omega
  have hL : L ≤ w.length + 1 := Nat.succ_le_succ (Nat.log2_le_self _)
  have hpacked : m + 1 ≤ (A + 1) * (w.length + 1) := by
    have hprefix := Nat.mul_le_mul_left (2 * B) hL
    simp only [m, List.length_append, A, Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at *
    omega
  have hlarge : w.length ≤ m := by simp [m]
  have hlog : L ≤ Nat.log2 m + 1 := by
    dsimp only [L]
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.succ_le_succ (Nat.log_mono_right hlarge)
  have hrun : raw.ComputesInTimeAndSpace (pre ++ w) (encB (f p)) (time p) v := by
    simpa only [encPair_apply] using hr p
  have hclock : raw.RunsInTime (pre ++ w) (polyClock d m) :=
    hd (hrun.2.2.mono (hv.trans (Nat.mul_le_mul_left _ hlog))) hrun.2.1
  have hclean := (ComputesInTimeAndSpace.computesTidily_tidy (by decide : false ≠ true)
    (⟨hrun.1, hclock, hrun.2.2⟩ :
      raw.ComputesInTimeAndSpace (pre ++ w) (encB (f p)) (polyClock d m) v)).outputToWord
  obtain ⟨_, _, ⟨rfl, rfl⟩, path, hhead, hlast, htime, hspace⟩ :=
    (transformsTapes_iff_nil_output.mp hclean) (pre ++ w) (fun _ => []) ⟨rfl, rfl⟩
  let t := path.time
  let start := tm.initCfg (pre ++ w)
  have hstart : path.head = start := hhead.trans (initCfg_eq_wordsCfg (tm := tm) _).symm
  have hend : tm.runFrom start t = wordsCfg (pre ++ w) none
      (Function.update (fun _ => []) (Fin.last (j + j)) (encB (f p))) [] := by
    rw [← hstart]
    exact (runPath_last_eq_runFrom path).symm.trans hlast
  have hcells : (MultiTapeNTM.RunPath.ofDeterministic tm start t).space ≤
      2 * v + 2 * j * (3 * v + 2 * j + 3) + 2 * (encB (f p)).length + (j + j) + 4 := by
    rw [← hstart]
    change (MultiTapeNTM.RunPath.ofDeterministic
      (tidy false true raw).outputToWord path.head path.time).space ≤ _
    rw [← path.eq_ofDeterministic]
    exact hspace
  refine ⟨t, ?_, ?_⟩
  · have hc : polyClock d m ≤ 2 * (D * (w.length + 1) ^ d) := by
      dsimp only [polyClock, D]
      rw [← Nat.mul_pow, Nat.mul_assoc 2]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hpacked) _)
    let E := (w.length + 1) ^ (d + 1)
    have hpow : (w.length + 1) ^ d ≤ E := by
      dsimp only [E]
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hlin : w.length + 1 ≤ E := by
      dsimp only [E]
      rw [pow_succ]
      exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _)
    have hC := hc.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left D hpow))
    have hV := hv.trans (Nat.mul_le_mul_left V (hL.trans hlin))
    have hout := (hresult p).trans hV
    have hJ : 2 * j + 6 ≤ (2 * j + 6) * E :=
      Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)
    change 2 * t ≤ 2 * (4 * D + 4 * V + 2 * j + 6) * E
    calc
      2 * t ≤ 2 * (4 * (D * E) + 4 * (V * E) + (2 * j + 6) * E) := by
        change t ≤ 2 * polyClock d m + 3 * v + 2 * j + 4 + (encB (f p)).length + 2 at htime
        omega
      _ = _ := by ring
  · intro mt layout tapes heads
    refine ⟨?_, ?_⟩
    · let body := InputPrefix.machine tm
      let simPath := MultiTapeNTM.RunPath.ofDeterministic body
        (InputPrefix.config pre start) (2 * t)
      have hembed := space_map_embedHom_le body layout tapes heads simPath
      rw [MultiTapeNTM.RunPath.map_ofDeterministic, embedHom_apply] at hembed
      refine hembed.trans (Nat.add_le_add_right ?_ (mt - (j + j + 1 + 1)))
      have htotal : simPath.space ≤
          (MultiTapeNTM.RunPath.ofDeterministic tm start t).space + (pre.length + 2) :=
        InputPrefix.space_runPath_le tm pre start t
      have hout := (hresult p).trans hv
      have hV := Nat.mul_le_mul_left 3 hv
      have hJ : 2 * j + 3 ≤ (2 * j + 3) * L :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hB := Nat.mul_le_mul_left (2 * j)
        (show 3 * v + (2 * j + 3) ≤ (3 * V + (2 * j + 3)) * L by
          rw [Nat.add_mul, Nat.mul_assoc]
          exact Nat.add_le_add hV hJ)
      have hc : 2 * j + 7 ≤ (2 * j + 7) * L := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      change simPath.space ≤ W * L
      calc
        _ ≤ 4 * (V * L) + 2 * j * ((3 * V + 2 * j + 3) * L) +
            2 * (B * L) + (2 * j + 7) * L := by
          have hB' : 2 * j * (3 * v + 2 * j + 3) ≤ 2 * j * ((3 * V + 2 * j + 3) * L) := by
            simpa only [Nat.add_assoc] using hB
          omega
        _ = _ := by dsimp only [W]; ring
    · intro StackSym stack
      have hhalt : (tm.runFrom start t).Halted := by rw [hend]; rfl
      simpa only [hend, start] using
        prefixQuery_runBranch tm pre start layout tapes heads stack hhalt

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
      ((wordsCfgAt input pos (some ()) ![frame word, word, []] out).shift origins)
      (6 * word.length + 15) (6 * word.length + 20) := by
  have htidy := Encodings.frameT.computesTidily word
  rw [show Encodings.frameT.q₀ = () from rfl, Encodings.frameT_run] at htidy
  have h := (htidy.onWords true).freezeInput
  have hws : ![[], word, []] =
      Function.update (fun _ : Fin 3 => ([] : List Bool)) 1 word := by
    funext i
    fin_cases i <;> simp [Function.update]
  obtain ⟨pos', ws', emitted, hrun, ⟨rfl, hwords, rfl⟩, hspace⟩ :=
    h input pos ![[], word, []] out hws
  have hout : ws' = ![frame word, word, []] := by
    rw [hwords]
    funext i
    fin_cases i <;> simp [Function.update]
  rw [hout] at hrun
  have htime : 4 * word.length + 8 + (frame word).length + 6 = 6 * word.length + 15 := by
    rw [length_frame]
    omega
  rw [htime] at hrun hspace
  apply RunsBetween.shift
  refine ⟨?_, ?_⟩
  · simpa only [frameWorkWord, wordsCfgAt, Cfg.withState, List.append_nil] using hrun
  · simp only [frameWorkWord, wordsCfgAt, Cfg.withState]
    exact hspace.trans (by rw [length_frame]; omega)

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
    let finalOrigins := Function.update origins 3 (origins 3 - (frame first).length)
    let finish := FreezeInput.atPos pos
      (tapesCfg [] ![[], first, [], encPair encBits encBits (first, second)] finalOrigins
        finalOrigins out)
    let steps := 6 * first.length + 15 + ((frame first).length + 1 + ((frame first).length + 2))
    RunsBetween packWorkPair start finish steps (4 * (steps + 1)) := by
  let e : Fin 3 ↪ Fin 4 := Fin.castSuccEmb
  let onInput {n : ℕ} (c : Cfg n Bool Unit []) := FreezeInput.atPos pos c
  let start := tapesCfg [] ![[], first, [], second] origins origins out
  let middle := tapesCfg [] ![frame first, first, [], second] origins origins out
  let ends := Function.update origins 3 (origins 3 - (frame first).length)
  let final := tapesCfg [] ![[], first, [], frame first ++ second] ends ends out
  have hwords (x : List Bool) :
      onInput (viewCfg e (tapesCfg [] ![x, first, [], second] origins origins out)) =
        (wordsCfgAt input pos (none : Option Unit) ![x, first, []] out).shift (origins ∘ e) := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext i z
      fin_cases i <;> rfl
    · funext i
      exact (zero_add (origins (e i))).symm
  have hframe : RunsBetween frameWorkWord (onInput (viewCfg e start)) (onInput (viewCfg e middle))
      (6 * first.length + 15) (6 * first.length + 20) := by
    change RunsBetween frameWorkWord
      (onInput (viewCfg e (tapesCfg [] ![[], first, [], second] origins origins out)))
      (onInput (viewCfg e (tapesCfg [] ![frame first, first, [], second] origins origins out))) _ _
    simp only [hwords]
    exact runsBetween_frameWorkWord pos first (origins ∘ e) out
  have hframe' := hframe.extendTapes e (c := onInput start)
  have hmid : embed e (viewCfg e middle) start.workTapes start.workTapePos = middle := by
    dsimp only [middle, start]
    rw [viewCfg_tapesCfg]
    apply embed_tapesCfg e
    · exact fun _ => ⟨rfl, rfl, rfl⟩
    · intro j hj
      fin_cases j
      · exact (hj ⟨0, rfl⟩).elim
      · exact (hj ⟨1, rfl⟩).elim
      · exact (hj ⟨2, rfl⟩).elim
      · exact ⟨rfl, rfl, rfl⟩
  change RunsBetween (frameWorkWord.extendTapes e) (onInput start)
    (onInput (embed e (viewCfg e middle) start.workTapes start.workTapePos)) _ _ at hframe'
  rw [hmid] at hframe'
  let pairOrigins := ![origins 0, origins 3]
  let pairEnds := ![origins 0, origins 3 - (frame first).length]
  let separated := tapesCfg [] ![frame first, second] pairOrigins pairOrigins out
  let joined := tapesCfg [] ![[], frame first ++ second] pairEnds pairEnds out
  have hjoin := runsBetween_prependWorkWord (frame first) second (origins 0) (origins 3) pos out
  have hview : viewCfg pairWorkTapes middle = separated := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext i z
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
  change RunsBetween (prependWorkWord Bool) (onInput separated) (onInput joined) _ _ at hjoin
  rw [← hview] at hjoin
  have hjoin' := hjoin.extendTapes pairWorkTapes (c := onInput middle)
  have hfinal : embed pairWorkTapes joined middle.workTapes middle.workTapePos = final := by
    apply embed_tapesCfg (ws := ![frame first, first, [], second]) (o := origins) (h := origins)
    · intro j
      fin_cases j <;> simp [pairWorkTapes, pairEnds, ends]
    · intro j hj
      fin_cases j
      · exact (hj ⟨0, rfl⟩).elim
      · simp [ends]
      · simp [ends]
      · exact (hj ⟨1, rfl⟩).elim
  change RunsBetween ((prependWorkWord Bool).extendTapes pairWorkTapes) (onInput middle)
    (onInput (embed pairWorkTapes joined middle.workTapes middle.workTapePos)) _ _ at hjoin'
  rw [hfinal] at hjoin'
  have h := hframe'.seq hjoin'
  dsimp only
  exact RunsBetween.of_runFrom h.1

end Turing.MultiTapeTM

namespace Turing.CountingAuxPDA

open MultiTapeTM

variable {k m : ℕ} {StackSym : Type} {input : List Bool}

/-- Frame a live register on the selected prefix tape and then run the query on that prefix.
The framing and query share the prefix tape, and the query's other selected tapes start blank.
The live register begins at `origin` with its head on the first cell. The two phases have a
single complete occurrence trace and leave the auxiliary stack unchanged. -/
theorem frameWorkWord_prefixQuery_runBranch {Q : Type}
    (tm : MultiTapeTM k Bool Q) (layout : Fin (k + 1) ↪ Fin m)
    (e : Fin 3 ↪ Fin m) (hshared : e 0 = layout (Fin.last k))
    (hsep : ∀ i : Fin k, layout i.castSucc ∉ Set.range e)
    (word : List Bool) (origin : ℤ) (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ)
    (hblank : ∀ i : Fin k, tapes (layout i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin k, heads (layout i.castSucc) = 0) (stack : List StackSym) :
    let before := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, origin, 0]
    let after := (wordsCfgAt input 0 (some ()) ![frame word, word, []] []).shift ![1, origin, 0]
    let ready := embed e after tapes heads
    let prep := ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (frameWorkWord.extendTapes e))
    let query := prefixQuery tm layout
    let init := InputPrefix.config (frame word) (tm.initCfg (frame word ++ input))
    let entry := Sequential.left query
      ⟨(embed e before tapes heads).withState (some prep.q₀), stack⟩
    ∀ {indices out},
      query.runBranch ⟨embed layout init ready.workTapes ready.workTapePos, stack⟩ indices =
        some ⟨out, stack⟩ → out.Halted →
      (prep.seq query).HaltsWithin (6 * word.length + 15 + indices.length) entry ∧
        ∃! trace, (prep.seq query).runBranch entry trace =
          some (Sequential.right (⟨out, stack⟩ : AuxPDA.Cfg m Bool StackSym _ input)) := by
  let before := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, origin, 0]
  let after := (wordsCfgAt input 0 (some ()) ![frame word, word, []] []).shift ![1, origin, 0]
  let laden := embed e before tapes heads
  let ready := embed e after tapes heads
  let frameTM := frameWorkWord.extendTapes e
  let prep := ofMultiTapeCTM (StackSym := StackSym) (MultiTapeCTM.ofDeterministic frameTM)
  let query := prefixQuery (StackSym := StackSym) tm layout
  let init := InputPrefix.config (frame word) (tm.initCfg (frame word ++ input))
  have hinit : init =
      ⟨some (.run .stored tm.q₀), 0, Fin.lastCases (fun z => tapeOfList (frame word) (z - 1))
        (fun _ => fun _ => none), Fin.lastCases 1 (fun _ => 0), []⟩ := by
    dsimp only [init]
    rw [initCfg_eq_wordsCfg, InputPrefix.config_wordsCfg _ (frame_ne_nil word)]
    simp only [tapeOfList_nil, Option.map_some]
  have hview : viewCfg e laden = before := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl
    · exact embed_workTapes_embed e before tapes heads i
    · exact embed_workTapePos_embed e before tapes heads i
  have hf : RunsBetween frameTM laden ready (6 * word.length + 15)
      (6 * word.length + 20 + (m - 3)) := by
    have h : RunsBetween frameWorkWord before after (6 * word.length + 15)
        (6 * word.length + 20) := runsBetween_frameWorkWord 0 word ![1, origin, 0] []
    rw [← hview] at h
    have hr : embed e after laden.workTapes laden.workTapePos = ready := by
      refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl <;>
        simp only [laden, ready, embed] <;> cases partialInv e i <;> rfl
    rw [← hr]
    exact h.extendTapes e
  have ht : ∀ i, ready.workTapes (layout i) = init.workTapes i := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [← hshared, embed_workTapes_embed, hinit]
      simp [after, Cfg.shift, wordsCfgAt]
    | cast i =>
      rw [embed_workTapes_of_notMem_range _ _ _ _ (hsep i), hblank i, hinit]
      simp
  have hp : ∀ i, ready.workTapePos (layout i) = init.workTapePos i := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [← hshared, embed_workTapePos_embed, hinit]
      simp [after, Cfg.shift, wordsCfgAt]
    | cast i =>
      rw [embed_workTapePos_of_notMem_range _ _ _ _ (hsep i), hhead i, hinit]
      simp
  have hentry : embed layout init ready.workTapes ready.workTapePos =
      ready.withState (some query.q₀) := by
    rw [embed_eq_of_forall_embed layout init ht hp]
    refine Cfg.ext ?_ ?_ rfl rfl ?_
    · rw [hinit]
      exact congrArg some (prefixQuery_q₀ (StackSym := StackSym) tm layout).symm
    · change init.inputPos = 0
      rw [hinit]
    · change init.output = []
      rw [hinit]
  dsimp only
  intro indices out hrun hhalt
  change query.runBranch ⟨embed layout init ready.workTapes ready.workTapePos, stack⟩ indices =
    some ⟨out, stack⟩ at hrun
  rw [hentry] at hrun
  have hh : (frameTM.runFrom (laden.withState (some frameTM.q₀))
      (6 * word.length + 15)).Halted := by rw [hf.1]; rfl
  obtain ⟨trace, ⟨htrace, hprep⟩, _⟩ := existsUnique_runBranch_ofDeterministic frameTM
    (⟨laden.withState (some frameTM.q₀), stack⟩ : AuxPDA.Cfg m Bool StackSym _ input) _ hh
  rw [hf.1] at hprep
  have hfull := Sequential.runBranch_append prep query hprep rfl hrun
  have hh' {First : Type} :
      (Sequential.right (First := First)
        (⟨out, stack⟩ : AuxPDA.Cfg m Bool StackSym _ input)).Halted :=
    Option.map_eq_none_iff.mpr hhalt
  have hdet (cfg : AuxPDA.Cfg m Bool StackSym _ input) :
      ((prep.seq query).actions cfg).length ≤ 1 :=
    seq_actions_length_le_one prep query (ofDeterministic_actions_length_le_one frameTM)
      (prefixQuery_actions_length_le_one tm layout) cfg
  have hclock := haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hfull hh'
  refine ⟨hclock.mono ?_, trace ++ indices, hfull, ?_⟩
  · simp only [List.length_append]
    omega
  · exact fun other hr => runBranch_unique_of_actions_length_le_one _ hdet hr hfull hh' hh'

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
  let word := encPair encBits encBits (first, second)
  let origin : ℤ := -((frame first).length : ℤ)
  let packedData := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], first, [], word] ![1, 0, 0, origin] ![1, 0, 0, origin] [])
  let packed := embed e packedData tapes heads
  embed (pairPrefixTapes e)
    ((wordsCfgAt input 0 (some ()) ![frame word, word, []] []).shift ![1, origin, 0])
    packed.workTapes packed.workTapePos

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
    let word := encPair encBits encBits (first, second)
    let startData := FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], first, [], second] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
    let ready := packedPrefixQueryReady (input := input) e first second tapes heads
    let pre := frame word
    let init := InputPrefix.config pre (tm.initCfg (pre ++ input))
    let query := prefixQuery tm layout
    let machine := packedPrefixQuery tm layout e StackSym
    let cfg := ⟨(embed e startData tapes heads).withState (some machine.q₀), stack⟩
    let packSteps := 6 * first.length + 15 + ((frame first).length + 1 + ((frame first).length + 2))
    ∀ {indices out},
      query.runBranch ⟨embed layout init ready.workTapes ready.workTapePos, stack⟩ indices =
        some ⟨out, stack⟩ → out.Halted →
      machine.HaltsWithin (packSteps + (6 * word.length + 15 + indices.length)) cfg ∧
        ∃! trace, ∃ final, machine.runBranch cfg trace = some final ∧ final.Halted ∧
          final.tapes.workTapes = out.workTapes ∧ final.tapes.workTapePos = out.workTapePos ∧
          final.stack = stack := by
  dsimp only
  intro indices out hquery hhalt
  let word := encPair encBits encBits (first, second)
  let origin : ℤ := -((frame first).length : ℤ)
  let startData := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], first, [], second] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
  let packedData := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], first, [], word] ![1, 0, 0, origin] ![1, 0, 0, origin] [])
  let entry := embed e startData tapes heads
  let packed := embed e packedData tapes heads
  let packTM := packWorkPair.extendTapes e
  let pack := ofMultiTapeCTM (StackSym := StackSym) (MultiTapeCTM.ofDeterministic packTM)
  let fr := pairPrefixTapes e
  let frameTM := frameWorkWord.extendTapes fr
  let framing := ofMultiTapeCTM (StackSym := StackSym) (MultiTapeCTM.ofDeterministic frameTM)
  let query := prefixQuery (StackSym := StackSym) tm layout
  let packSteps := 6 * first.length + 15 + ((frame first).length + 1 + ((frame first).length + 2))
  have hpack : RunsBetween packWorkPair startData packedData packSteps
      (4 * (packSteps + 1)) := by
    let v : Fin 4 → ℤ := ![1, 0, 0, 0]
    have hp : Function.update v 3 (v 3 - (frame first).length) = ![1, 0, 0, origin] := by
      funext i
      fin_cases i <;> simp [v, origin]
    have h := runsBetween_packWorkPair (input := input) 0 first second v []
    dsimp only at h
    rw [hp] at h
    exact h
  have hview : viewCfg e entry = startData := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl
    · exact embed_workTapes_embed e startData tapes heads i
    · exact embed_workTapePos_embed e startData tapes heads i
  rw [← hview] at hpack
  have hembed : embed e packedData entry.workTapes entry.workTapePos = packed := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;>
      simp only [entry, packed, embed] <;> cases partialInv e i <;> rfl
  have hrun := (hpack.extendTapes e).1
  rw [hembed] at hrun
  have hdone : (packTM.runFrom (entry.withState (some packTM.q₀)) packSteps).Halted := by
    rw [hrun]
    rfl
  obtain ⟨preTrace, ⟨hpreLen, hpre⟩, _⟩ := existsUnique_runBranch_ofDeterministic packTM
    (⟨entry.withState (some packTM.q₀), stack⟩ : AuxPDA.Cfg m Bool StackSym _ input) packSteps hdone
  rw [hrun] at hpre
  have hfr (i : Fin k) : layout i.castSucc ∉ Set.range fr := by
    rintro ⟨j, h⟩
    exact hsep i ⟨(⟨![0, 3, 2], by decide⟩ : Fin 3 ↪ Fin 4) j, h⟩
  have hb (i : Fin k) : packed.workTapes (layout i.castSucc) = fun _ => none :=
    (embed_workTapes_of_notMem_range e packedData tapes heads (hsep i)).trans (hblank i)
  have hh (i : Fin k) : packed.workTapePos (layout i.castSucc) = 0 :=
    (embed_workTapePos_of_notMem_range e packedData tapes heads (hsep i)).trans (hhead i)
  let raw := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, origin, 0]
  have hp : embed fr raw packed.workTapes packed.workTapePos = packed.withState (some ()) := by
    rw [embed_eq_of_forall_embed]
    · rfl
    · intro i
      fin_cases i <;>
        rw [show fr _ = e _ from rfl, embed_workTapes_embed] <;> rfl
    · intro i
      fin_cases i <;>
        rw [show fr _ = e _ from rfl, embed_workTapePos_embed] <;>
        first | rfl | exact (zero_add origin).symm
  obtain ⟨hframeClock, tail, htail, _⟩ := frameWorkWord_prefixQuery_runBranch
    tm layout fr hshared hfr word origin packed.workTapes packed.workTapePos
    hb hh stack hquery hhalt
  have htailLen := hframeClock.length_le htail
  change (framing.seq query).runBranch
    (Sequential.left query ⟨(embed fr raw packed.workTapes packed.workTapePos).withState
      (some framing.q₀), stack⟩) tail = _ at htail
  rw [hp] at htail
  have hstart :
      Sequential.left query ⟨(packed.withState (some ())).withState (some framing.q₀), stack⟩ =
        Sequential.start (framing.seq query) ⟨packed, stack⟩ := by
    simp only [Sequential.start, Sequential.left, Cfg.withState, Cfg.mapState, seq_q₀,
      Option.elim_some]
  rw [hstart] at htail
  have hseq := Sequential.runBranch_append pack (framing.seq query) hpre rfl htail
  have hstop {A B : Type} : (Sequential.right (First := A) (Sequential.right (First := B)
      (⟨out, stack⟩ : AuxPDA.Cfg m Bool StackSym _ input))).Halted :=
    Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr hhalt)
  have hentry :
      Sequential.left (framing.seq query) ⟨entry.withState (some packTM.q₀), stack⟩ =
        ⟨entry.withState (some (packedPrefixQuery tm layout e StackSym).q₀), stack⟩ := by
    simp only [packedPrefixQuery, seq_q₀, Sequential.left, Cfg.withState, Cfg.mapState,
      Option.elim_some, packTM, ofMultiTapeCTM, MultiTapeCTM.ofDeterministic]
  change (packedPrefixQuery tm layout e StackSym).runBranch
    (Sequential.left (framing.seq query) ⟨entry.withState (some packTM.q₀), stack⟩) _ = _ at hseq
  rw [hentry] at hseq
  have hdet := packedPrefixQuery_actions_length_le_one
    (StackSym := StackSym) (input := input) tm layout e
  have hclock := haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hseq hstop
  refine ⟨hclock.mono ?_, preTrace ++ tail, ⟨_, hseq, hstop, rfl, rfl, rfl⟩, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hpreLen htailLen
  · rintro other ⟨_, hr, ht, _⟩
    exact runBranch_unique_of_actions_length_le_one _ hdet hr hseq ht hstop

end Turing.CountingAuxPDA
