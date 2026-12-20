/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Decision.Program
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Decision.Runtime
import CslibFrontier.Algorithms.WordRAM.ThreeSum.Decision.VisitorForest
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Sequence
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Foundations.Data.Nat.ClogPow

/-!
# Initialized ordinary 3SUM execution, prefix bounds and callee-time transfer

One finite program per fixed magnitude exponent and certified finite Exact Triangle block starts
from signed-encoded `State.init`. The actual frontend supplies compact native arrays, multiplicity
counts and descriptors. Shared preparation computes the prime bitmap, conservative arena and value
envelope before the forest. Each node's actual packed block enters the certified Convolution host
before its dead packed tail is released and children are pushed. The forest consumes exactly the
finite node preorder, including repeated occurrences, and folds all answers without early exit.

Each call receives the current allocation endpoint as workspace. Its lower-prefix return frame
retains pending heavy arrays and source data despite arbitrary higher scratch writes. Persistent
heavy-buffer capacities and count cells remain allocated while one charged copy releases each
consumed packed/residue/histogram tail for reuse. The old table gap remains reserved; there is no
ordinary packed-pointer publication or later table readback. The finite Chan–He correctness
theorem gives the same distinct-position 3SUM verdict, and the charged ledger is covered by the
`Decision.cost` envelope.

`exec_large` assumes the complete initial register file is physically bounded. The initialized
ordinary endpoint derives this premise from `Data.init` and its actual saved-header prefix; it
adds no hypothesis to that endpoint's magnitude and width contract. Because the actual program
never reads physical width, its completed minimum-width execution identifies all prefixes at every
wider admitted width, giving polynomial words and zero memory above one polynomial envelope.

A concrete certified callee with uniform polynomial-weight saving `δ` supplies the actual native
ordinary host at every admitted input length and width, with eventual charged exponent any
`a > 2-δ/2` for `0 < δ ≤ 1`. The generic transfer imports no particular supplier, solver or
selected-prime implementation; the concrete fast endpoint is supplied in `One9992`.

## Main results

* `exec_large`: actual large-input visitor execution, raw Boolean and exact 3SUM verdict.
* `exec_input`, `runs_input`: actual initialized structured and flat halting execution.
* `not_readsWidth`: the complete ordinary visitor never reads physical width.
* `two_pow_width_le`, `prefix_polynomial`: polynomial words and memory support for every prefix.
* `exists_runs_of_callee_time`: initialized charged execution with the requested exponent.

This native composition and resource bookkeeping are original and reuse the finite reductions.
-/

public section

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision

open Cslib.WordRAM
open Visitor
open Cslib.Algorithms.ThreeSum (HasSolution Convolution)

attribute [local wram_arith] instanceLength largeCost forestCost

/-- Execute the actual visitor after the saved-header prefix at every admitted physical width. -/
theorem exec_large {κ w r : ℕ} (input : List ℤ) (c : Host.Callee r)
    (x : Data (registerCount r))
    (hw : width κ c.widthCoefficient input.length ≤ w) (hx : x.Bounded w)
    (hn : 3 ≤ input.length)
    (hvalues : ∀ z ∈ input, |z| ≤ ((input.length + 2) ^ κ : ℕ))
    (hinit : x.comap (preprocessingRegisters r) = Data.init (input.map Signed.encode))
    (hlen : x.regs (controllerRegisters r inputLength) = input.length)
    (hans : x.regs (controllerRegisters r answer) = 0) :
    ∃ y, ExecWithin w (large κ c.code) x y (Decision.cost κ c input.length - 7) ∧
      y.regs (controllerRegisters r answer) ≤ 1 ∧
      (y.regs (controllerRegisters r answer) = 1 ↔
        HasSolution (fun i : Fin input.length => input[i])) := by
  let n := input.length
  let U := (n + 2) ^ κ
  let l := Frontend.layout κ n
  let m := Cslib.Algorithms.ThreeSum.ChanHe.mPar n (2 * U)
  let F := Cslib.Algorithms.ThreeSum.ChanHe.fuel n
  let S := 13 + (2 + ((m + 1) * (7 * m + 15) + 8)) + 19 +
    (4 * (F + 1) + 5) + (4 * envelopeExponent κ + 8)
  have hppw := (preprocessing_width_le κ c.widthCoefficient n).trans hw
  have hfrontw := (ChanHe.Preprocessing.frontend_width_le κ n).trans hppw
  have hw2 : w - 2 + 2 = w := by wram_omega [(four_le_width κ c.widthCoefficient n).trans hw]
  obtain ⟨p, rs, hp, ho, hbase, hcount, hend, hnd, _, hkeys, hcounts, _, _, hparams, _⟩ :=
    Frontend.exec_input input hfrontw hvalues
  have hcard : rs.length ≤ n := by
    simpa only [List.length_map] using hnd.length_le_of_subset (fun k hk => (hkeys k).mp hk)
  obtain ⟨q, hq, rfl, hframe⟩ := ExecWithin.rename_post (x := x) (Q := fun q => q = p)
    (preprocessing_injective r) ⟨p, by simpa only [hinit] using hp, rfl⟩
  have hqc (i : Fin 16) : q.regs (controllerRegisters r i) = x.regs (controllerRegisters r i) :=
    hframe _ (fun j => (controller_ne_preprocessing i j).symm)
  obtain ⟨b, hb, hi⟩ := initialize_forest (w := w - 2) rs q
    (by simpa only [hw2] using hw) (by simpa only [hw2] using hq.bounded hx)
    ((hqc _).trans hlen) ((hqc _).trans hans) ho hparams hbase hcount hend hcard
  rw [hw2] at hb
  let a := ChanHe.Preprocessing.arena κ n b.mem
  have hresources := arena_resources κ n b.mem
  obtain ⟨s, y, he, hy, _, hout⟩ := forest_exec (w := w - 2) c
    (by simpa only [hw2] using hw) (ChanHe.Preprocessing.arena_separated κ n b.mem)
    ⟨hresources.1.le, hresources.2⟩ (ChanHe.Preprocessing.arena_ready hppw b.mem)
    hi rfl rfl rfl (ChanHe.Preprocessing.arena_frontend_before κ n b.mem)
    hkeys hnd hcard hvalues
  rw [hw2] at he
  have hnodes : ChanHe.Traversal.Math.output (Nat.primesLE a.m) a.Λ
      ((ChanHe.Preprocessing.entries l U rs).map ChanHe.Traversal.Entry.task) =
      Cslib.Algorithms.ThreeSum.ChanHe.allNodes n U (fun i : Fin n => input[i]) :=
    ChanHe.Preprocessing.entries_output hkeys (fun p hp => (hcounts p hp).2) hvalues
  have hN : 4 * a.N = instanceLength κ n := by
    dsimp only [a, ChanHe.Preprocessing.arena]
    wram_omega
  refine ⟨y, ?_, hy.boolean, ?_⟩
  · change ExecWithin w (forest c.code) b y
      ((ForestCursor.mk 0 []).credit a l U rs
        (Host.callerTime (4 * a.N)
          (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 8) + 2)
      at he
    rw [hN] at he
    have hcredit : (ForestCursor.mk 0 []).credit a l U rs (callbackTime κ c n) =
        l.count * (ChanHe.Traversal.rootTime F (n + 1) m (2 * m ^ 2) + 17) +
          (Cslib.Algorithms.ThreeSum.ChanHe.allNodes n U
            (fun i : Fin n => input[i])).length * callbackTime κ c n := by
      change l.count * (ChanHe.Traversal.rootTime a.fuel a.n a.m a.N + 17) +
        (ChanHe.Traversal.Math.output (Nat.primesLE a.m) a.Λ
          ((ChanHe.Preprocessing.entries l U rs).map ChanHe.Traversal.Entry.task)).length *
            callbackTime κ c n = _
      rw [hnodes]; rfl
    change ExecWithin w (forest c.code) b y
      ((ForestCursor.mk 0 []).credit a l U rs (callbackTime κ c n) + 2) at he
    rw [hcredit] at he
    have hbudget : (Frontend.cost κ n - 1) + S +
        (l.count * (ChanHe.Traversal.rootTime F (n + 1) m (2 * m ^ 2) + 17) +
          (Cslib.Algorithms.ThreeSum.ChanHe.allNodes n U
            (fun i : Fin n => input[i])).length * callbackTime κ c n + 2) =
        largeCost κ c n (Cslib.Algorithms.ThreeSum.ChanHe.allNodes n U
          (fun i : Fin n => input[i])).length := by
      wram_omega
    have hcost := allNodes_cost_le κ c n (fun i : Fin n => input[i])
    obtain ⟨_, _, _, hprepare, hrest, hsetup⟩ := ExecWithin.seq_iff.mp hb
    obtain ⟨_, _, _, henvelope, hpower, hrestTime⟩ := ExecWithin.seq_iff.mp hrest
    exact (hq.seq (hprepare.seq (henvelope.seq (hpower.seq he)))).mono (by wram_omega)
  · have hv : y.regs (controllerRegisters r answer) = 1 ↔
        ∃ node ∈ s.nodes, Convolution (instanceLength κ n) (node.oneArray (2 * U)) :=
      hN ▸ hy.verdict
    have hcorrect := Cslib.Algorithms.ThreeSum.ChanHe.instances_correct n U (by omega)
      (fun i : Fin n => input[i]) (fun i => hvalues _ (List.getElem_mem i.isLt))
    rw [hv, hout.trans hnodes, hcorrect]
    simp only [Cslib.Algorithms.ThreeSum.ChanHe.instances, List.mem_map, instanceLength, U]
    exact ⟨fun ⟨node, hnode, hconv⟩ => ⟨_, ⟨node, hnode, rfl⟩, hconv⟩,
      fun ⟨_, ⟨node, hnode, rfl⟩, hs⟩ => ⟨node, hnode, hs⟩⟩

end Cslib.Algorithms.WordRAM.ThreeSum.Decision

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision

open Cslib.WordRAM
open Cslib.Algorithms.ThreeSum (HasSolution)
open Cslib.ForMathlib.Nat (two_pow_mul_clog_le_pow)

/-- The complete charged budget always includes the seven small-branch instructions. -/
theorem seven_le_cost {r : ℕ} (κ : ℕ) (c : Host.Callee r) (n : ℕ) : 7 ≤ cost κ c n := by
  dsimp only [cost]; omega

open Visitor in
/-- The fixed ordinary host is independent of physical word width. -/
theorem not_readsWidth {r : ℕ} (κ : ℕ) (c : Host.Callee r) :
    ¬(program κ c.code).ReadsWidth := by
  simp only [program, large, forest, oneRoot, body, ChanHe.Traversal.dispatch, visit, consume,
    releasePacked, prepareHost,
    receive, prepareEnvelope, prepareTraversal, Code.ReadsWidth, Code.readsWidth_rename,
    Op.bin, Op.ReadsWidth, reduceCtorEq, (by decide : ¬readLength.ReadsWidth),
    (by decide : ¬power.ReadsWidth),
    (by decide : ¬ChanHe.Traversal.localVisit.ReadsWidth),
    (by decide : ¬ChanHe.Traversal.pushChildren.ReadsWidth),
    (by decide : ¬ChanHe.Traversal.popFrame.ReadsWidth),
    (by decide : ¬ChanHe.Traversal.pushFrame.ReadsWidth),
    (by decide : ¬ChanHe.Preprocessing.snapshot.ReadsWidth),
    (by decide : ¬ChanHe.Preprocessing.preparePrimes.ReadsWidth),
    (by decide : ¬PrimeTable.program.ReadsWidth),
    (by decide : ¬ChanHe.Preprocessing.setupTraversal.ReadsWidth),
    (by decide : ¬ChanHe.Preprocessing.reserve.ReadsWidth),
    (by decide : ¬ChanHe.Preprocessing.finishLayout.ReadsWidth),
    (by decide : ¬ChanHe.Preprocessing.loadRoot.ReadsWidth),
    Frontend.not_readsWidth κ, c.not_readsWidth_bodyAt, or_self, not_false_eq_true]

/-- Actual execution from initialized signed input, uniformly over all admitted wider words. -/
theorem exec_input {κ w r : ℕ} (input : List ℤ) (c : Host.Callee r)
    (hw : width κ c.widthCoefficient input.length ≤ w)
    (hvalues : ∀ z ∈ input, |z| ≤ ((input.length + 2) ^ κ : ℕ)) :
    ∃ y, ExecWithin w (program κ c.code) (Data.init (input.map Signed.encode)) y
        (cost κ c input.length - 1) ∧
      y.regs (controllerRegisters r answer) ≤ 1 ∧
      (y.regs (controllerRegisters r answer) = 1 ↔
        HasSolution (fun i : Fin input.length => input[i])) := by
  have hcost := seven_le_cost κ c input.length
  have h3 : Fits w 3 := (envelope_fits hw).2.2.2
  have hi : InputFits w (input.map Signed.encode) := ChanHe.Preprocessing.input_fits input
    ((preprocessing_width_le κ c.widthCoefficient input.length).trans hw) hvalues
  by_cases hn : input.length < 3
  · obtain ⟨y, hy, ha, hno, _⟩ := exec_small (κ := κ) input c hn h3 hi
    exact ⟨y, hy.mono (by omega), by omega, by simpa only [ha, reduceCtorEq, false_iff] using hno⟩
  obtain ⟨q, hread, hqa, hqn, hq3, hqpp, hqb⟩ := exec_readLength_init (r := r) input h3 hi
  obtain ⟨y, hy, hb, hans⟩ := exec_large input c q hw hqb (by omega) hvalues hqpp hqn hqa
  exact ⟨y, (hread.seq (hy.branch_neg
    (by simpa only [Cond.holds_lt, hqn, hq3] using hn))).mono (by omega), hb, hans⟩

/-- Complete actual flat execution and actual pre-halt output-state witness.
The output is raw `0` or `1`; the input and every generated matrix cell use signed encoding. -/
theorem runs_input {κ w r : ℕ} (input : List ℤ) (c : Host.Callee r)
    (hw : width κ c.widthCoefficient input.length ≤ w)
    (hvalues : ∀ z ∈ input, |z| ≤ ((input.length + 2) ^ κ : ℕ)) :
    ∃ (y : Data (registerCount r)) (steps : ℕ),
      Executes w (flatProgram κ c.code) (State.init (input.map Signed.encode))
        (y.regs (controllerRegisters r answer)) steps ∧
      Runs w (flatProgram κ c.code) (State.init (input.map Signed.encode))
        ⟨(program κ c.code).size, y⟩ (steps - 1) ∧ steps ≤ cost κ c input.length ∧
      y.regs (controllerRegisters r answer) ≤ 1 ∧
      (y.regs (controllerRegisters r answer) = 1 ↔
        HasSolution (fun i : Fin input.length => input[i])) ∧ y.Bounded w := by
  obtain ⟨y, ⟨t, ht, he⟩, hb, hans⟩ := exec_input input c hw hvalues
  have hcost := seven_le_cost κ c input.length
  refine ⟨y, t + 1, ?_, ?_, by omega, hb, hans, ?_⟩
  · simpa only [flatProgram, State.init] using he.executes (controllerRegisters r answer)
  · simpa only [flatProgram, State.init, Nat.zero_add, Nat.add_sub_cancel] using
      he.runs (pc := 0) (p := flatProgram κ c.code) (Program.Contains.self _).append_left
  · exact he.bounded (Data.Bounded.init (ChanHe.Preprocessing.input_fits input
      ((preprocessing_width_le κ c.widthCoefficient input.length).trans hw) hvalues))

/-- The fixed minimum-width word universe has polynomial magnitude in the original length. -/
theorem two_pow_width_le (κ d n : ℕ) :
    2 ^ width κ d n ≤ (n + 2) ^ (2 * widthCoefficient κ d) :=
  two_pow_mul_clog_le_pow (by omega) le_rfl

/-- Every prefix has polynomial words and zero memory above the same envelope, uniformly
at every admitted physical width. -/
theorem prefix_polynomial {κ w r : ℕ} (input : List ℤ) (c : Host.Callee r)
    (hw : width κ c.widthCoefficient input.length ≤ w)
    (hvalues : ∀ z ∈ input, |z| ≤ ((input.length + 2) ^ κ : ℕ))
    {s : State (registerCount r)} {steps : ℕ}
    (hr : Runs w (flatProgram κ c.code) (State.init (input.map Signed.encode)) s steps) :
    (∀ i, s.data.regs i < (input.length + 2) ^ (2 * widthCoefficient κ c.widthCoefficient)) ∧
      (∀ a, s.data.mem a < (input.length + 2) ^ (2 * widthCoefficient κ c.widthCoefficient)) ∧
      ∀ a, (input.length + 2) ^ (2 * widthCoefficient κ c.widthCoefficient) ≤ a →
        s.data.mem a = 0 := by
  obtain ⟨_, _, he, _⟩ := runs_input input c le_rfl hvalues
  have hi := ChanHe.Preprocessing.input_fits input
    (preprocessing_width_le κ c.widthCoefficient input.length) hvalues
  exact hr.prefix_bounds_init
    (Code.not_readsWidth_program (not_readsWidth κ c) (controllerRegisters r answer)) hw
    hi he (two_pow_width_le κ c.widthCoefficient input.length)

/-- The fixed native program is correct at every admitted input length; its requested-exponent
step bound is uniform beyond one threshold per original magnitude exponent. Both actual runs
use the same initialized state and pre-halt witness, with the halt included in steps. -/
theorem exists_runs_of_callee_time {r : ℕ} (c : Host.Callee r) {δ a : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : 2 - δ / 2 < a)
    (hc : ∀ κ : ℕ, 1 ≤ κ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      ∀ n ≥ N, ∀ F ≤ (n + 2) ^ κ,
        (c.time n F : ℝ) ≤ C * (n : ℝ) ^ (3 - δ)) (κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      ¬(program κ c.code).ReadsWidth ∧ ∀ (input : List ℤ) (W : ℕ),
      width κ c.widthCoefficient input.length ≤ W →
      (∀ z ∈ input, |z| ≤ ((input.length + 2) ^ κ : ℕ)) →
      InputFits W (input.map Signed.encode) ∧ ∃ (y : Data (registerCount r)) (steps : ℕ),
        Executes W (flatProgram κ c.code)
          (State.init (input.map Signed.encode))
          (y.regs (controllerRegisters r answer)) steps ∧
        Runs W (flatProgram κ c.code)
          (State.init (input.map Signed.encode)) ⟨(program κ c.code).size, y⟩
          (steps - 1) ∧
        steps ≤ cost κ c input.length ∧
        (N ≤ input.length → (steps : ℝ) ≤ C * (input.length : ℝ) ^ a) ∧
        y.regs (controllerRegisters r answer) ≤ 1 ∧
        (y.regs (controllerRegisters r answer) = 1 ↔
          HasSolution (fun i : Fin input.length => input[i])) ∧ y.Bounded W ∧
        ∀ (s : State (registerCount r)) (t : ℕ),
          Runs W (flatProgram κ c.code)
            (State.init (input.map Signed.encode)) s t →
          (∀ i, s.data.regs i < (input.length + 2) ^ (2 * widthCoefficient κ c.widthCoefficient)) ∧
          (∀ a, s.data.mem a < (input.length + 2) ^ (2 * widthCoefficient κ c.widthCoefficient)) ∧
          (∀ a, (input.length + 2) ^ (2 * widthCoefficient κ c.widthCoefficient) ≤ a →
            s.data.mem a = 0) := by
  obtain ⟨C, hC, N, hc⟩ := exists_cost_bound c hδ hδ1 ha hc κ
  refine ⟨C, hC, N, not_readsWidth κ c, ?_⟩
  intro input W hW hv
  have hi := ChanHe.Preprocessing.input_fits input
    ((preprocessing_width_le κ c.widthCoefficient input.length).trans hW) hv
  obtain ⟨y, steps, he, hr, ht, hb, hiff, hbounded⟩ :=
    runs_input input c hW hv
  refine ⟨hi, y, steps, he, hr, ht,
    fun hn => ((Nat.cast_le (α := ℝ)).mpr ht).trans (hc input.length hn), hb, hiff, hbounded, ?_⟩
  exact fun s t hs => prefix_polynomial input c hW hv hs

end Cslib.Algorithms.WordRAM.ThreeSum.Decision

end
