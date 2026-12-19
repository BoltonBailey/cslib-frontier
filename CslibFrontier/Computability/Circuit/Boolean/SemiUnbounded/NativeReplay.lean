/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ProofTreeReplay
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ReplayQuery
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeReplay.Layout
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeReplay.Loop
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.EncLen

/-!
# Native proof-tree replay for semi-unbounded circuits

A counting auxiliary pushdown automaton stores pending gates in fixed-width Boolean stack frames.
It inspects each gate using bounded compiled queries, pushes both children of a binary AND in replay
order, and uses one branch per fixed-width OR choice. The stack potential bounds all visits, while
the replay trace identifies each tree of a given weight and is unique at an isolated minimum.

`ReplayVisitLayout` identifies the retained registers and scratch tapes. `ReplayVisitReady`
describes a prepared visit, including the pending stack and reset head positions. For a compiled
circuit family, `exists_compiledReplayRoot` supplies one finite replay machine with a polynomial
all-branches clock and logarithmic workspace. `replayReports` relates its successful traces to
the accumulated tree weight.
-/

public section

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open _root_.Turing _root_.Turing.CountingAuxPDA
open Cslib.BitString

open AuxPDACompiler in
/-- Polynomial visit bound and logarithmic bit-width factors for a compiled circuit family. -/
private theorem compiledReplayRoot_logBounds
    (mStack mState k spaceWindow timeFactor timeDegree : ℕ) :
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let count (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let depth := depthConstant timeFactor timeDegree
    let visits (n : ℕ) := (2 * (count n + 1)) ^ (2 * depth + 2)
    let weightBound (n : ℕ) := generatedGateWeightBound (count n) (depth * ((count n).log2 + 1))
    let potential (n : ℕ) := visits n * weightBound n
    Cslib.PolynomiallyBounded visits ∧
      ∃ gateFactor wordFactor : ℕ,
        (∀ m, (count m).size ≤ gateFactor * (m.log2 + 1)) ∧
        ∀ m, replayWeightWordWidth (count m) (potential m) ≤ wordFactor * (m.log2 + 1) := by
  intro s t count depth visits weightBound potential
  have hcount := compileAuxPDA_gateCount_polynomiallyBounded mStack mState k spaceWindow timeFactor
    timeDegree
  have hbase := (Cslib.PolynomiallyBounded.const 2).mul (hcount.add (.const 1))
  have hV : Cslib.PolynomiallyBounded visits := hbase.pow _
  obtain ⟨D, hD⟩ := generatedGateWeightBound_le_poly depth
  obtain ⟨gateLog, hgateLog⟩ := hcount.exists_clog_le_mul_log
  obtain ⟨potentialLog, hpotentialLog⟩ := (hV.mul ((hbase.pow D).mono_of_le fun m =>
    hD (count m) _ (by rw [← Nat.log2_eq_log_two]))).exists_clog_le_mul_log
  have logBound (f : ℕ → ℕ) (d : ℕ) (hf : ∀ m, Nat.clog 2 (f m) ≤ d * (Nat.log 2 m + 1)) (m : ℕ) :
      (f m).size ≤ (f m).log2 + 1 ∧ (f m).log2 + 1 ≤ (d + 1) * (m.log2 + 1) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.add_mul, Nat.one_mul]
    exact ⟨Nat.size_le_log_two_add_one _,
      Nat.add_le_add ((Nat.log_le_clog 2 (f m)).trans (hf m)) (Nat.succ_pos _)⟩
  exact ⟨hV, gateLog + 1, 2 * (268435456 * (gateLog + 1)) + 1 + (potentialLog + 1),
    fun m => (logBound count gateLog hgateLog m).1.trans (logBound count gateLog hgateLog m).2,
    fun m => by
      have h1 := (Cslib.Code.JustesenFamily.codeLength_bounds (count m) 0).2
      simp only [Nat.zero_add, Nat.mul_one, ← Nat.log2_eq_log_two] at h1
      have hseed := h1.trans (Nat.mul_le_mul_left _ (logBound count gateLog hgateLog m).2)
      have htot := (logBound potential potentialLog hpotentialLog m).1.trans
        (logBound potential potentialLog hpotentialLog m).2
      have : 1 ≤ m.log2 + 1 := Nat.succ_pos _
      rw [replayWeightWordWidth_eq]
      nlinarith⟩

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput in
/-- Package the three buffered compiler query callbacks for a compiled circuit family. -/
private theorem exists_compiledReplayQueries {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree gateFactor wordFactor : ℕ)
    (potential : ℕ → ℕ)
    (hgate : ∀ m, (compiledGateCount mStack mState k m (spaceWindow * (m.log2 + 1))
      (timeFactor * (m + 1) ^ timeDegree)).size ≤ gateFactor * (m.log2 + 1))
    (hwidth : ∀ m, replayWeightWordWidth (compiledGateCount mStack mState k m
      (spaceWindow * (m.log2 + 1)) (timeFactor * (m + 1) ^ timeDegree)) (potential m) ≤
        wordFactor * (m.log2 + 1)) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let count (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let C (a : A) := compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))
    (∃ (kw : ℕ) (Qw : Type) (_ : Finite Qw) (tm : MultiTapeTM (kw + 1) Bool Qw) (Bw dw Ww : ℕ),
      ∀ a (g : Fin (count (n a)))
        (seed : Fin (Cslib.Code.JustesenFamily.codeLength (count (n a)) 0) → Bool) total,
        total ≤ potential (n a) →
        ReplayBufferedQuery tm (encA a)
          (encProd encBits encBits (finWord g, encReplayWeightState ⟨List.ofFn seed, total⟩))
          (encReplayWeightState ⟨List.ofFn seed, total + (C a).generatedGateWeight seed g⟩)
          (Bw * (n a + 1) ^ dw) (Ww * ((n a).log2 + 1))) ∧
    (∃ (ki : ℕ) (Qi : Type) (_ : Finite Qi) (tm : MultiTapeTM (ki + 1) Bool Qi) (Bi di Wi : ℕ),
      ∀ a (g : Fin (count (n a))),
        ReplayBufferedQuery tm (encA a) (finWord g)
          (encGateKind encBits (((C a).kind g).map fun child => (finWord child).reverse))
          (Bi * (n a + 1) ^ di) (Wi * ((n a).log2 + 1))) ∧
    (∃ (ko : ℕ) (Qo : Type) (_ : Finite Qo) (tm : MultiTapeTM (ko + 1) Bool Qo) (Bo dO Wo : ℕ),
      ∀ a (g : Fin (count (n a))) (guess : List Bool), guess.length = (count (n a)).size →
        ReplayBufferedQuery tm (encA a) (encProd encBits encBits (finWord g, guess))
          (encSilentOption encBits
            (@replayOrFrame _ (C a) (fun g c => Classical.propDecidable ((C a).orChild g c))
              g guess))
          (Bo * (n a + 1) ^ dO) (Wo * ((n a).log2 + 1))) := by
  intro n s t count C
  obtain ⟨hs, ht⟩ := compileAuxPDA_window_clock_inSpace encA spaceWindow timeFactor timeDegree
  have hradius : (fun a => s (n a)) ≼ (fun a => (n a).log2 + 1) :=
    .of_le_linear spaceWindow 0 fun _ => by simp [s]
  obtain ⟨kw, Qw, fQw, weightTM, Bw, dw, Ww, runW⟩ :=
    exists_replayBufferedQuery_of_budget encReplayWeightQuery encA encReplayWeightState
      (fun a => s (n a)) (fun a => t (n a)) hs ht hradius (2 * gateFactor + wordFactor + 1)
      fun hctx hs' hr' ht' => compileAuxPDA_replayWeightAdvance_inSpace M eStack eState
        hctx hs' hr' ht'
  obtain ⟨ki, Qi, fQi, kindTM, Bi, di, Wi, runI⟩ :=
    exists_replayBufferedQuery_of_budget encBits encA (encGateKind encBits)
      (fun a => s (n a)) (fun a => t (n a)) hs ht hradius gateFactor
      fun hctx hs' hr' ht' => compileAuxPDA_replayGateKind_inSpace M eStack eState hctx hs' hr' ht'
  obtain ⟨ko, Qo, fQo, orTM, Bo, dO, Wo, runO⟩ :=
    exists_replayBufferedQuery_of_budget (encProd encBits encBits) encA (encSilentOption encBits)
      (fun a => s (n a)) (fun a => t (n a)) hs ht hradius (3 * gateFactor + 1)
      fun hctx hs' hr' ht' => compileAuxPDA_replayOrWords_inSpace M eStack eState hctx hs' hr' ht'
  exact ⟨⟨kw, Qw, fQw, weightTM, Bw, dw, Ww, fun a g seed total ht₀ => by
      have h1 := hgate (n a)
      have h2 := (length_encReplayWeightState_le seed ht₀).trans (hwidth (n a))
      simpa only [C, n, s, t, encReplayWeightQuery, encProd_apply, encBits_apply,
        replayWeightAdvance_binaryWord] using runW (finWord g, ⟨List.ofFn seed, total⟩) a (by
          simp only [encReplayWeightQuery, length_encProd, encBits_apply, length_finWord,
            Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          dsimp only [count, s, t, n] at h1 h2 ⊢
          omega)⟩,
    ⟨ki, Qi, fQi, kindTM, Bi, di, Wi, fun a g => by
      simpa only [C, n, s, t, encBits_apply, replayGateKind_binaryWord] using
        runI (finWord g) a (by simpa only [encBits_apply, length_finWord] using hgate (n a))⟩,
    ⟨ko, Qo, fQo, orTM, Bo, dO, Wo, fun a g guess hlen => by
      have h1 := hgate (n a)
      simpa only [C, n, s, t, replayOrWords_binaryWord] using runO (finWord g, guess) a (by
        dsimp only [count, s, t, n] at h1 hlen ⊢
        enc_len [length_finWord, hlen, Nat.add_mul, Nat.one_mul, Nat.mul_assoc])⟩⟩

private theorem scale_replay_space {tapes x y L : ℕ} (hL : 1 ≤ L) (h : x ≤ y * L) :
    tapes * (2 * x + 1) ≤ tapes * (2 * y + 1) * L := by
  calc tapes * (2 * x + 1) ≤ tapes * (2 * (y * L) + L) := by gcongr
    _ = tapes * (2 * y + 1) * L := by ring

private theorem poly_visitClock (Bw dw Bi di Bo dO cap : ℕ) :
    Cslib.PolynomiallyBounded fun m =>
      Bw * (m + 1) ^ dw + Bi * (m + 1) ^ di + Bo * (m + 1) ^ dO + cap * (m.log2 + 1) :=
  let c := Cslib.PolynomiallyBounded.const
  ((((c Bw).mul ((Cslib.PolynomiallyBounded.id.add (c 1)).pow dw)).add
    ((c Bi).mul ((Cslib.PolynomiallyBounded.id.add (c 1)).pow di))).add
    ((c Bo).mul ((Cslib.PolynomiallyBounded.id.add (c 1)).pow dO))).add
      (Cslib.polynomiallyBounded_mul_log2_add_one cap)

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput in
/-- The compiler's logarithmic window and polynomial clock give one finite replay machine
for the family. The machine pushes the prepared root onto an empty stack. Its successful
traces give exactly the proof-tree weights, with one trace at a unique minimum. -/
theorem exists_compiledReplayRoot {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree : ℕ) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let count (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let C (a : A) := compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))
    let depth := depthConstant timeFactor timeDegree
    let visits (n : ℕ) := (2 * (count n + 1)) ^ (2 * depth + 2)
    let weightBound (n : ℕ) := generatedGateWeightBound (count n) (depth * ((count n).log2 + 1))
    let potential (n : ℕ) := visits n * weightBound n
    let width (n : ℕ) := replayWeightWordWidth (count n) (potential n)
    ∃ (tapes : ℕ) (Q : Type) (_ : Finite Q) (layout : ReplayVisitLayout tapes)
      (machine : CountingAuxPDA tapes Bool Bool Q)
      (clock : ℕ → ℕ) (spaceFactor : ℕ),
      Cslib.PolynomiallyBounded clock ∧
      (∀ i, |layout.origin i| ≤ 1) ∧
      ∀ a (root : Fin (count (n a)))
        (seed : Fin (Cslib.Code.JustesenFamily.codeLength (count (n a)) 0) → Bool)
        (cfg : AuxPDA.Cfg tapes Bool Bool Unit (encA a)),
        ReplayVisitReady layout cfg ([] : List (Fin (count (n a)))) ⟨List.ofFn seed, 0⟩ →
        cfg.tapes.state = some () →
        cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse →
        let start : AuxPDA.Cfg tapes Bool Bool Q (encA a) :=
          ⟨cfg.tapes.withState (some machine.q₀), cfg.stack⟩
        let w := (C a).generatedGateWeight seed
        let success := replayReports layout (width (n a)) machine start
        machine.HaltsWithin (clock (n a)) start ∧
          (∀ path : machine.toAuxPDA.RunPath (encA a), path.head = start →
            path.space ≤ spaceFactor * ((n a).log2 + 1)) ∧
          (∀ indices out, machine.runBranch start indices = some out → out.Halted →
            out.tapes.workTapeSymbols layout.gate.status = some true →
            ReplayVisitReady layout out ([] : List (Fin (count (n a))))
              ⟨List.ofFn seed, replayReadTotal layout (width (n a)) out⟩ ∧
              replayReadTotal layout (width (n a)) out ≤ potential (n a)) ∧
          (∀ target, (∃ p : ProofTree (C a) root, p.weight w = target) ↔
            ∃ indices, success target indices) ∧
          (∀ p : ProofTree (C a) root, IsMinOn (ProofTree.weight w) Set.univ p →
            (∀ q : ProofTree (C a) root, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
            ∃! indices, success (p.weight w) indices) := by
  classical
  intro n s t count C depth visits weightBound potential width
  obtain ⟨hV, gateFactor, wordFactor, hgate, hwidth⟩ :=
    compiledReplayRoot_logBounds mStack mState k spaceWindow timeFactor timeDegree
  obtain ⟨⟨kw, Qw, fQw, weightTM, Bw, dw, Ww, runW⟩, ⟨ki, Qi, fQi, kindTM, Bi, di, Wi, runI⟩,
      ⟨ko, Qo, fQo, orTM, Bo, dO, Wo, runO⟩⟩ :=
    exists_compiledReplayQueries (encA := encA) M eStack eState spaceWindow timeFactor timeDegree
      gateFactor wordFactor potential hgate hwidth
  let layout := compiledReplayLayout kw ki ko
  let body := compiledReplayVisit weightTM kindTM orTM
  let loop := body.repeatWhile (replayLoopGuard layout.gate)
  let machine := (startReplayStack layout.gate.frame).seq loop
  let cap := (350 + layout.scratch.length * 75 + replayWorkTapes kw ki ko * 3) *
    (gateFactor + wordFactor + 1)
  let visitClock m :=
    Bw * (m + 1) ^ dw + Bi * (m + 1) ^ di + Bo * (m + 1) ^ dO + cap * (m.log2 + 1)
  let rootFactor := 2 * gateFactor + 3
  let loopClock m := visits m * (visitClock m + 1) + 1
  let loopSpace := replayWorkTapes kw ki ko * (2 * (Ww + Wi + Wo + cap + 1) + 1)
  let rootRadius := 1 + max rootFactor loopSpace
  have : (fun {S : Type} (_ : CountingAuxPDA _ Bool Bool S) => Finite S) body :=
    compiledReplayVisit_finite weightTM kindTM orTM
  refine ⟨_, _, by infer_instance, layout, machine,
    fun m => rootFactor * (m.log2 + 1) + loopClock m,
    replayWorkTapes kw ki ko * (2 * rootRadius + 1),
    (Cslib.polynomiallyBounded_mul_log2_add_one rootFactor).add
      ((hV.mul ((poly_visitClock Bw dw Bi di Bo dO cap).add (.const 1))).add (.const 1)),
    compiledReplayLayout_origin_le kw ki ko, fun a root seed cfg hcfg hstate hframe => ?_⟩
  let L := (n a).log2 + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hdepth g := compileAuxPDA_andLevel_le_log_gateCount M eStack eState (encA a) (s (n a))
    (t (n a)) timeFactor timeDegree le_rfl g
  have hvisitRoot :=
    (C a).pendingVisitBound_singleton_le_of_andLevel_le root (count (n a)) depth (hdepth root)
  have hOverhead : replayVisitOverhead kw ki ko (count (n a)) (width (n a)) ≤ cap * L := by
    dsimp only [replayVisitOverhead, cap]
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have := hgate (n a)
    have := hwidth (n a)
    dsimp only [L] at *
    nlinarith
  let loopCfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit (encA a) :=
    ⟨cfg.tapes.withState (some ()), pendingGateBits [root]⟩
  obtain ⟨halt, space, readyOut, reports, unique⟩ := compiledReplayLoop_correct weightTM kindTM orTM
    (C a) (List.ofFn seed) ((C a).generatedGateWeight seed) (weightBound (n a)) (potential (n a))
    (width (n a)) (fun g => ((C a).generatedGateWeight_lt_bound seed g (hdepth g)).le)
    (fun _ h => length_encReplayWeightState_le seed h) (Bw * (n a + 1) ^ dw) (Ww * L)
    (Bi * (n a + 1) ^ di) (Wi * L) (Bo * (n a + 1) ^ dO) (Wo * L)
    (fun g total ht₀ _ => runW a g seed total ht₀) (runI a) (runO a)
    loopCfg [root] 0
    ((startReplayStack_runBranch layout cfg root _ hcfg hstate hframe).2.2.withState _)
    ((Nat.zero_add _).symm ▸ Nat.mul_le_mul_right (weightBound (n a)) hvisitRoot)
  rw [← (AuxPDA.Cfg.ext (Cfg.ext (by simp only [loop, Sequential.start, Loop.check, Cfg.withState,
    repeatWhile_q₀]) rfl rfl rfl rfl) rfl : Sequential.start loop
      (⟨cfg.tapes.withState none, pendingGateBits [root]⟩ :
        AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool (Unit ⊕ RewindWorkState) (encA a)) =
      Loop.check ⟨loopCfg.tapes.withState (some body.q₀), loopCfg.stack⟩)]
    at halt space readyOut reports unique
  obtain ⟨before, hwholeClock, hwholeSpace, hwholeReady, htrace⟩ := startReplayStack_seq_correct
    layout (width (n a)) loop cfg root ⟨List.ofFn seed, 0⟩ hcfg hstate hframe
    (compiledReplayLayout_ready_head_bound hcfg) (loopClock (n a)) (loopSpace * L) (potential (n a))
    (halt.mono (Nat.add_le_add_right (Nat.mul_le_mul hvisitRoot
      (Nat.add_le_add_right (Nat.add_le_add_left hOverhead _) 1)) 1))
    (fun path hhead =>
      (space path hhead).trans (scale_replay_space hL (y := Ww + Wi + Wo + cap + 1) (by nlinarith)))
    readyOut
  rw [show Sequential.left loop (Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg) =
      ⟨cfg.tapes.withState (some machine.q₀), cfg.stack⟩ by
    simp only [machine, startReplayStack, Sequential.left, seq_q₀, Turing.Cfg.mapState,
      Cfg.withState, hstate, Option.elim_some]] at hwholeClock hwholeSpace hwholeReady htrace
  obtain ⟨hEx, hUniq⟩ := replayReports_transfer_prefix htrace
  exact ⟨hwholeClock.mono (Nat.add_le_add_right (by
      have := hgate (n a)
      dsimp only [rootFactor, L]
      nlinarith) _),
    fun path hhead => (hwholeSpace path hhead).trans (scale_replay_space hL (y := rootRadius) (by
      have hm1 := Nat.mul_le_mul_right L (le_max_left rootFactor loopSpace)
      have hm2 := Nat.mul_le_mul_right L (le_max_right rootFactor loopSpace)
      have := hgate (n a)
      dsimp only [rootRadius, rootFactor, L] at hm1 hm2 ⊢
      exact max_le (by nlinarith) (by nlinarith))),
    hwholeReady, fun target => (reports root rfl rfl target).trans (hEx target),
    fun p hp hu => hUniq (p.weight _) (unique root rfl rfl p hp hu)⟩

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
