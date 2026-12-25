/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Oracle.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Injective
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Compact configuration views and space bounds for `NL^O` machines

Internal view layer for `CslibFrontier.Computability.Complexity.Classes.LogSpace.Oracle`: proves
tape-head and nonblank-cell bounds along oracle run paths, fits reachable views into the fixed
radix `B(w) = (|w| + 2)^(radixExponent State c)`, packs `(v, ans)` into `oracleID`, and provides
`OracleViewRep` transport lemmas.
-/

@[expose] public section

namespace Cslib.Complexity.NLOracleInternal

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
open _root_.Turing.MultiTapeNTM.ConfigurationGraph

variable {k : ℕ} {State : Type} [Fintype State]

omit [Fintype State] in
theorem oracleStep_eq_of_none {M : MultiTapeMachine k Bool State Unit Set} {O : Set (List Bool)}
    {w : List Bool} {a b : MultiTapeMachine.Config k Bool State Unit w}
    (h : OracleStep M O a b) (hs : a.tapes.state = none) : b = a := by
  unfold OracleStep at h; rwa [hs] at h

omit [Fintype State] in
theorem oracleStep_of_some {M : MultiTapeMachine k Bool State Unit Set} {O : Set (List Bool)}
    {w : List Bool} {a b : MultiTapeMachine.Config k Bool State Unit w} {q : State}
    (h : OracleStep M O a b) (hs : a.tapes.state = some q) :
    ∃ act ∈ M.tr q a.tapes.inputSymbol a.tapes.workTapeSymbols a.answerSymbols,
      match act with
      | .step action qsym amov => b = a.step action qsym amov
      | .query () nxt =>
        ∃ bit : Bool, (bit = true ↔ (a.channels ()).queryBuffer ∈ O) ∧
          b = a.receive () nxt [bit] := by
  unfold OracleStep at h; rwa [hs] at h

omit [Fintype State] in
/-- Work-tape head bounds, nonblank-cell membership, and one-bit answer shape along any oracle
run path from the initial configuration. -/
private theorem oracleRunPath_tape_bounds {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {w : List Bool} (p : OracleRunPath M O w)
    (hp : p.head = M.initialConfig w) :
    (∀ i : Fin k, Set.uIcc 0 (p.last.tapes.workTapePos i) ⊆
        (oracleVisitedByTapeHead p i : Set ℤ)) ∧
    (∀ i : Fin k, ∀ z, p.last.tapes.workTapes i z ≠ none →
        z ∈ oracleVisitedByTapeHead p i) ∧
    (∃ ans : Option Bool, (p.last.channels ()).answer = ans.toList) := by
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    simp only [RelSeries.head_singleton] at hp
    subst hp
    refine ⟨fun i z hz => ?_, fun i z hz => (hz rfl).elim, ⟨none, rfl⟩⟩
    simp only [RelSeries.last_singleton, MultiTapeMachine.initialConfig, Cfg.init,
      Set.uIcc_self, Set.mem_singleton_iff] at hz
    subst hz
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  | snoc p c hstep ih =>
    simp only [RelSeries.head_snoc] at hp
    obtain ⟨huIcc, hnonblank, hans⟩ := ih hp
    have hsub (i : Fin k) : oracleVisitedByTapeHead p i ⊆
        oracleVisitedByTapeHead (p.snoc c hstep) i := fun z hz => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨Fin.cast (by simp) j.castSucc, Finset.mem_univ _, ?_⟩
      rw [RelSeries.snoc_cast_castSucc]
    have hlastMem (i : Fin k) : c.tapes.workTapePos i ∈
        oracleVisitedByTapeHead (p.snoc c hstep) i :=
      Finset.mem_image.mpr ⟨Fin.last (p.snoc c hstep).length, Finset.mem_univ _,
        congrArg (fun t => t.tapes.workTapePos i) (RelSeries.last_snoc p c hstep)⟩
    cases hs : p.last.tapes.state with
    | none =>
      have heq := oracleStep_eq_of_none hstep hs
      subst heq
      exact ⟨fun i z hz => hsub i (huIcc i (by rwa [RelSeries.last_snoc] at hz)),
        fun i z hz => hsub i (hnonblank i z (by rwa [RelSeries.last_snoc] at hz)),
        by simpa [RelSeries.last_snoc] using hans⟩
    | some q =>
      obtain ⟨act, -, hact⟩ := oracleStep_of_some hstep hs
      cases act with
      | query u nxt =>
        cases u
        obtain ⟨b, -, rfl⟩ := hact
        exact ⟨fun i z hz => hsub i (huIcc i (by rwa [RelSeries.last_snoc] at hz)),
          fun i z hz => hsub i (hnonblank i z (by rwa [RelSeries.last_snoc] at hz)),
          ⟨some b, by simp [Config.receive]⟩⟩
      | step action qsym amov =>
        subst hact
        refine ⟨fun i z hz => ?_, fun i z hz => ?_,
          by simpa [RelSeries.last_snoc, Config.step] using hans⟩
        · have hpos : ((p.snoc _ hstep).last.tapes.workTapePos i) =
              p.last.tapes.workTapePos i + ((action.workTapes i).2 : ℤ) := by
            rw [RelSeries.last_snoc]; rfl
          rw [hpos] at hz
          by_cases hzc : z = p.last.tapes.workTapePos i + ((action.workTapes i).2 : ℤ)
          · exact hzc ▸ hlastMem i
          · refine hsub i (huIcc i ?_)
            have hbd : -1 ≤ ((action.workTapes i).2 : ℤ) ∧
                ((action.workTapes i).2 : ℤ) ≤ 1 := by
              rcases (action.workTapes i).2 with _ | _ | _ <;> decide
            simp only [Set.mem_uIcc] at hz ⊢
            omega
        · rw [RelSeries.last_snoc] at hz
          by_cases hzp : z = p.last.tapes.workTapePos i
          · exact hsub i (huIcc i (hzp ▸ Set.right_mem_uIcc))
          · refine hsub i (hnonblank i z ?_)
            cases hw : (action.workTapes i).1 <;>
              simpa [Config.step, Action.apply, hw, Function.update, hzp] using hz

/-- Every view reachable under the logarithmic work-space bound fits below the fixed radix. -/
theorem oracleView_fits {M : MultiTapeMachine k Bool State Unit Set}
    {O : Set (List Bool)} {w : List Bool} {c : ℕ}
    (hs : OracleRunsInSpace M O w (c * (Nat.log2 w.length + 1)))
    (p : OracleComputationPath M O w) {v : FiniteCfg k Bool State}
    (hrep : MultiTapeNTM.ViewRep v p.last.tapes) :
    Fits (radix (radixExponent State c) w.length) (registers v) := by
  set S := c * (Nat.log2 w.length + 1)
  set B := radix (radixExponent State c) w.length
  have hD : 2 ≤ radixExponent State c := by
    simp only [radixExponent]
    omega
  have hbase : w.length + 2 ≤ B :=
    (pow_one (w.length + 2)).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hthree : 3 < B := (by decide : 3 < 2 ^ 2).trans_le
    ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) hD))
  have hstack : 3 ^ (4 * S + 1) ≤ B := by
    have hlog : 2 ^ (Nat.log2 w.length + 1) ≤ (w.length + 2) ^ 2 :=
      (Nat.two_pow_log2_succ_le w.length).trans (by nlinarith)
    calc 3 ^ (4 * S + 1) ≤ 4 ^ (4 * S + 1) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (8 * S + 2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
          congr 1
          ring
      _ ≤ 2 ^ ((8 * c + 2) * (Nat.log2 w.length + 1)) :=
          Nat.pow_le_pow_right (by omega) (by dsimp only [S]; nlinarith)
      _ = (2 ^ (Nat.log2 w.length + 1)) ^ (8 * c + 2) := by rw [← pow_mul, mul_comm]
      _ ≤ ((w.length + 2) ^ 2) ^ (8 * c + 2) := Nat.pow_le_pow_left hlog _
      _ ≤ B := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by omega) (by simp only [radixExponent]; omega)
  obtain ⟨huIcc, hnonblank, -⟩ := oracleRunPath_tape_bounds p.toRunPath p.head_eq
  have hnatAbs (i : Fin k) {z : ℤ} (hz : z ∈ oracleVisitedByTapeHead p.toRunPath i) :
      z.natAbs < S := by
    have hle : (oracleVisitedByTapeHead p.toRunPath i).card ≤ S :=
      (Finset.single_le_sum (f := fun j => (oracleVisitedByTapeHead p.toRunPath j).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hs p).1
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    have htake := (oracleRunPath_tape_bounds (p.toRunPath.take j)
      ((RelSeries.head_take ..).trans p.head_eq)).1 i
    rw [RelSeries.last_take] at htake
    have hcard : (Finset.uIcc (0 : ℤ) ((p.toRunPath j).tapes.workTapePos i)).card ≤
        (oracleVisitedByTapeHead p.toRunPath i).card :=
      Finset.card_le_card fun y hy => by
        have hy' : y ∈ Set.uIcc (0 : ℤ) ((p.toRunPath j).tapes.workTapePos i) :=
          Finset.coe_uIcc (0 : ℤ) _ ▸ Finset.mem_coe.mpr hy
        obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (htake hy')
        have hm := m.isLt
        simp only [RelSeries.take_length] at hm
        exact Finset.mem_image.mpr ⟨⟨m.val, by omega⟩, Finset.mem_univ _, rfl⟩
    rw [Int.card_uIcc, sub_zero] at hcard
    omega
  intro r
  cases r with
  | inputPos => exact v.inputPos.isLt.trans_le (hrep.input ▸ hbase)
  | control =>
    exact ((Fintype.equivFin (Option State) v.state).isLt.trans
      (Nat.lt_of_succ_lt (card_succ_lt_radix c w.length)))
  | output => exact (outputCode_lt _).trans hthree
  | head _ => exact (symbolCode_lt _).trans hthree
  | left i | right i =>
    have ht := (hrep.workTapes i).spaceUsed_le
      (hnatAbs i (huIcc i Set.right_mem_uIcc)) (fun z hz => hnatAbs i (hnonblank i z hz))
    simp only [Cslib.Turing.BiTape.spaceUsed] at ht
    exact (stackCode_lt _).trans_le ((Nat.pow_le_pow_right (by omega) (by omega)).trans hstack)

/-- Compact numeric ID for `(v, ans)` with radix `B`: `3 * vertexID B v + symbolCode ans`. -/
noncomputable def oracleID (B : ℕ) (v : FiniteCfg k Bool State) (ans : Option Bool) : ℕ :=
  3 * vertexID B v + symbolCode ans

theorem oracleID_lt {B : ℕ} {v : FiniteCfg k Bool State} (hf : Fits B (registers v))
    (ans : Option Bool) : oracleID B v ans < 3 * vertexBound (k := k) B := by
  have hv := vertexID_lt hf; have ha := symbolCode_lt ans; unfold oracleID; omega

theorem oracleID_div_three (B : ℕ) (v : FiniteCfg k Bool State) (ans : Option Bool) :
    oracleID B v ans / 3 = vertexID B v := by
  have ha := symbolCode_lt ans; unfold oracleID; omega

theorem oracleID_mod_three (B : ℕ) (v : FiniteCfg k Bool State) (ans : Option Bool) :
    oracleID B v ans % 3 = symbolCode ans := by
  have ha := symbolCode_lt ans; unfold oracleID; omega

theorem oracleID_injective {B : ℕ} {v₁ v₂ : FiniteCfg k Bool State}
    {ans₁ ans₂ : Option Bool} (hinput : v₁.input = v₂.input)
    (h1 : MultiTapeNTM.outputClass v₁.output = v₁.output)
    (h2 : MultiTapeNTM.outputClass v₂.output = v₂.output)
    (hf1 : Fits B (registers v₁)) (hf2 : Fits B (registers v₂))
    (h : oracleID B v₁ ans₁ = oracleID B v₂ ans₂) :
    v₁ = v₂ ∧ ans₁ = ans₂ := by
  have hv : vertexID B v₁ = vertexID B v₂ := by
    rw [← oracleID_div_three B v₁ ans₁, ← oracleID_div_three B v₂ ans₂, h]
  have ha : symbolCode ans₁ = symbolCode ans₂ := by
    rw [← oracleID_mod_three B v₁ ans₁, ← oracleID_mod_three B v₂ ans₂, h]
  exact ⟨vertexID_injective hinput h1 h2 hf1 hf2 hv, symbolCode_injective ha⟩

/-- Oracle view representation: `v` represents `cfg.tapes`, `answer = ans.toList`, `answerPos = 0`,
and `v.output` is already canonicalized (`outputClass`). -/
structure OracleViewRep {w : List Bool} (v : FiniteCfg k Bool State) (ans : Option Bool)
    (cfg : MultiTapeMachine.Config k Bool State Unit w) : Prop where
  tapes : MultiTapeNTM.ViewRep v cfg.tapes
  canon : MultiTapeNTM.outputClass v.output = v.output
  answer : (cfg.channels ()).answer = ans.toList
  answerPos : (cfg.channels ()).answerPos = 0

omit [Fintype State] in
theorem OracleViewRep.answerSymbols {w : List Bool} {v : FiniteCfg k Bool State}
    {ans : Option Bool} {cfg : MultiTapeMachine.Config k Bool State Unit w}
    (h : OracleViewRep v ans cfg) : cfg.answerSymbols = fun _ => ans := by
  funext ⟨⟩
  simp only [Config.answerSymbols, Channel.answerSymbol, h.answerPos, le_refl, ↓reduceIte,
    Int.toNat_zero, h.answer]
  cases ans <;> rfl

omit [Fintype State] in
theorem OracleViewRep.eq_of_rep {w : List Bool} {v₁ v₂ : FiniteCfg k Bool State}
    {ans : Option Bool} {cfg : MultiTapeMachine.Config k Bool State Unit w}
    (h1 : OracleViewRep v₁ ans cfg) (h2 : OracleViewRep v₂ ans cfg) : v₁ = v₂ := by
  have hi : v₁.input = v₂.input := h1.tapes.input.trans h2.tapes.input.symm
  have hs : v₁.state = v₂.state := h1.tapes.state.trans h2.tapes.state.symm
  have hp : v₁.inputPos.val = v₂.inputPos.val := h1.tapes.inputPos.trans h2.tapes.inputPos.symm
  have hw : v₁.workTapes = v₂.workTapes := funext fun i =>
    Cslib.Turing.BiTape.ext ((h1.tapes.workTapes i).head.trans (h2.tapes.workTapes i).head.symm)
      (Cslib.Turing.StackTape.equivListBlank.injective (_root_.Turing.ListBlank.ext fun n => by
        simpa [Cslib.Turing.StackTape.nth_equivListBlank, Cslib.Turing.BiTape.read] using
          (h1.tapes.workTapes i (Int.negSucc n)).trans (h2.tapes.workTapes i (Int.negSucc n)).symm))
      (Cslib.Turing.StackTape.equivListBlank.injective (_root_.Turing.ListBlank.ext fun n => by
        simpa [Cslib.Turing.StackTape.nth_equivListBlank, Cslib.Turing.BiTape.read] using
          (h1.tapes.workTapes i (Int.ofNat (n + 1))).trans
            (h2.tapes.workTapes i (Int.ofNat (n + 1))).symm))
  have ho : v₁.output = v₂.output := by
    rw [← h1.canon, ← h2.canon, h1.tapes.output, h2.tapes.output]
  cases v₁; cases v₂; simp only at hi hs hp hw ho
  subst hi hs hw ho
  congr 1; exact Fin.ext hp

omit [Fintype State] in
theorem oracleViewRep_init (M : MultiTapeMachine k Bool State Unit Set) (w : List Bool) :
    OracleViewRep (FiniteCfg.init M.initial w) none (M.initialConfig w) :=
  ⟨⟨rfl, rfl, rfl, fun _ => Cslib.Turing.BiTape.represents_nil _, rfl⟩, rfl, rfl, rfl⟩

omit [Fintype State] in
theorem OracleViewRep.step {w : List Bool} {v : FiniteCfg k Bool State}
    {ans : Option Bool} {cfg : MultiTapeMachine.Config k Bool State Unit w}
    (h : OracleViewRep v ans cfg) (action : Turing.Action k Bool State)
    (qsym : Unit → Option Bool) (amov : Unit → SignType) (ham : amov () = 0) :
    OracleViewRep (v.step action).summarizeOutput ans (cfg.step action qsym amov) :=
  ⟨h.tapes.step action, by simp [FiniteCfg.summarizeOutput, MultiTapeNTM.outputClass],
    h.answer, by simp [Config.step, h.answerPos, ham]⟩

omit [Fintype State] in
theorem OracleViewRep.receive {w : List Bool} {v : FiniteCfg k Bool State}
    {ans : Option Bool} {cfg : MultiTapeMachine.Config k Bool State Unit w}
    (h : OracleViewRep v ans cfg) (nxt : State) (b : Bool) :
    OracleViewRep { v with state := some nxt } (some b) (cfg.receive () nxt [b]) :=
  ⟨⟨h.tapes.input, rfl, h.tapes.inputPos, h.tapes.workTapes, h.tapes.output⟩,
    h.canon, by simp [Config.receive], by simp [Config.receive]⟩

theorem registers_withState (v : FiniteCfg k Bool State) (nxt : State) :
    registers { v with state := some nxt } =
      Function.update (registers v) .control (stateCode (some nxt)) := by
  funext r; cases r <;> simp [registers]

theorem fits_withState {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State}
    (hf : Fits (radix (radixExponent State c) w.length) (registers v)) (nxt : State) :
    Fits (radix (radixExponent State c) w.length) (registers { v with state := some nxt }) := by
  intro r
  rw [registers_withState]
  by_cases hr : r = .control
  · subst hr
    simp only [Function.update_self, stateCode]
    exact (Fintype.equivFin (Option State) (some nxt)).isLt.trans
      (Nat.lt_of_succ_lt (card_succ_lt_radix c w.length))
  · simpa [Function.update, hr] using hf r

end Cslib.Complexity.NLOracleInternal
