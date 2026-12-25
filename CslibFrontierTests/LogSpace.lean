/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.LogSpace.Oracle
import CslibFrontier.Computability.Complexity.Classes.Space.Nondeterministic.DeterministicTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Tactic.LogSpace

/-! Logarithmic space regression witnesses: `logspace` tactic composition, a nondeterministic
machine with a looping branch, `coreCode` collision boundary, BFS on concrete graphs, and
relativized `NL` oracle closure (`NL^O = NL`, `NL^{NL} = NL`). -/

namespace CslibFrontierTests.LogSpace

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### `logspace` tactic composition with a local certificate -/

private def oddOnes (word : List Bool) : Bool := word.foldl (fun b x => b ^^ x) false

private theorem computableInLogSpace_oddOnes : ComputableInLogSpace oddOnes encBits encBool := by
  obtain ⟨c, h, -⟩ := ComputableInOWithOutput.foldl_bits_finite encBool (fun b x => b ^^ x) false
  exact ⟨_, c, h.mono (fun _ => le_rfl) fun _ =>
    by simpa using Nat.le_mul_of_pos_right c (Nat.succ_pos _)⟩

attribute [local program_certificate] computableInLogSpace_oddOnes

example :
    ComputableInLogSpace (fun w => !oddOnes w) encBits encBool ∧
    ComputableInLogSpace (oddOnes ∘ fun w : List Bool => w) encBits encBool := by
  constructor <;> logspace

/-! ### Nondeterministic looping branch and `coreCode` collision boundary -/

private def acceptAction : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := some true, state := none }

private def loopAction : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := none, state := some false }

private def loopOrAccept : MultiTapeNTM 0 Bool Bool where
  q₀ := false
  Tr q _ _ action := q = false ∧ (action = acceptAction ∨ action = loopAction)

private theorem accepts_loopOrAccept (input : List Bool) : loopOrAccept.Accepts input := by
  have hstep : loopOrAccept.Step (loopOrAccept.initCfg input)
      (acceptAction.apply (loopOrAccept.initCfg input)) := ⟨acceptAction, ⟨rfl, .inl rfl⟩, rfl⟩
  refine ⟨⟨(RelSeries.singleton _ _).cons (loopOrAccept.initCfg input) hstep, rfl⟩, ?_, ?_⟩ <;>
    simp [acceptAction]

private theorem recognizesInSpace_loopOrAccept :
    loopOrAccept.RecognizesInSpace encBits Set.univ
      fun a => 0 * (Nat.log2 (encBits a).length + 1) :=
  fun a => ⟨MultiTapeNTM.runsInSpace_zero_tapes _ _ _, by simpa using accepts_loopOrAccept a⟩

-- Breadth-first search ignores the looping branch and stops in time `2 ^ O(log₂ n)`.
example : ∃ c, (Set.univ : Set (List Bool)) ∈ DTIME encBits fun n => 2 ^ (c * (Nat.log2 n + 1)) :=
  (recognizesInSpace_loopOrAccept.mem_DTIME (s := fun n => 0 * (Nat.log2 n + 1))).imp
    fun _ h => DTIME_mono (fun _ => by simp) h

-- Initial views on distinct inputs of length 1 share `coreCode`, so the input hypothesis of
-- `coreCode_injective` cannot be dropped.
example : MultiTapeNTM.coreCode (loopOrAccept.initView [true]) =
      MultiTapeNTM.coreCode (loopOrAccept.initView [false]) ∧
    loopOrAccept.initView [true] ≠ loopOrAccept.initView [false] :=
  ⟨rfl, fun h => by
    simpa [MultiTapeNTM.initView, FiniteCfg.init] using congrArg FiniteCfg.input h⟩

/-! ### Breadth-first search on concrete graphs -/

private def pathSucc (n : ℕ) : List ℕ := if n < 3 then [n + 1] else []

example :
    Reachability.search pathSucc 2 0 = [0, 1, 2] ∧
    Reachability.search pathSucc 7 0 = [0, 1, 2, 3] ∧
    Reachability.search (fun n => [(n + 1) % 3]) 5 0 = [0, 1, 2] ∧
    Reachability.search (fun _ : ℕ => []) 4 7 = [7] := by
  decide

/-- Regression witness (`#12134`): `Reachability.closingRound` returns `⊤ : ℕ∞` on an infinite ray
where BFS never closes (distinguishing it from an isolated vertex closing in `0` rounds) and `3` on
the finite 3-edge path `pathSucc`. -/
example :
    Reachability.closingRound (fun n : ℕ => [n + 1]) 0 = ⊤ ∧
    Reachability.closingRound (fun _ : ℕ => []) 7 = 0 ∧
    Reachability.closingRound pathSucc 0 = 3 := by
  refine ⟨Reachability.closingRound_eq_top_iff.mpr fun r hr => ?_,
    le_antisymm (Reachability.closingRound_le (by decide)) bot_le,
    le_antisymm (Reachability.closingRound_le (by decide)) (le_of_not_gt fun hlt => ?_)⟩
  · have hmem : r + 1 ∈ Reachability.search (fun n : ℕ => [n + 1]) r 0 := by
      have hreach : Relation.ReflTransGen (fun b c : ℕ => c ∈ [b + 1]) 0 (r + 1) := by
        induction r + 1 with
        | zero => exact .refl
        | succ k ih => exact ih.tail (List.mem_singleton_self _)
      exact (Reachability.mem_search_iff_of_closed hr).mpr hreach
    have hbound : ∀ k m, m ∈ Reachability.search (fun n : ℕ => [n + 1]) k 0 → m ≤ k := by
      intro k
      induction k with
      | zero =>
        intro m hm
        simp only [Reachability.search, Function.iterate_zero, id_eq, List.mem_singleton] at hm
        omega
      | succ k ih =>
        intro m hm
        rw [Reachability.search_succ, Reachability.mem_expand] at hm
        rcases hm with hm | ⟨b, hb, hbm⟩
        · exact Nat.le_succ_of_le (ih m hm)
        · simp only [List.mem_singleton] at hbm
          have := ih b hb
          omega
    have := hbound r (r + 1) hmem
    omega
  · have hclosed := Reachability.expand_search_closingRound (rounds := 3) (by decide :
      Reachability.expand pathSucc (Reachability.search pathSucc 3 0) =
        Reachability.search pathSucc 3 0)
    have hltNat : (Reachability.closingRound pathSucc 0).toNat < 3 := by
      have hne : Reachability.closingRound pathSucc 0 ≠ ⊤ :=
        Reachability.closingRound_ne_top (rounds := 3) (by decide)
      exact ENat.natCast_lt_natCast.mp (by rwa [ENat.natCast_toNat hne])
    generalize (Reachability.closingRound pathSucc 0).toNat = k at hclosed hltNat
    interval_cases k <;> exact absurd hclosed (by decide)

/-! ### Relativized logarithmic space (`NL^O = NL` and `NL^{NL} = NL`) -/

private def queryEmptyMachine : Turing.MultiTapeMachine 0 Bool Bool Unit Set where
  initial := false
  tr q _ _ ans :=
    match q with
    | false => {.query () true}
    | true => {.step ⟨0, Fin.elim0, some ((ans ()).getD false), none⟩ (fun _ => none) (fun _ => 0)}

private theorem queryEmptyMachine_accepts_iff (O : Set (List Bool)) (w : List Bool) :
    OracleAccepts queryEmptyMachine O w ↔ ([] : List Bool) ∈ O := by
  classical
  let cfg₀ := queryEmptyMachine.initialConfig w
  let cfg₁ := cfg₀.receive () true [decide (([] : List Bool) ∈ O)]
  let cfg₂ : Turing.MultiTapeMachine.Config 0 Bool Bool Unit w :=
    cfg₁.step ⟨0, Fin.elim0, some (decide (([] : List Bool) ∈ O)), none⟩
      (fun _ => none) (fun _ => 0)
  have hans : cfg₁.answerSymbols () = some (decide (([] : List Bool) ∈ O)) := by
    simp [cfg₁, Turing.MultiTapeMachine.Config.answerSymbols,
      Turing.MultiTapeMachine.Channel.answerSymbol, Turing.MultiTapeMachine.Config.receive]
  have hs1 : cfg₁.tapes.state = some true := rfl
  have hs01 : OracleStep queryEmptyMachine O cfg₀ cfg₁ := by
    simp only [OracleStep, cfg₀, Turing.MultiTapeMachine.initialConfig, Cfg.init,
      queryEmptyMachine, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨decide (([] : List Bool) ∈ O), by simp, rfl⟩
  have hs12 : OracleStep queryEmptyMachine O cfg₁ cfg₂ := by
    simp only [OracleStep, hs1, queryEmptyMachine, Set.mem_singleton_iff, exists_eq_left, hans]
    rfl
  constructor
  · rintro ⟨p, hhalt, hout⟩
    have h1 : ∀ j : Fin (p.toRunPath.length + 1),
        (j.val = 0 ∧ p.toRunPath j = cfg₀) ∨ (j.val = 1 ∧ p.toRunPath j = cfg₁) ∨
        (2 ≤ j.val ∧ p.toRunPath j = cfg₂) := fun ⟨j, hj⟩ => by
      induction j with
      | zero => exact .inl ⟨rfl, p.head_eq⟩
      | succ j ih =>
        have hst : OracleStep queryEmptyMachine O (p.toRunPath ⟨j, by omega⟩)
            (p.toRunPath ⟨j + 1, hj⟩) := p.toRunPath.step ⟨j, by omega⟩
        rcases ih (by omega) with ⟨h0, heq⟩ | ⟨h1', heq⟩ | ⟨h2, heq⟩
        · rw [heq] at hst
          simp only [OracleStep, cfg₀, Turing.MultiTapeMachine.initialConfig, Cfg.init,
            queryEmptyMachine, Set.mem_singleton_iff, exists_eq_left] at hst
          obtain ⟨b, hb, hnxt⟩ := hst
          have hbe : b = decide (([] : List Bool) ∈ O) := by cases b <;> simp_all
          exact .inr (.inl ⟨by dsimp only at h0 ⊢; omega, hnxt.trans (by subst hbe; rfl)⟩)
        · rw [heq] at hst
          simp only [OracleStep, hs1, queryEmptyMachine, Set.mem_singleton_iff, exists_eq_left,
            hans] at hst
          exact .inr (.inr ⟨by dsimp only at h1' ⊢; omega, hst⟩)
        · rw [heq] at hst
          simp only [OracleStep, cfg₂, Turing.MultiTapeMachine.Config.step, Action.apply] at hst
          exact .inr (.inr ⟨by dsimp only at h2 ⊢; omega, hst⟩)
    rcases h1 (Fin.last p.toRunPath.length) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · simp [OracleComputationPath.last, RelSeries.last, h, cfg₀,
        Turing.MultiTapeMachine.initialConfig, Cfg.init, Cfg.Halted] at hhalt
    · simp [OracleComputationPath.last, RelSeries.last, h, cfg₁,
        Turing.MultiTapeMachine.Config.receive, Cfg.Halted] at hhalt
    · simpa [OracleComputationPath.last, RelSeries.last, h, cfg₂, cfg₁, cfg₀,
        Turing.MultiTapeMachine.initialConfig, Cfg.init, Turing.MultiTapeMachine.Config.step,
        Turing.MultiTapeMachine.Config.receive, Action.apply] using hout
  · intro hmem
    let r1 : OracleRunPath queryEmptyMachine O w := (RelSeries.singleton _ cfg₀).snoc cfg₁ hs01
    let r2 : OracleRunPath queryEmptyMachine O w :=
      r1.snoc cfg₂ (by change OracleStep queryEmptyMachine O r1.last cfg₂
                       rw [show r1.last = cfg₁ from RelSeries.last_snoc ..]; exact hs12)
    refine ⟨⟨r2, by rw [RelSeries.head_snoc,
        show r1.head = cfg₀ from (RelSeries.head_snoc ..).trans (RelSeries.head_singleton ..)]⟩,
      by simp [OracleComputationPath.last, r2, cfg₂, Turing.MultiTapeMachine.Config.step,
        Action.apply, Cfg.Halted],
      by simp [OracleComputationPath.last, r2, cfg₂, cfg₁, cfg₀,
        Turing.MultiTapeMachine.initialConfig, Cfg.init, Turing.MultiTapeMachine.Config.step,
        Turing.MultiTapeMachine.Config.receive, Action.apply, hmem]⟩

-- Concrete positive and negative oracle-query witnesses on `queryEmptyMachine`.
example :
    OracleAccepts queryEmptyMachine {[]} [true, false] ∧
    ¬ OracleAccepts queryEmptyMachine {[true]} [true, false] := by
  simp [queryEmptyMachine_accepts_iff]

-- Concrete `NL` oracle collapse (`oddOnes`), `coNL` oracle collapse, non-vacuous self/complement
-- oracle queries for arbitrary `O`, and `NL^{NL} = NL` across distinct encodings.
example (O : Set (List Bool)) :
    let oddSet : Set (List Bool) := {w | oddOnes w = true}
    NLWithOracle oddSet encBits = NL encBits ∧
    NLWithOracle oddSetᶜ encBits = NL encBits ∧
    O ∈ NLWithOracle O encBits ∧
    Oᶜ ∈ NLWithOracle O encBits ∧
    NLWithOracle ∅ encBits = NL encBits ∧
    NLWithNLOracle encBits = NL encBits ∧
    NLWithNLOracle (encProd encBits encBool) = NL (encProd encBits encBool) := by
  have hodd : {w : List Bool | oddOnes w = true} ∈ NL encBits :=
    L_subset_NL ⟨oddOnes, computableInLogSpace_oddOnes, fun _ => Iff.rfl⟩
  have hco : ({w : List Bool | oddOnes w = true}ᶜ : Set (List Bool)) ∈ coNL encBits := by
    simpa [coNL] using hodd
  exact ⟨NLWithOracle_eq_NL hodd encBits, NLWithOracle_eq_NL_of_mem_coNL hco encBits,
    oracle_mem_NLWithOracle O, compl_oracle_mem_NLWithOracle O,
    NLWithOracle_empty encBits, NLWithNLOracle_eq_NL encBits,
    NLWithNLOracle_eq_NL (encProd encBits encBool)⟩

end CslibFrontierTests.LogSpace
