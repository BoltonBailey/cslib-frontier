/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SSP.Concrete
import CslibFrontier.Crypto.Protocols.SSP.Hybrid
import CslibFrontier.Crypto.Protocols.SSP.PPT
import CslibFrontier.Crypto.Protocols.UC.Impossibility.CommitmentConcrete
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

set_option linter.privateModule false

/-!
# State-separating proofs and concrete push-lower tests
-/

/-!
## Tests for the state-separating proofs package calculus

The closed package `bitPkg b` answers every query with the bit `b`; the adversary `askBit` queries
it once and outputs the reply, so it tells `bitPkg true` from `bitPkg false` with advantage `1`
(`advantage_askBit`). Against `m` independent sessions of `bitPkg b`, the adversary `askSession j`
reaches the session `j` and again sees `b` (`eval_run_askSession`), so the hybrid bound
`advantage_parFin_le_sum` splits the multi-session advantage `1` into single-session advantages
whose sum is at least `1`. With a global package, two forwarding sessions `Machine.id` reach the
global package `bitPkg true`, while two sessions of `falsePkg` answer `false` without consulting
it; the global hybrid bound `advantage_globalWorld_le_sum` then splits the advantage `1` of
`askGlobal` into single-session advantages in the presence of the global package. A mutable global
counter `counterPkg` further verifies that session `0`, session `1`, and direct global queries
share a single state (`advantage_askSharedCounter`).
-/

namespace CslibFrontierTests.Crypto.SSP

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SSP
open Cslib.Crypto.Protocols.UC (Machine)
open scoped NNReal

/-- The interface with a single query, answered by a bit. -/
abbrev bitSpec : Unit → Type := fun _ => Bool

/-- The closed package answering every query with the bit `b`. -/
def bitPkg (b : Bool) : Machine OracleSpec.empty bitSpec where
  State := Unit
  init := pure ()
  handle _ := pure b

/-- Query the package once and output its reply. -/
def askBit : ProbOracleComp bitSpec Bool :=
  ProbOracleComp.query (spec := bitSpec) ()

/-- Mapping a distribution to a constant gives the point mass at that constant. -/
private theorem pmf_map_fun_const {α β : Type} (p : PMF α) (b : β) :
    PMF.map (fun _ => b) p = PMF.pure b :=
  PMF.map_const p b

/-- An activation that returns `a` without touching the state, applied to the state `s`. -/
private theorem stateT_pure_apply {σ α : Type} {m : Type → Type} [Monad m] (a : α) (s : σ) :
    (pure a : StateT σ m α) s = pure (a, s) :=
  rfl

/-- `askBit` sees the bit of the package. -/
theorem eval_run_askBit (b : Bool) : ((bitPkg b).run askBit).eval = PMF.pure b := by
  simp [Machine.run, Machine.link, askBit, bitPkg]

/-- `askBit` tells the two packages apart with certainty. -/
theorem advantage_askBit : advantage askBit (bitPkg true) (bitPkg false) = 1 := by
  rw [advantage, Experiment.advantage, eval_run_askBit, eval_run_askBit,
    Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-- Query the session `j` once and output its reply. -/
def askSession {m : ℕ} (j : Fin m) : ProbOracleComp (sessionSpec m bitSpec) Bool :=
  ProbOracleComp.query (spec := sessionSpec m bitSpec) (j, ())

/-- Every session of `bitPkg b` answers with `b`. -/
theorem eval_run_askSession {m : ℕ} (b : Bool) (j : Fin m) :
    ((parFin fun _ : Fin m => bitPkg b).run (askSession j)).eval = PMF.pure b := by
  simp [Machine.run, Machine.link, askSession, parFin_handle, bitPkg, pmf_map_fun_const]

/-- `askSession 0` tells two sessions of `bitPkg true` from two of `bitPkg false` with
certainty. -/
theorem advantage_askSession :
    advantage (askSession 0) (parFin fun _ : Fin 2 => bitPkg true)
      (parFin fun _ => bitPkg false) = 1 := by
  rw [advantage, Experiment.advantage, eval_run_askSession, eval_run_askSession,
    Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-- The multi-session hybrid bound splits the advantage `1` of `askSession 0` between the
single-session distinguishers of its two hops. -/
example : (1 : ℝ≥0) ≤ ∑ j : Fin 2, advantage
    (hybridDistinguisher (fun _ => bitPkg true) (fun _ => bitPkg false) (askSession 0) j)
    (bitPkg true) (bitPkg false) :=
  advantage_askSession.symm.trans_le (advantage_parFin_le_sum _ _ _)

/-- The session package that answers `false` without consulting the global package. -/
def falsePkg : Machine bitSpec bitSpec where
  State := Unit
  init := pure ()
  handle _ := pure false

/-- Query the session `0` of two sessions sharing a global package and output its reply. -/
def askGlobal : ProbOracleComp (sessionSpec 2 bitSpec ⊕ₒ bitSpec) Bool :=
  ProbOracleComp.query (spec := sessionSpec 2 bitSpec ⊕ₒ bitSpec) (Sum.inl (0, ()))

/-- The forwarding sessions reach the global package, which answers `true`. -/
theorem eval_run_askGlobal_id :
    ((globalWorld (fun _ : Fin 2 => Machine.id bitSpec) (bitPkg true)).run askGlobal).eval =
      PMF.pure true := by
  rw [globalWorld, Machine.run_comp]
  simp [Machine.run, Machine.link, askGlobal, par, parFin, prodOfDep, parFinDep, Machine.id,
    bitPkg, StateT.run, stateT_pure_apply]

/-- The sessions of `falsePkg` answer `false` without consulting the global package. -/
theorem eval_run_askGlobal_false :
    ((globalWorld (fun _ : Fin 2 => falsePkg) (bitPkg true)).run askGlobal).eval =
      PMF.pure false := by
  rw [globalWorld, Machine.run_comp]
  simp [Machine.run, Machine.link, askGlobal, par, parFin, prodOfDep, parFinDep, falsePkg,
    bitPkg, StateT.run, pmf_map_fun_const, PMF.bind_const]

/-- `askGlobal` tells the forwarding sessions from the sessions of `falsePkg` with certainty. -/
theorem advantage_askGlobal :
    advantage askGlobal (globalWorld (fun _ : Fin 2 => Machine.id bitSpec) (bitPkg true))
      (globalWorld (fun _ => falsePkg) (bitPkg true)) = 1 := by
  rw [advantage, Experiment.advantage, eval_run_askGlobal_id, eval_run_askGlobal_false,
    Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-- The global hybrid bound splits the advantage `1` of `askGlobal` between the single-session
distinguishers of its two hops, to each of which the global package port is available (exercised
directly below by `askSharedCounter`). -/
example : (1 : ℝ≥0) ≤ ∑ j : Fin 2, advantage
    (globalDistinguisher (fun _ => Machine.id bitSpec) (fun _ => falsePkg) askGlobal j)
    (eucWorld (Machine.id bitSpec) (bitPkg true)) (eucWorld falsePkg (bitPkg true)) :=
  advantage_askGlobal.symm.trans_le (advantage_globalWorld_le_sum _ _ _ _)

/-! ### Shared mutable global state across direct and multi-session queries -/

/-- Oracle interface for a mutable counter returning its pre-increment value. -/
abbrev counterSpec : Unit → Type := fun _ => ℕ

/-- Global mutable counter starting at `0`: each query returns the current count and increments
it by `1`. -/
def counterPkg : Machine OracleSpec.empty counterSpec where
  State := ℕ
  init := pure 0
  handle _ s := pure (s, s + 1)

/-- Session package that ignores the global counter and always returns `0`. -/
def zeroCounterPkg : Machine counterSpec counterSpec where
  State := Unit
  init := pure ()
  handle _ := pure 0

/-- Distinguisher querying session `0`, session `1`, and the global counter directly in sequence,
checking that all three observe the single shared counter incrementing `0, 1, 2`. -/
def askSharedCounter : ProbOracleComp (sessionSpec 2 counterSpec ⊕ₒ counterSpec) Bool := do
  let c₀ ← ProbOracleComp.query
    (spec := sessionSpec 2 counterSpec ⊕ₒ counterSpec) (Sum.inl (0, ()))
  let c₁ ← ProbOracleComp.query
    (spec := sessionSpec 2 counterSpec ⊕ₒ counterSpec) (Sum.inl (1, ()))
  let c₂ ← ProbOracleComp.query
    (spec := sessionSpec 2 counterSpec ⊕ₒ counterSpec) (Sum.inr ())
  pure (decide (c₀ = 0 ∧ c₁ = 1 ∧ c₂ = 2))

/-- Forwarding sessions and direct queries share one mutable `counterPkg`, observing `0, 1, 2`. -/
theorem eval_run_askSharedCounter_id :
    ((globalWorld (fun _ : Fin 2 => Machine.id counterSpec) counterPkg).run askSharedCounter).eval =
      PMF.pure true := by
  rw [globalWorld, Machine.run_comp]
  simp [Machine.run, Machine.link, askSharedCounter, par, parFin, prodOfDep, parFinDep, Machine.id,
    counterPkg, StateT.run]

/-- When sessions ignore `counterPkg` (`zeroCounterPkg`), session `1` sees `0 ≠ 1` and the direct
query sees `0 ≠ 2`, so `askSharedCounter` outputs `false`. -/
theorem eval_run_askSharedCounter_zero :
    ((globalWorld (fun _ : Fin 2 => zeroCounterPkg) counterPkg).run askSharedCounter).eval =
      PMF.pure false := by
  rw [globalWorld, Machine.run_comp]
  simp [Machine.run, Machine.link, askSharedCounter, par, parFin, prodOfDep, parFinDep,
    zeroCounterPkg, counterPkg, StateT.run, pmf_map_fun_const, PMF.bind_const]

/-- `askSharedCounter` separates shared-counter forwarding sessions from `zeroCounterPkg` with
advantage `1`, exercising both sessions and direct global access in one run. -/
theorem advantage_askSharedCounter :
    advantage askSharedCounter
      (globalWorld (fun _ : Fin 2 => Machine.id counterSpec) counterPkg)
      (globalWorld (fun _ => zeroCounterPkg) counterPkg) = 1 := by
  rw [advantage, Experiment.advantage, eval_run_askSharedCounter_id,
    eval_run_askSharedCounter_zero, Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-- The global hybrid bound splits the advantage `1` of `askSharedCounter` across the two
single-session hops sharing `counterPkg`. -/
example : (1 : ℝ≥0) ≤ ∑ j : Fin 2, advantage
    (globalDistinguisher (fun _ => Machine.id counterSpec) (fun _ => zeroCounterPkg)
      askSharedCounter j)
    (eucWorld (Machine.id counterSpec) counterPkg) (eucWorld zeroCounterPkg counterPkg) :=
  advantage_askSharedCounter.symm.trans_le (advantage_globalWorld_le_sum _ _ _ _)

/-! ### Heterogeneous dependent sessions (`parFinDep` and `advantage_parFinDep_le_sum`) -/

/-- Query types for two heterogeneous sessions: session `0` takes `Option Bool`, session `1` takes
`Option ℕ`. -/
abbrev hetQuery : Fin 2 → Type
  | 0 => Option Bool
  | 1 => Option ℕ

/-- Response types for two heterogeneous sessions: session `0` returns `Bool`, session `1` returns
`ℕ`. -/
abbrev hetSpec : (j : Fin 2) → hetQuery j → Type
  | 0, _ => Bool
  | 1, _ => ℕ

/-- Stateful boolean cell for session `0`: `some b` writes `b`, `none` reads the current state. -/
def boolCellPkg : Machine OracleSpec.empty (hetSpec 0) where
  State := Bool
  init := pure false
  handle
    | some b, _ => pure (b, b)
    | none, s => pure (s, s)

/-- Constant boolean package returning `false` on every query. -/
def constBoolPkg : Machine OracleSpec.empty (hetSpec 0) where
  State := Unit
  init := pure ()
  handle _ s := pure (false, s)

/-- Stateful additive counter for session `1`: `some d` adds `d`, `none` reads the current sum. -/
def addCellPkg : Machine OracleSpec.empty (hetSpec 1) where
  State := ℕ
  init := pure 10
  handle
    | some d, s => pure (s + d, s + d)
    | none, s => pure (s, s)

/-- Constant additive package returning `10` on every query. -/
def constAddPkg : Machine OracleSpec.empty (hetSpec 1) where
  State := Unit
  init := pure ()
  handle _ s := pure (10, s)

/-- Heterogeneous real session family `(boolCellPkg, addCellPkg)`. -/
def hetRealPkg : (j : Fin 2) → Machine OracleSpec.empty (hetSpec j)
  | 0 => boolCellPkg
  | 1 => addCellPkg

/-- Heterogeneous constant baseline `(constBoolPkg, constAddPkg)`. -/
def hetConstPkg : (j : Fin 2) → Machine OracleSpec.empty (hetSpec j)
  | 0 => constBoolPkg
  | 1 => constAddPkg

/-- Boundary witness issuing repeated interleaved queries across sessions `0` (`Option Bool → Bool`)
and `1` (`Option ℕ → ℕ`), verifying that mutating session `0` leaves session `1` at `10`, mutating
session `1` leaves session `0` at `true`, and both updated states persist across subsequent
reads. -/
def askHetInterleaved : ProbOracleComp (depSessionSpec hetSpec) Bool := do
  let b₀ ← ProbOracleComp.query (spec := depSessionSpec hetSpec) ⟨0, some true⟩
  let n₀ ← ProbOracleComp.query (spec := depSessionSpec hetSpec) ⟨1, none⟩
  let n₁ ← ProbOracleComp.query (spec := depSessionSpec hetSpec) ⟨1, some 5⟩
  let b₁ ← ProbOracleComp.query (spec := depSessionSpec hetSpec) ⟨0, none⟩
  let n₂ ← ProbOracleComp.query (spec := depSessionSpec hetSpec) ⟨1, none⟩
  pure (decide (b₀ = true ∧ n₀ = 10 ∧ n₁ = 15 ∧ b₁ = true ∧ n₂ = 15))

/-- Against `parFinDep hetRealPkg`, interleaved writes and reads observe `(true, 10, 15, true, 15)`
with certainty. -/
theorem eval_run_askHetInterleaved_real :
    ((parFinDep hetRealPkg).run askHetInterleaved).eval = PMF.pure true := by
  simp [Machine.run, Machine.link, askHetInterleaved, hetRealPkg, boolCellPkg, addCellPkg,
    parFinDep, OracleComp.pi, StateT.run, Function.update_of_ne]

/-- Against `parFinDep hetConstPkg`, the constant packages return `false` and `10`, so
`askHetInterleaved` outputs `false`. -/
theorem eval_run_askHetInterleaved_const :
    ((parFinDep hetConstPkg).run askHetInterleaved).eval = PMF.pure false := by
  simp [Machine.run, Machine.link, askHetInterleaved, hetConstPkg, constBoolPkg, constAddPkg,
    parFinDep, OracleComp.pi, StateT.run]

/-- `askHetInterleaved` distinguishes `(boolCellPkg, addCellPkg)` from `(constBoolPkg, constAddPkg)`
with advantage `1`. -/
theorem advantage_askHetInterleaved :
    advantage askHetInterleaved (parFinDep hetRealPkg) (parFinDep hetConstPkg) = 1 := by
  rw [advantage, Experiment.advantage, eval_run_askHetInterleaved_real,
    eval_run_askHetInterleaved_const, Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-- The heterogeneous hybrid bound splits the advantage `1` of `askHetInterleaved` across the two
differently typed sessions. -/
example : (1 : ℝ≥0) ≤ ∑ j : Fin 2, advantage
    (hybridDistinguisherDep hetRealPkg hetConstPkg askHetInterleaved j)
    (hetRealPkg j) (hetConstPkg j) :=
  advantage_askHetInterleaved.symm.trans_le (advantage_parFinDep_le_sum _ _ _)

end CslibFrontierTests.Crypto.SSP

/-!
## Concrete-Security Tests for `SSP` and Plain UC Bit Commitment

Exercises numerical parameters and non-vacuity of the remaining concrete-security statements:

1. **`SSP.Concrete` & `SSP.Hybrid`:** lazy `SSP.parFinLazy` bound over infinite `SID = ℕ` at budget
   `b = 10` (`advantage_parFinLazy_le_of_isQueryBounded`, error `11 / 2 ^ 128 < 1`, independent of
   `|SID|`), eager `SSP.parFin` bound for `m = 4`, `t = 2`, `qA = 10`
   (`ssp_parFin_const_indistinguishableWithin_queries`, error `436 / 2 ^ 128 < 1`), and global-setup
   `SSP.globalWorld` bound for `m = 3`, `t = 2`, `qA = 4`
   (`ssp_globalWorld_const_indistinguishableWithin_queries`, error `117 / 2 ^ 128 < 1`).
2. **`UC.Impossibility.CommitmentConcrete`:** applying
   `acceptProb_add_le_of_indistinguishableWithin` directly to a trivial `0`-call plain-model scheme
   refutes joint `{1}`/`{0}` `Game.IndistinguishableWithin` at asymmetric errors `1 / 8` (`C = {1}`)
   and `1 / 4` (`C = {0}`), yielding `2 ≤ 7 / 4`.
-/
namespace CslibFrontierTests.Crypto.SSPPushLowerConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.SSP
open scoped NNReal

/-! ### 1. `SSP.Concrete`: `parFinLazy` (`(b + 1) * ε`), `parFin`, and `globalWorld` -/

example {ιE : Type} {E : ιE → Type} (real₀ ideal₀ : Machine OracleSpec.empty E)
    (hreal : real₀.IsBounded 1) (hideal : ideal₀.IsBounded 1)
    (hsec : ∀ D : ProbOracleComp E Bool, OracleComp.IsQueryBounded D 142 →
      advantage D real₀ ideal₀ ≤ 1 / (2 : ℝ≥0) ^ 128)
    {prog : ProbOracleComp (dynSessionSpec ℕ E) Bool} (hprog : OracleComp.IsQueryBounded prog 10) :
    advantage prog (parFinLazy fun _ : ℕ => real₀) (parFinLazy fun _ : ℕ => ideal₀) ≤
      11 / (2 : ℝ≥0) ^ 128 := by
  refine (advantage_parFinLazy_le_of_isQueryBounded (SID := ℕ) hreal hideal hsec hprog).trans_eq ?_
  rw [mul_one_div]
  norm_num

example {ιE : Type} {E : ιE → Type} (real₀ ideal₀ : Machine OracleSpec.empty E)
    (hreal : real₀.IsBounded 2) (hideal : ideal₀.IsBounded 2)
    (hε : Game.IndistinguishableWithin (fun D _ => (real₀.run D).eval)
      (fun D _ => (ideal₀.run D).eval) (fun _ q D => OracleComp.IsQueryBounded D q)
      (fun _ q => (q : ℝ≥0) / (2 : ℝ≥0) ^ 128))
    {A : ProbOracleComp (sessionSpec 4 E) Bool} (hA : OracleComp.IsQueryBounded A 10) :
    advantage A (parFin fun _ : Fin 4 => real₀) (parFin fun _ : Fin 4 => ideal₀) ≤
      436 / (2 : ℝ≥0) ^ 128 := by
  refine (ssp_parFin_const_indistinguishableWithin_queries (m := 4) (fun _ => hreal)
    (fun _ => hideal) hε 0 10 A hA).trans_eq ?_
  push_cast
  norm_num

example {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (real₀ ideal₀ : Machine I E) (G : Machine OracleSpec.empty I)
    (hreal : real₀.IsBounded 2) (hideal : ideal₀.IsBounded 2)
    (hε : Game.IndistinguishableWithin (fun D _ => ((eucWorld real₀ G).run D).eval)
      (fun D _ => ((eucWorld ideal₀ G).run D).eval)
      (fun _ q D => OracleComp.IsQueryBounded D q) (fun _ q => (q : ℝ≥0) / (2 : ℝ≥0) ^ 128))
    {A : ProbOracleComp (sessionSpec 3 E ⊕ₒ I) Bool} (hA : OracleComp.IsQueryBounded A 4) :
    advantage A (globalWorld (fun _ : Fin 3 => real₀) G)
        (globalWorld (fun _ : Fin 3 => ideal₀) G) ≤
      117 / (2 : ℝ≥0) ^ 128 := by
  refine (ssp_globalWorld_const_indistinguishableWithin_queries (m := 3) (fun _ => hreal)
    (fun _ => hideal) hε 0 4 A hA).trans_eq ?_
  push_cast
  norm_num

/-! ### 2. `UC.Impossibility.CommitmentConcrete`: direct plain-model trade-off refutation -/

private def trivialPlainCom : PlainCommitmentScheme Bool Bool where
  commit _ b := pure (b, b)
  verify _ c o := pure (if c = o then some o else none)

private theorem trivialPlainCom_acceptProb (κ : ℕ) (b : Bool) :
    trivialPlainCom.acceptProb κ b = 1 := by
  simp [PlainCommitmentScheme.acceptProb, PlainCommitmentScheme.acceptGame, trivialPlainCom,
    ProbComp.eval_pure, Game.succProbability]

example (S₁ S₀ : PlainCommitmentSim Bool Bool) {tS : ℕ} (κ : ℕ) (z : List Bool)
    (hS : (S₁ κ {1}).IsBounded tS)
    (h1 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ Bool Bool))
        (RoutedNetR CommitmentOutput (PlainNetR Bool Bool))) κ' =>
        (exec trivialPlainCom.toProtocol (dummyAdversary 2 _ _) {1} Z κ' z).eval)
      (fun Z κ' => (exec fcom.toProtocol S₁ {1} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) (fun _ _ => (1 / 8 : ℝ≥0)))
    (h0 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ Bool Bool))
        (RoutedNetR CommitmentOutput (PlainNetR Bool Bool))) κ' =>
        (exec trivialPlainCom.toProtocol (dummyAdversary 2 _ _) {0} Z κ' z).eval)
      (fun Z κ' => (exec fcom.toProtocol S₀ {0} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) (fun _ _ => (1 / 4 : ℝ≥0))) :
    False := by
  have hle := acceptProb_add_le_of_indistinguishableWithin (scheme := trivialPlainCom)
    (S₁ := S₁) (S₀ := S₀) (κ := κ) (pV := 0) (tS := tS) z
    (fun _ _ => OracleComp.IsCostBounded.pure _ 0) hS h1 h0
  rw [trivialPlainCom_acceptProb, trivialPlainCom_acceptProb, ← NNReal.coe_le_coe] at hle
  push_cast at hle
  norm_num at hle

end CslibFrontierTests.Crypto.SSPPushLowerConcrete

/-!
## Strict-PPT Multi-Session SSP Hybrid Tests (`SSP.PPT`)

External `module`-import non-vacuity and boundary witnesses exercising `depSessionInterface`,
`sessionInterface`, `Package.IsPPT`, `Package.IsReplyBounded`, `Distinguisher.IsPPT`, all three
direct efficiency certificates (`isPPT_hybridDistinguisherDep`, `isPPT_hybridDistinguisher`,
`isPPT_globalDistinguisher`), and all three asymptotic computational hybrid theorems
(`negligible_advantage_parFinDep_of_isPPT`, `negligible_advantage_parFin_of_isPPT`,
`negligible_advantage_globalWorld_of_isPPT`) on concrete stateful packages and
auxiliary-input-reading distinguishers.
-/
namespace CslibFrontierTests.Crypto.SSPPPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.SSP
open Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.SSP
open scoped NNReal

private def bitPort : WordPort Unit Bool where
  query := encUnit
  queryDecoder := Decoder.unit
  reply := encBool
  replyDecoder := Decoder.bool

private def bitInterface : WordInterface bitSpec :=
  WordInterface.net bitPort

private def boolCellPort : WordPort (Option Bool) Bool where
  query := encSilentOption encBool
  queryDecoder := Decoder.option Decoder.bool
  reply := encBool
  replyDecoder := Decoder.bool

private def addCellPort : WordPort (Option ℕ) ℕ where
  query := encSilentOption encNat
  queryDecoder := Decoder.option Decoder.nat
  reply := encNat
  replyDecoder := Decoder.nat

private def hetInterface : (j : Fin 2) → WordInterface (hetSpec j)
  | 0 => WordInterface.net boolCellPort
  | 1 => WordInterface.net addCellPort

/-- Boundary witness (`m = 0`): empty-arity session interfaces elaborate with zero sessions. -/
example : WordInterface (depSessionSpec (m := 0) (ι := Fin.elim0) (E := fun j => j.elim0)) :=
  depSessionInterface fun j => j.elim0

example : WordInterface (sessionSpec 0 bitSpec) :=
  sessionInterface 0 bitInterface

private def boolWordCodec : WordCodec Bool where
  enc := encBool
  decode := Decoder.bool.decode
  decode_enc := Decoder.bool.decode_enc

private def unitWordCodec : WordCodec Unit where
  enc := encUnit
  decode := Decoder.unit.decode
  decode_enc := Decoder.unit.decode_enc

private theorem isPPT_constBitPkg (b : Bool) :
    Package.IsPPT (fun _ => bitPkg b) WordInterface.empty bitInterface := by
  refine ⟨{
    codec := fun _ _ => unitWordCodec
    init := by
      simp only [bitPkg, unitWordCodec, map_pure]
      realize_ppt
    normalize := by
      have _ := Decoder.unit.computableInPolyTime
      realize_ppt [unitWordCodec]
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    handle := by
      have hconst : IsOraclePPTOn (Operation := WordInterface.empty.Channel)
          (encHandlerCall (encPPTParam 0) (encFinite bitInterface.Channel) encBits)
          (encProd encBits encBits)
          (fun _ => pure (encBool b, encUnit ())) := by
        unfold encHandlerCall
        realize_ppt
      exact hconst.congr fun _ _ _ _ => by
        simp only [wordHandle, bitPkg, bitInterface, bitPort, WordInterface.net, unitWordCodec,
          StateT.run, ProbOracleComp.lowerWith]
        rfl
    preserve := fun p req s res hres => by
      supp_cases hres [wordHandle, bitPkg, unitWordCodec, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_pure]
      exact Nat.le_add_right _ _ }⟩

private theorem isReplyBounded_constBitPkg (b : Bool) :
    Package.IsReplyBounded (fun _ => bitPkg b) WordInterface.empty bitInterface := by
  refine ⟨fun _ => 1, PolyBounded.const 1, fun p q s x hx => ?_⟩
  supp_cases hx [bitPkg, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
  simp [bitInterface, WordInterface.net, bitPort]

private theorem isPPT_falsePkg :
    Package.IsPPT (fun _ => falsePkg) bitInterface bitInterface := by
  refine ⟨{
    codec := fun _ _ => unitWordCodec
    init := by
      simp only [falsePkg, unitWordCodec, map_pure]
      realize_ppt
    normalize := by
      have _ := Decoder.unit.computableInPolyTime
      realize_ppt [unitWordCodec]
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    handle := by
      have hconst : IsOraclePPTOn (Operation := bitInterface.Channel)
          (encHandlerCall (encPPTParam 0) (encFinite bitInterface.Channel) encBits)
          (encProd encBits encBits)
          (fun _ => pure (encBool false, encUnit ())) := by
        unfold encHandlerCall
        realize_ppt
      exact hconst.congr fun _ _ _ _ => by
        simp only [wordHandle, falsePkg, bitInterface, bitPort, WordInterface.net, unitWordCodec,
          StateT.run, ProbOracleComp.lowerWith]
        rfl
    preserve := fun p req s res hres => by
      supp_cases hres [wordHandle, falsePkg, unitWordCodec, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_pure]
      exact Nat.le_add_right _ _ }⟩

private theorem isReplyBounded_falsePkg :
    Package.IsReplyBounded (fun _ => falsePkg) bitInterface bitInterface := by
  refine ⟨fun _ => 1, PolyBounded.const 1, fun p q s x hx => ?_⟩
  supp_cases hx [falsePkg, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
  simp [bitInterface, WordInterface.net, bitPort]

/-- Concrete stateful strict-PPT witness for `boolCellPkg` (writes `some b`, reads `none`). -/
private theorem isPPT_boolCellPkg :
    Package.IsPPT (fun _ => boolCellPkg) WordInterface.empty (hetInterface 0) := by
  refine ⟨{
    codec := fun _ _ => boolWordCodec
    init := by
      simp only [boolCellPkg, boolWordCodec, map_pure]
      realize_ppt
    normalize := by
      have _ := Decoder.bool.computableInPolyTime
      realize_ppt [boolWordCodec]
    growth := fun _ _ => 1
    growth_poly := PolyBounded.const 1
    handle := by
      have _ := boolCellPort.queryDecoder.computableInPolyTime
      have _ := Decoder.bool.computableInPolyTime
      let step (x : PPTParam 0 × ((hetInterface 0).Channel × List Bool) × List Bool) :
          List Bool × List Bool :=
        let next := (boolCellPort.queryDecoder.decode x.2.1.2).getD (Decoder.bool.decode x.2.2)
        (encBool next, encBool next)
      have hstep : ComputableInPolyTime step
          (encHandlerCall (encPPTParam 0) (encFinite (hetInterface 0).Channel) encBits)
          (encProd encBits encBits) := by
        unfold encHandlerCall step
        realize_ppt
      refine (hstep.isPPTOn.isOraclePPTOn (Operation := WordInterface.empty.Channel)).congr
        fun x _ _ _ => ?_
      dsimp only [wordHandle, boolCellPkg, hetInterface, boolCellPort, WordInterface.net,
        boolWordCodec, step, StateT.run]
      cases Decoder.bool.option.decode x.2.1.2 <;>
        simp [ProbOracleComp.lowerWith, ProbOracleComp.sample_pure]
    preserve := fun p req s res hres => by
      dsimp only [wordHandle, hetInterface, WordInterface.net, boolCellPort, boolCellPkg,
        boolWordCodec, StateT.run] at hres
      cases hq : Decoder.bool.option.decode req.2 <;>
        (rw [hq] at hres
         supp_cases hres [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
         simp [encBool_apply]) }⟩

private theorem isReplyBounded_boolCellPkg :
    Package.IsReplyBounded (fun _ => boolCellPkg) WordInterface.empty (hetInterface 0) := by
  refine ⟨fun _ => 1, PolyBounded.const 1, fun p q s x hx => ?_⟩
  change Bool at s
  cases q <;>
    (supp_cases hx [boolCellPkg, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
     simp [hetInterface, WordInterface.net, boolCellPort, encBool_apply])

private theorem isPPT_constBoolPkg :
    Package.IsPPT (fun _ => constBoolPkg) WordInterface.empty (hetInterface 0) := by
  refine ⟨{
    codec := fun _ _ => unitWordCodec
    init := by
      simp only [constBoolPkg, unitWordCodec, map_pure]
      realize_ppt
    normalize := by
      have _ := Decoder.unit.computableInPolyTime
      realize_ppt [unitWordCodec]
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    handle := by
      have hconst : IsOraclePPTOn (Operation := WordInterface.empty.Channel)
          (encHandlerCall (encPPTParam 0) (encFinite (hetInterface 0).Channel) encBits)
          (encProd encBits encBits)
          (fun _ => pure (encBool false, encUnit ())) := by
        unfold encHandlerCall
        realize_ppt
      exact hconst.congr fun _ _ _ _ => by
        simp only [wordHandle, constBoolPkg, hetInterface, boolCellPort, WordInterface.net,
          unitWordCodec, StateT.run, ProbOracleComp.lowerWith]
        rfl
    preserve := fun p req s res hres => by
      supp_cases hres [wordHandle, constBoolPkg, unitWordCodec, StateT.run,
        ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact Nat.le_add_right _ _ }⟩

private theorem isReplyBounded_constBoolPkg :
    Package.IsReplyBounded (fun _ => constBoolPkg) WordInterface.empty (hetInterface 0) := by
  refine ⟨fun _ => 1, PolyBounded.const 1, fun p q s x hx => ?_⟩
  supp_cases hx [constBoolPkg, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
  simp [hetInterface, WordInterface.net, boolCellPort]

private theorem isPPT_constAddPkg :
    Package.IsPPT (fun _ => constAddPkg) WordInterface.empty (hetInterface 1) := by
  refine ⟨{
    codec := fun _ _ => unitWordCodec
    init := by
      simp only [constAddPkg, unitWordCodec, map_pure]
      realize_ppt
    normalize := by
      have _ := Decoder.unit.computableInPolyTime
      realize_ppt [unitWordCodec]
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    handle := by
      have hconst : IsOraclePPTOn (Operation := WordInterface.empty.Channel)
          (encHandlerCall (encPPTParam 0) (encFinite (hetInterface 1).Channel) encBits)
          (encProd encBits encBits)
          (fun _ => pure (encNat 10, encUnit ())) := by
        unfold encHandlerCall
        realize_ppt
      exact hconst.congr fun _ _ _ _ => by
        simp only [wordHandle, constAddPkg, hetInterface, addCellPort, WordInterface.net,
          unitWordCodec, StateT.run, ProbOracleComp.lowerWith]
        rfl
    preserve := fun p req s res hres => by
      supp_cases hres [wordHandle, constAddPkg, unitWordCodec, StateT.run,
        ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact Nat.le_add_right _ _ }⟩

private theorem isReplyBounded_constAddPkg :
    Package.IsReplyBounded (fun _ => constAddPkg) WordInterface.empty (hetInterface 1) := by
  refine ⟨fun _ => (encNat 10).length, PolyBounded.const _, fun p q s x hx => ?_⟩
  supp_cases hx [constAddPkg, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
  exact le_rfl

/-- Non-constant, auxiliary-input-reading 2-session distinguisher over `sessionSpec 2 bitSpec`. -/
private def auxSessionDist : Distinguisher (sessionSpec 2 bitSpec) := fun _ z => do
  let b₀ ← ProbOracleComp.query (spec := sessionSpec 2 bitSpec) (0, ())
  let b₁ ← ProbOracleComp.query (spec := sessionSpec 2 bitSpec) (1, ())
  pure (xor b₀ (b₁ && z.headD false))

private theorem isPPT_auxSessionDist :
    auxSessionDist.IsPPT (sessionInterface 2 bitInterface) := by
  have _ := Decoder.bool.computableInPolyTime
  have hq0 : IsOraclePPTOn (Operation := (sessionInterface 2 bitInterface).Channel)
      encEnvParam encBool fun e =>
        Decoder.bool.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (((0 : Fin 2), ()), encUnit ())) := by
    realize_ppt
  have hq1 : IsOraclePPTOn (Operation := (sessionInterface 2 bitInterface).Channel)
      (encProd encEnvParam encBool) encBool fun p =>
        Decoder.bool.decode <$> (List.take p.1.replyBound <$>
          ProbOracleComp.query (((1 : Fin 2), ()), encUnit ())) := by
    realize_ppt
  have hseq : IsOraclePPTOn (Operation := (sessionInterface 2 bitInterface).Channel)
      encEnvParam (encProd encBool encBool) (fun e => do
        let b₀ ← Decoder.bool.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (((0 : Fin 2), ()), encUnit ()))
        let b₁ ← Decoder.bool.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (((1 : Fin 2), ()), encUnit ()))
        pure (b₀, b₁)) :=
    hq0.bind_with
      (second := fun e b₀ => (b₀, ·) <$> (Decoder.bool.decode <$> (List.take e.replyBound <$>
        ProbOracleComp.query (((1 : Fin 2), ()), encUnit ()))))
      (hq1.map_with (f := fun p b₁ => (p.2, b₁)) (by realize_ppt))
  refine (hseq.map_with (f := fun e res => xor res.1 (res.2 && e.aux.headD false))
    (by realize_ppt)).congr fun e _ _ _ => ?_
  simp only [auxSessionDist, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    sessionInterface, bitInterface, WordInterface.net, bitPort]
  rfl

/-- Non-constant, auxiliary-input-reading heterogeneous 2-session distinguisher writing `z.headD` to
session `0` (`Option Bool → Bool`) and reading session `1` (`Option ℕ → ℕ`). -/
private def auxDepDist : Distinguisher (depSessionSpec hetSpec) := fun _ z => do
  let b ← ProbOracleComp.query (spec := depSessionSpec hetSpec) ⟨0, some (z.headD false)⟩
  let n ← ProbOracleComp.query (spec := depSessionSpec hetSpec) ⟨1, none⟩
  pure (b && decide (n = 10))

private theorem isPPT_auxDepDist :
    auxDepDist.IsPPT (depSessionInterface hetInterface) := by
  have _ := Decoder.bool.computableInPolyTime
  have _ := Decoder.nat.computableInPolyTime
  have hq0 : IsOraclePPTOn (Operation := (depSessionInterface hetInterface).Channel)
      encEnvParam encBool fun e =>
        Decoder.bool.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query
            (⟨(0 : Fin 2), ()⟩, encSilentOption encBool (some (e.aux.headD false)))) := by
    realize_ppt
  have hq1 : IsOraclePPTOn (Operation := (depSessionInterface hetInterface).Channel)
      (encProd encEnvParam encBool) encNat fun p =>
        Decoder.nat.decode <$> (List.take p.1.replyBound <$>
          ProbOracleComp.query (⟨(1 : Fin 2), ()⟩, encSilentOption encNat none)) := by
    realize_ppt
  have hseq : IsOraclePPTOn (Operation := (depSessionInterface hetInterface).Channel)
      encEnvParam (encProd encBool encNat) (fun e => do
        let b ← Decoder.bool.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query
            (⟨(0 : Fin 2), ()⟩, encSilentOption encBool (some (e.aux.headD false))))
        let n ← Decoder.nat.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (⟨(1 : Fin 2), ()⟩, encSilentOption encNat none))
        pure (b, n)) :=
    hq0.bind_with
      (second := fun e b => (b, ·) <$> (Decoder.nat.decode <$> (List.take e.replyBound <$>
        ProbOracleComp.query (⟨(1 : Fin 2), ()⟩, encSilentOption encNat none))))
      (hq1.map_with (f := fun p n => (p.2, n)) (by realize_ppt))
  refine (hseq.map_with (f := fun _ res => res.1 && decide (res.2 = 10))
    (by realize_ppt)).congr fun e _ _ _ => ?_
  simp only [auxDepDist, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    depSessionInterface, hetInterface, WordInterface.net, boolCellPort, addCellPort]
  rfl

/-- Non-constant, auxiliary-input-reading global-setup distinguisher querying session `0` and the
global port directly. -/
private def auxGlobalDist : Distinguisher (sessionSpec 2 bitSpec ⊕ₒ bitSpec) := fun _ z => do
  let b₀ ← ProbOracleComp.query (spec := sessionSpec 2 bitSpec ⊕ₒ bitSpec) (.inl (0, ()))
  let g ← ProbOracleComp.query (spec := sessionSpec 2 bitSpec ⊕ₒ bitSpec) (.inr ())
  pure (xor b₀ (g && z.headD false))

private theorem isPPT_auxGlobalDist :
    auxGlobalDist.IsPPT ((sessionInterface 2 bitInterface).sum bitInterface) := by
  have _ := Decoder.bool.computableInPolyTime
  have hq0 : IsOraclePPTOn
      (Operation := ((sessionInterface 2 bitInterface).sum bitInterface).Channel)
      encEnvParam encBool fun e =>
        Decoder.bool.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (.inl ((0 : Fin 2), ()), encUnit ())) := by
    realize_ppt
  have hqG : IsOraclePPTOn
      (Operation := ((sessionInterface 2 bitInterface).sum bitInterface).Channel)
      (encProd encEnvParam encBool) encBool fun p =>
        Decoder.bool.decode <$> (List.take p.1.replyBound <$>
          ProbOracleComp.query (.inr (), encUnit ())) := by
    realize_ppt
  have hseq : IsOraclePPTOn
      (Operation := ((sessionInterface 2 bitInterface).sum bitInterface).Channel)
      encEnvParam (encProd encBool encBool) (fun e => do
        let b₀ ← Decoder.bool.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (.inl ((0 : Fin 2), ()), encUnit ()))
        let g ← Decoder.bool.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (.inr (), encUnit ()))
        pure (b₀, g)) :=
    hq0.bind_with
      (second := fun e b₀ => (b₀, ·) <$> (Decoder.bool.decode <$> (List.take e.replyBound <$>
        ProbOracleComp.query (.inr (), encUnit ()))))
      (hqG.map_with (f := fun p g => (p.2, g)) (by realize_ppt))
  refine (hseq.map_with (f := fun e res => xor res.1 (res.2 && e.aux.headD false))
    (by realize_ppt)).congr fun e _ _ _ => ?_
  simp only [auxGlobalDist, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    WordInterface.sum, sessionInterface, bitInterface, WordInterface.net, bitPort,
    Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
  rfl

private def hetRealPPT : (j : Fin 2) → Package OracleSpec.empty (hetSpec j)
  | 0 => fun _ => boolCellPkg
  | 1 => fun _ => constAddPkg

private def hetIdealPPT : (j : Fin 2) → Package OracleSpec.empty (hetSpec j)
  | 0 => fun _ => constBoolPkg
  | 1 => fun _ => constAddPkg

/-- Direct instantiation of `isPPT_hybridDistinguisherDep` on a stateful heterogeneous family and
auxiliary-input-reading distinguisher (both hops `j₀ = 0` and `j₀ = 1`). -/
example (j₀ : Fin 2) :
    Distinguisher.IsPPT
      (fun κ z => hybridDistinguisherDep (fun j => hetRealPPT j κ) (fun j => hetIdealPPT j κ)
        (auxDepDist κ z) j₀) (hetInterface j₀) :=
  isPPT_hybridDistinguisherDep j₀
    (fun j _ => by fin_cases j <;> [exact isPPT_boolCellPkg; exact isPPT_constAddPkg])
    (fun j _ => by
      fin_cases j <;> [exact isReplyBounded_boolCellPkg; exact isReplyBounded_constAddPkg])
    (fun j _ => by fin_cases j <;> [exact isPPT_constBoolPkg; exact isPPT_constAddPkg])
    (fun j _ => by
      fin_cases j <;> [exact isReplyBounded_constBoolPkg; exact isReplyBounded_constAddPkg])
    isPPT_auxDepDist

/-- Boundary sharpening witness (`m = 1, j₀ = 0`): `isPPT_hybridDistinguisherDep` requires zero
PPT or reply-boundedness hypotheses on the forwarded session `0`. -/
example (real₀ ideal₀ : Package OracleSpec.empty bitSpec)
    (A : Distinguisher (depSessionSpec fun _ : Fin 1 => bitSpec))
    (hA : A.IsPPT (depSessionInterface fun _ : Fin 1 => bitInterface)) :
    Distinguisher.IsPPT
      (fun κ z => hybridDistinguisherDep (E := fun _ : Fin 1 => bitSpec)
        (fun _ => real₀ κ) (fun _ => ideal₀ κ) (A κ z) 0) bitInterface :=
  isPPT_hybridDistinguisherDep 0
    (fun j hj => absurd (Fin.eq_zero j) (ne_of_gt hj))
    (fun j hj => absurd (Fin.eq_zero j) (ne_of_gt hj))
    (fun j hj => absurd hj (Fin.not_lt_zero j))
    (fun j hj => absurd hj (Fin.not_lt_zero j))
    hA

/-- Direct instantiation of `isPPT_hybridDistinguisher` on `auxSessionDist` across both hops. -/
example (j₀ : Fin 2) :
    Distinguisher.IsPPT
      (fun κ z => hybridDistinguisher (fun _ => bitPkg true) (fun _ => bitPkg false)
        (auxSessionDist κ z) j₀) bitInterface :=
  isPPT_hybridDistinguisher j₀
    (fun _ _ => isPPT_constBitPkg true) (fun _ _ => isReplyBounded_constBitPkg true)
    (fun _ _ => isPPT_constBitPkg false) (fun _ _ => isReplyBounded_constBitPkg false)
    isPPT_auxSessionDist

/-- Direct instantiation of `isPPT_globalDistinguisher` on `auxGlobalDist` with forwarding
sessions `Machine.id bitSpec` vs `falsePkg`. -/
example (j₀ : Fin 2) :
    Distinguisher.IsPPT
      (fun κ z => globalDistinguisher (fun _ => Machine.id bitSpec) (fun _ => falsePkg)
        (auxGlobalDist κ z) j₀) (bitInterface.sum bitInterface) :=
  isPPT_globalDistinguisher j₀
    (fun _ _ => Machine.isPPTFamily_id bitInterface)
    (fun _ _ => Machine.isReplyBounded_id bitInterface)
    (fun _ _ => isPPT_falsePkg) (fun _ _ => isReplyBounded_falsePkg)
    isPPT_auxGlobalDist

/-- Non-vacuous instantiation of `negligible_advantage_parFinDep_of_isPPT` on identical stateful
heterogeneous sessions (`boolCellPkg, constAddPkg`). -/
example (z : ℕ → List Bool) :
    Negligible (fun κ => advantage (auxDepDist κ (z κ))
      (parFinDep fun j => hetRealPPT j κ) (parFinDep fun j => hetRealPPT j κ)) :=
  negligible_advantage_parFinDep_of_isPPT
    (fun j => by fin_cases j <;> [exact isPPT_boolCellPkg; exact isPPT_constAddPkg])
    (fun j => by
      fin_cases j <;> [exact isReplyBounded_boolCellPkg; exact isReplyBounded_constAddPkg])
    (fun j => by fin_cases j <;> [exact isPPT_boolCellPkg; exact isPPT_constAddPkg])
    (fun j => by
      fin_cases j <;> [exact isReplyBounded_boolCellPkg; exact isReplyBounded_constAddPkg])
    isPPT_auxDepDist
    (fun _ _ _ => by simp [negligible_zero])

/-- Non-vacuous instantiation of `negligible_advantage_parFin_of_isPPT` on `auxSessionDist`. -/
example (z : ℕ → List Bool) :
    Negligible (fun κ => advantage (auxSessionDist κ (z κ))
      (parFin fun _ : Fin 2 => bitPkg true) (parFin fun _ : Fin 2 => bitPkg true)) :=
  negligible_advantage_parFin_of_isPPT
    (fun _ => isPPT_constBitPkg true) (fun _ => isReplyBounded_constBitPkg true)
    (fun _ => isPPT_constBitPkg true) (fun _ => isReplyBounded_constBitPkg true)
    isPPT_auxSessionDist
    (fun _ _ _ => by simp [negligible_zero])

/-- Non-vacuous instantiation of `negligible_advantage_globalWorld_of_isPPT` with an arbitrary
uncertified global setup package `G` (requiring zero efficiency hypotheses on `G`). -/
example (G : Package OracleSpec.empty bitSpec) (z : ℕ → List Bool) :
    Negligible (fun κ => advantage (auxGlobalDist κ (z κ))
      (globalWorld (fun _ : Fin 2 => Machine.id bitSpec) (G κ))
      (globalWorld (fun _ : Fin 2 => Machine.id bitSpec) (G κ))) :=
  negligible_advantage_globalWorld_of_isPPT G
    (fun _ => Machine.isPPTFamily_id bitInterface)
    (fun _ => Machine.isReplyBounded_id bitInterface)
    (fun _ => Machine.isPPTFamily_id bitInterface)
    (fun _ => Machine.isReplyBounded_id bitInterface)
    isPPT_auxGlobalDist
    (fun _ _ _ => by simp [negligible_zero])

/-- Contrast witness: distinguishing `bitPkg true` from `bitPkg false` is NOT negligible, confirming
the multi-session conclusion fails when single-session security fails. -/
example : ¬ Negligible (fun _ => advantage (askSession 0)
    (parFin fun _ : Fin 2 => bitPkg true) (parFin fun _ : Fin 2 => bitPkg false)) := by
  rw [show (fun _ : ℕ => advantage (askSession 0)
      (parFin fun _ : Fin 2 => bitPkg true) (parFin fun _ : Fin 2 => bitPkg false)) =
      fun _ => (1 : ℝ≥0) from funext fun _ => advantage_askSession]
  intro h
  have h0 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ≥0)) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using h 0
  have h10 : (1 : ℝ≥0) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  exact one_ne_zero h10

/-! ### Reply-cap positive and doubling-global negative witnesses -/

/-- Positive witness: `negligible_advantage_globalWorld_of_isPPT_of_isReplyBounded` instantiates
directly on a reply-bounded global setup `bitPkg true` with `ReplyCapOn`-guarded `hsingle`. -/
example (z : ℕ → List Bool) :
    Negligible (fun κ => Protocols.SSP.advantage (auxGlobalDist κ (z κ))
      (globalWorld (fun _ : Fin 2 => Machine.id bitSpec) (bitPkg true))
      (globalWorld (fun _ : Fin 2 => Machine.id bitSpec) (bitPkg true))) :=
  negligible_advantage_globalWorld_of_isPPT_of_isReplyBounded (fun _ => bitPkg true)
    (isReplyBounded_constBitPkg true)
    (fun _ => Machine.isPPTFamily_id bitInterface)
    (fun _ => Machine.isReplyBounded_id bitInterface)
    (fun _ => Machine.isPPTFamily_id bitInterface)
    (fun _ => Machine.isReplyBounded_id bitInterface)
    isPPT_auxGlobalDist
    (fun _ _ _ _ _ => by simp [negligible_zero])

private def wordInterface : WordInterface (fun _ : List Bool => List Bool) :=
  WordInterface.net ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private def wordCheckInterface : WordInterface (fun _ : List Bool => Bool) :=
  WordInterface.net ⟨encBits, Decoder.bits, encBool, Decoder.bool⟩

/-- Stateless doubling global package returning `w ++ w` on query `w`. -/
private def doublePkg : Machine OracleSpec.empty (fun _ : List Bool => List Bool) where
  State := Unit
  init := pure ()
  handle w := pure (w ++ w)

/-- Distinguisher querying the global bitstring port once on `[true]`. -/
private def askOnceDouble :
    Distinguisher (sessionSpec 2 (fun _ : List Bool => List Bool) ⊕ₒ
      (fun _ : List Bool => List Bool)) := fun _ _ =>
  (fun w => w.headD false) <$>
    ProbOracleComp.query
      (spec := sessionSpec 2 (fun _ : List Bool => List Bool) ⊕ₒ (fun _ : List Bool => List Bool))
      (.inr [true])

private theorem isPPT_askOnceDouble :
    askOnceDouble.IsPPT ((sessionInterface 2 wordInterface).sum wordInterface) := by
  have _ := Decoder.bits.computableInPolyTime
  have hq : IsOraclePPTOn
      (Operation := ((sessionInterface 2 wordInterface).sum wordInterface).Channel)
      encEnvParam encBits fun e =>
        Decoder.bits.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (.inr (), [true])) := by
    realize_ppt
  refine (hq.map_with (f := fun _ w => w.headD false) (by realize_ppt)).congr fun e _ _ _ => ?_
  simp only [askOnceDouble, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.sum,
    sessionInterface, wordInterface, WordInterface.net,
    Sum.map_inr, Sum.elim_inr, encBits_apply]
  rfl

/-- Positive `ReplyCapOn` witness: even for the non-reply-bounded `doublePkg`, a distinguisher
whose reachable global queries fit a constant cap (`cap = 2`) satisfies
`negligible_advantage_globalWorld_of_isPPT_of_reachable`. -/
example (z : ℕ → List Bool) :
    Negligible (fun κ => Protocols.SSP.advantage (askOnceDouble κ (z κ))
      (globalWorld (fun _ : Fin 2 => Machine.id (fun _ : List Bool => List Bool)) doublePkg)
      (globalWorld (fun _ : Fin 2 => Machine.id (fun _ : List Bool => List Bool)) doublePkg)) := by
  refine negligible_advantage_globalWorld_of_isPPT_of_reachable (fun _ => doublePkg)
    (fun _ => Machine.isPPTFamily_id wordInterface)
    (fun _ => Machine.isReplyBounded_id wordInterface)
    (fun _ => Machine.isPPTFamily_id wordInterface)
    (fun _ => Machine.isReplyBounded_id wordInterface)
    isPPT_askOnceDouble ?_ (fun _ _ _ _ _ => by simp [negligible_zero])
  intro k
  refine ⟨fun _ => 2, by realize_ppt, fun e State oracle sO sG _ => ?_⟩
  have hlink :
      (par (parFin (Game.hybridFamily
        (fun _ : Fin 2 => Machine.id (fun _ : List Bool => List Bool))
        (fun _ : Fin 2 => Machine.id (fun _ : List Bool => List Bool)) k.val))
        (Machine.id (fun _ : List Bool => List Bool))).link
        (askOnceDouble e.secParam e.aux) =
      (ProbOracleComp.query (spec := fun _ : List Bool => List Bool) [true] >>=
        fun w => pure (w.headD false)) := by
    have hhf : Game.hybridFamily
        (fun _ : Fin 2 => Machine.id (fun _ : List Bool => List Bool))
        (fun _ : Fin 2 => Machine.id (fun _ : List Bool => List Bool)) k.val =
        fun _ => Machine.id (fun _ : List Bool => List Bool) := by
      funext j; simp [Game.hybridFamily]
    rw [hhf]
    simp [Machine.link, askOnceDouble, par, parFin, parFinDep, prodOfDep, Machine.id,
      OracleComp.pi, Machine.runFrom_map, Machine.runFrom_query, StateT.run, bind_pure_comp]
  dsimp only
  rw [hlink]
  exact RepliesFitOn.query_of_run_eq_pure [true] sG sG rfl
    (by simp [wordInterface, WordInterface.net]) (.pure _ sG sO)

private def lenEventReal :
    Package (fun _ : List Bool => List Bool) (fun _ : List Bool => Bool) := fun κ =>
  ⟨Unit, pure (), fun w => pure (decide (2 ^ κ ≤ w.length))⟩

private def lenEventIdeal :
    Package (fun _ : List Bool => List Bool) (fun _ : List Bool => Bool) := fun _ =>
  ⟨Unit, pure (), fun _ => pure false⟩

private theorem two_pow_le_iff_lt_encNat_length (κ n : ℕ) :
    2 ^ κ ≤ n ↔ κ < (encNat n).length := by
  rw [length_encNat_eq_size, ← not_le, Nat.size_le, not_lt]

private theorem isPPT_lenEventReal :
    lenEventReal.IsPPT wordInterface wordCheckInterface := by
  refine ⟨{
    codec := fun _ _ => unitWordCodec
    init := by simp only [lenEventReal, unitWordCodec, map_pure]; realize_ppt
    normalize := by have _ := Decoder.unit.computableInPolyTime; realize_ppt [unitWordCodec]
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    handle := by
      have _ := Decoder.bits.computableInPolyTime
      let step (x : PPTParam 0 × (wordCheckInterface.Channel × List Bool) × List Bool) :
          List Bool × List Bool :=
        (encBool (decide (x.1.secParam < (encNat (Decoder.bits.decode x.2.1.2).length).length)),
          encUnit ())
      have hstep : ComputableInPolyTime step
          (encHandlerCall (encPPTParam 0) (encFinite wordCheckInterface.Channel) encBits)
          (encProd encBits encBits) := by
        unfold encHandlerCall step; realize_ppt
      refine (hstep.isPPTOn.isOraclePPTOn (Operation := wordInterface.Channel)).congr
        fun x _ _ _ => ?_
      simp only [wordHandle, lenEventReal, wordCheckInterface, WordInterface.net,
        unitWordCodec, step, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.sample_pure,
        two_pow_le_iff_lt_encNat_length]
      rfl
    preserve := fun p req s res hres => by
      supp_cases hres [wordHandle, lenEventReal, unitWordCodec, StateT.run,
        ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact Nat.le_add_right _ _ }⟩

private theorem isReplyBounded_lenEvent (f : ℕ → List Bool → Bool) :
    Package.IsReplyBounded
      (fun κ => (⟨Unit, pure (), fun w => pure (f κ w)⟩ :
        Machine (fun _ : List Bool => List Bool) (fun _ : List Bool => Bool)))
      wordInterface wordCheckInterface := by
  refine ⟨fun _ => 1, PolyBounded.const 1, fun p q s x hx => ?_⟩
  supp_cases hx [StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
  simp [wordCheckInterface, WordInterface.net, encBool_apply]

/-- Distinguisher iterating the global port `κ` times from `[true]` and forwarding the result to
the session port: `Distinguisher.IsPPT` under `replyBound`-truncated lowering, yet synthesizing a
`2 ^ κ`-bit word under untruncated `eucWorld _ doublePkg`. -/
private def doubleDist :
    Distinguisher ((fun _ : List Bool => Bool) ⊕ₒ (fun _ : List Bool => List Bool)) := fun κ _ => do
  let w ← OracleComp.iterate κ
    (fun w => ProbOracleComp.query
      (spec := (fun _ : List Bool => Bool) ⊕ₒ (fun _ : List Bool => List Bool)) (.inr w)) [true]
  ProbOracleComp.query
    (spec := (fun _ : List Bool => Bool) ⊕ₒ (fun _ : List Bool => List Bool)) (.inl w)

private theorem lowerWith_double_iterate (e : EnvParam) (n : ℕ) (w : List Bool) :
    ProbOracleComp.lowerWith (wordCheckInterface.sum wordInterface) e.replyBound
      (OracleComp.iterate n
        (fun u => ProbOracleComp.query
          (spec := (fun _ : List Bool => Bool) ⊕ₒ (fun _ : List Bool => List Bool)) (.inr u)) w) =
      OracleComp.iterate n
        (fun u => Decoder.bits.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (.inr (), encBits u))) w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.iterate_succ_bind, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind]
    have hq : ProbOracleComp.simulate
        ((wordCheckInterface.sum wordInterface).lowerQuery e.replyBound)
        (ProbOracleComp.query
          (spec := (fun _ : List Bool => Bool) ⊕ₒ (fun _ : List Bool => List Bool)) (.inr w)) =
        Decoder.bits.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (.inr (), encBits w)) := by
      simp only [ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.sum,
        wordCheckInterface, wordInterface, WordInterface.net, Sum.map_inr, Sum.elim_inr]
      rfl
    rw [hq]
    exact congrArg (_ >>= ·) (funext ih)

private theorem isPPT_doubleDist :
    doubleDist.IsPPT (wordCheckInterface.sum wordInterface) := by
  have _ := Decoder.bits.computableInPolyTime
  have _ := Decoder.bool.computableInPolyTime
  let step (e : EnvParam) (w : List Bool) :
      FunctionOracleComp (wordCheckInterface.sum wordInterface).Channel (List Bool) :=
    Decoder.bits.decode <$> (List.take e.replyBound <$>
      ProbOracleComp.query (.inr (), encBits w))
  have hstep : IsOraclePPTOn
      (Operation := (wordCheckInterface.sum wordInterface).Channel)
      (encProd encEnvParam encBits) encBits (fun p => step p.1 p.2) := by
    unfold step; realize_ppt
  have hgrowth_poly : PolyBounded (fun e : EnvParam => (encEnvParam e).length)
      (fun e : EnvParam => e.replyBound) :=
    ((by realize_ppt : ComputableInPolyTime (fun e : EnvParam => e.replyBound)
      encEnvParam encUnary).polyBounded_length).mono fun e =>
        (List.length_replicate (n := e.replyBound) (a := true)).ge
  have hloop : IsOraclePPTOn
      (Operation := (wordCheckInterface.sum wordInterface).Channel)
      encEnvParam encBits (fun e => OracleComp.iterate e.secParam (step e) [true]) :=
    IsOraclePPTOn.iterateWith_of_bounded_growth
      (by realize_ppt) (by realize_ppt) hstep hgrowth_poly
      fun e w next hnext => by
        supp_cases hnext [step] with ⟨_, ⟨raw, -, rfl⟩, rfl⟩
        simp only [encBits_apply, Decoder.bits, id_eq]
        exact (List.length_take_le e.replyBound raw).trans (Nat.le_add_left _ _)
  have hcheck : IsOraclePPTOn
      (Operation := (wordCheckInterface.sum wordInterface).Channel)
      (encProd encEnvParam encBits) encBool fun p =>
        Decoder.bool.decode <$> (List.take p.1.replyBound <$>
          ProbOracleComp.query (.inl (), encBits p.2)) := by
    realize_ppt
  refine (hloop.bind_with (second := fun e w =>
      Decoder.bool.decode <$> (List.take e.replyBound <$>
        ProbOracleComp.query (.inl (), encBits w))) hcheck).congr fun e _ _ _ => ?_
  rw [doubleDist, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
  have hloop_eq : ProbOracleComp.simulate
      ((wordCheckInterface.sum wordInterface).lowerQuery e.replyBound)
      (OracleComp.iterate e.secParam
        (fun w => ProbOracleComp.query
          (spec := (fun _ : List Bool => Bool) ⊕ₒ (fun _ : List Bool => List Bool)) (.inr w))
        [true]) =
      OracleComp.iterate e.secParam (step e) [true] :=
    lowerWith_double_iterate e e.secParam [true]
  rw [hloop_eq]
  simp only [ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.sum,
    wordCheckInterface, wordInterface, WordInterface.net, Sum.map_inl, Sum.elim_inl]
  rfl

private theorem runFrom_eucWorld_double_iterate
    (Q : Machine (fun _ : List Bool => List Bool) (fun _ : List Bool => Bool))
    (s : (eucWorld Q doublePkg).State) (n : ℕ) (w : List Bool) :
    (eucWorld Q doublePkg).runFrom
      (OracleComp.iterate n
        (fun u => ProbOracleComp.query
          (spec := (fun _ : List Bool => Bool) ⊕ₒ (fun _ : List Bool => List Bool)) (.inr u)) w)
      s = pure (Nat.iterate (fun u => u ++ u) n w, s) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [OracleComp.iterate_succ_bind, Machine.runFrom_bind, Machine.runFrom_query]
    have hq : ((eucWorld Q doublePkg).handle (.inr w)).run s = pure (w ++ w, s) := by
      rcases s with ⟨⟨sQ, u⟩, sG⟩
      cases u; cases sG
      simp only [eucWorld, Machine.comp, par, Machine.id, doublePkg, StateT.run,
        Machine.runFrom_map, Functor.map_map]
      rfl
    rw [hq, pure_bind, ih (w ++ w), Function.iterate_succ_apply]

private theorem eval_run_eucWorld_double_lenEvent {f : List Bool → Bool} (κ : ℕ) (z : List Bool) :
    ((eucWorld
        (⟨Unit, pure (), fun w => pure (f w)⟩ :
          Machine (fun _ : List Bool => List Bool) (fun _ : List Bool => Bool))
        doublePkg).run (doubleDist κ z)).eval =
      PMF.pure (f (Nat.iterate (fun u => u ++ u) κ [true])) := by
  let Q : Machine (fun _ : List Bool => List Bool) (fun _ : List Bool => Bool) :=
    ⟨Unit, pure (), fun w => pure (f w)⟩
  let s₀ : (eucWorld Q doublePkg).State := (((), PUnit.unit), ())
  have hinit : (eucWorld Q doublePkg).init = pure s₀ := by
    simp only [eucWorld, Machine.comp_init, par, Machine.id, Q, doublePkg, pure_bind]
    rfl
  have hq : ∀ w, ((eucWorld Q doublePkg).handle (.inl w)).run s₀ = pure (f w, s₀) := fun w => by
    simp only [eucWorld, Machine.comp, par, Machine.id, Q, doublePkg, s₀, StateT.run,
      Machine.runFrom_map, Equiv.prodAssoc]
    rfl
  have hrun : (eucWorld Q doublePkg).run (doubleDist κ z) =
      pure (f (Nat.iterate (fun u => u ++ u) κ [true])) := by
    rw [Machine.run, Machine.link, hinit, ProbOracleComp.sample_pure, pure_bind, doubleDist,
      Machine.runFrom_bind, runFrom_eucWorld_double_iterate Q s₀ κ [true], pure_bind,
      Machine.runFrom_query, hq]
    rfl
  rw [hrun, ProbComp.eval_pure]

/-- Negative witness: `doubleDist` is `Distinguisher.IsPPT`, both session packages are
reply-bounded (`lenEventReal` is also strict PPT), yet under untruncated `eucWorld _ doublePkg`,
`doubleDist` distinguishes the `2 ^ κ`-length event with advantage `1` for every `κ`. -/
example (z : ℕ → List Bool) :
    doubleDist.IsPPT (wordCheckInterface.sum wordInterface) ∧
      lenEventReal.IsPPT wordInterface wordCheckInterface ∧
      lenEventReal.IsReplyBounded wordInterface wordCheckInterface ∧
      lenEventIdeal.IsReplyBounded wordInterface wordCheckInterface ∧
      ¬ Negligible (fun κ => Protocols.SSP.advantage (doubleDist κ (z κ))
        (eucWorld (lenEventReal κ) doublePkg) (eucWorld (lenEventIdeal κ) doublePkg)) := by
  refine ⟨isPPT_doubleDist, isPPT_lenEventReal,
    isReplyBounded_lenEvent fun κ w => decide (2 ^ κ ≤ w.length),
    isReplyBounded_lenEvent fun _ _ => false, fun h => ?_⟩
  have hlenAll : ∀ (n : ℕ) (w : List Bool),
      (Nat.iterate (fun u => u ++ u) n w).length = 2 ^ n * w.length := fun n => by
    induction n with
    | zero => intro w; simp
    | succ n ih => intro w; rw [Function.iterate_succ_apply, ih, List.length_append, pow_succ]; ring
  have hadv : ∀ κ, Protocols.SSP.advantage (doubleDist κ (z κ))
      (eucWorld (lenEventReal κ) doublePkg) (eucWorld (lenEventIdeal κ) doublePkg) = 1 :=
    fun κ => by
      have hR := eval_run_eucWorld_double_lenEvent
        (f := fun w => decide (2 ^ κ ≤ w.length)) κ (z κ)
      have hI := eval_run_eucWorld_double_lenEvent (f := fun _ => false) κ (z κ)
      have hlen : (Nat.iterate (fun u => u ++ u) κ [true]).length = 2 ^ κ := by
        simpa using hlenAll κ [true]
      simp only [hlen, le_rfl, decide_true] at hR
      rw [Protocols.SSP.advantage, Experiment.advantage, lenEventReal, lenEventIdeal, hR, hI,
        Game.advantage_pure_false]
      simp [Game.succProbability, PMF.pure_apply]
  rw [show (fun κ => Protocols.SSP.advantage (doubleDist κ (z κ))
      (eucWorld (lenEventReal κ) doublePkg) (eucWorld (lenEventIdeal κ) doublePkg)) =
      fun _ => (1 : ℝ≥0) from funext hadv] at h
  have h0 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ≥0)) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using h 0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

end CslibFrontierTests.Crypto.SSPPPT
