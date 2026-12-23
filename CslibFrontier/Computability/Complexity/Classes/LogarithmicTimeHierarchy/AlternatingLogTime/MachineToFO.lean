/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime.Defs
import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime.LogTimeFO
import CslibFrontier.Logics.FirstOrder.Ordered.BitArithmetic
import CslibFrontier.Logics.FirstOrder.Ordered.Division
import CslibFrontier.Tactic.FirstOrder
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Direction 1: `BoundedAltLogTime ⊆ LH` via constant-alternation packed-trace simulation

Proves `Cslib.Complexity.BoundedAltLogTime_subset_LH`: every language decided by a finite-state
`RandomAccessAltMachine` in `O(log n)` steps and `O(1)` alternations is definable in ordered
first-order logic with `BIT` (`Cslib.Complexity.LH`) [BarringtonImmermanStraubing1990],
[Immerman1999, Theorem 5.30].

An `alt`-alternation `O(log n)`-step computation is decomposed into `alt + 1` single-mode phases.
Each phase existentially or universally quantifies a `B`-word packed trace extending the previous
phase, verifying transition legality, unified work/index tape last-write consistency, and
random-access input queries in `FO(≤, BIT)`. Finitely many short lengths `2 ≤ n < N₀` are handled
by `LogTimeFO.smallWordFormula`.
-/

open FirstOrder Language Structure
open Cslib Cslib.BitString Cslib.Logic.FO.Ordered
open Cslib.Logic.WordMSO (wordLanguage wordStructure)
open Cslib.Complexity.LogTimeFO

namespace Cslib.Complexity

open RandomAccessAltMachine (stepCoins_of_halted stepCoins_append altCount_append
  acceptsWithin_mono acceptsWithin_of_halted_stepCoins acceptsWithin_iff_of_halted
  stepCoins_altCount_extend acceptsWithin_of_accept not_acceptsWithin_of_reject)

section MachineToFO

variable {k : ℕ} {State : Type}

/-! ### Unified tape indexing and packed trace representation -/

/-- Abbreviations for `FO(≤, BIT)` terms, formulas, and sentences on binary words. -/
private abbrev WordTerm (α : Type*) := (language (wordLanguage Bool)).Term α
private abbrev WordFormula (α : Type*) := (language (wordLanguage Bool)).Formula α
private abbrev WordSentence := (language (wordLanguage Bool)).Sentence

/-- Tape indices: `inl ()` is the index tape, `inr i` is work tape `i`. -/
private abbrev TapeIdx (k : ℕ) := Unit ⊕ Fin k

private def cfgTapeAt (cfg : RandomAccessAltCfg k State) : TapeIdx k → ℤ → Option Bool
  | .inl () => cfg.indexTape
  | .inr i => cfg.workTapes i

private def cfgPosAt (cfg : RandomAccessAltCfg k State) : TapeIdx k → ℤ
  | .inl () => cfg.indexPos
  | .inr i => cfg.workTapePos i

private def actWriteAt (act : RandomAccessAltAction k State) : TapeIdx k → Option Bool
  | .inl () => act.indexWrite
  | .inr i => act.workWrite i

private def actDirAt (act : RandomAccessAltAction k State) : TapeIdx k → SignType
  | .inl () => act.indexDir
  | .inr i => act.workDir i

/-- Channels stored in a packed trace of `B` words of `h` bits each. -/
private inductive TraceChan (k S : ℕ) where
  | stateBit (b : Fin S)
  | tapeMoveR (t : TapeIdx k)
  | tapeMoveL (t : TapeIdx k)
  | tapeWritePres (t : TapeIdx k)
  | tapeWriteBit (t : TapeIdx k)
  | choice
  | inPres
  | inBit
  deriving DecidableEq

private instance (k S : ℕ) : Finite (TraceChan k S) :=
  Finite.of_injective
    (fun ch : TraceChan k S => match ch with
      | .stateBit b => (Sum.inl b : Fin S ⊕ (Fin 4 × TapeIdx k) ⊕ Fin 3)
      | .tapeMoveR t => .inr (.inl (0, t)) | .tapeMoveL t => .inr (.inl (1, t))
      | .tapeWritePres t => .inr (.inl (2, t)) | .tapeWriteBit t => .inr (.inl (3, t))
      | .choice => .inr (.inr 0) | .inPres => .inr (.inr 1) | .inBit => .inr (.inr 2))
    fun x y h => by cases x <;> cases y <;> simp_all

private noncomputable instance (k S : ℕ) : Fintype (TraceChan k S) := Fintype.ofFinite _

/-- Variable type for a packed trace of `B` words per channel. -/
private abbrev TraceVar (k S B : ℕ) := TraceChan k S × Fin B

section Trace

variable {n Q S B : ℕ} {α : Type*}

private abbrev trStream (tr : TraceVar k S B → WordTerm α) (ch : TraceChan k S) :
    Fin B → WordTerm α := fun r => tr (ch, r)

private def trBit (h : ℕ) (tr : TraceVar k S B → Fin n) (ch : TraceChan k S) (s : ℕ) : Bool :=
  readPackedBit h (fun r => (tr (ch, r)).val) s

private def trOpt (h : ℕ) (tr : TraceVar k S B → Fin n) (c1 c2 : TraceChan k S) (s : ℕ) :
    Option Bool :=
  readOptBool h (fun r => (tr (c1, r)).val) (fun r => (tr (c2, r)).val) s

private theorem trOpt_congr {h s : ℕ} {tr₁ tr₂ : TraceVar k S B → Fin n} {c1 c2 : TraceChan k S}
    (h1 : trBit h tr₁ c1 s = trBit h tr₂ c1 s) (h2 : trBit h tr₁ c2 s = trBit h tr₂ c2 s) :
    trOpt h tr₁ c1 c2 s = trOpt h tr₂ c1 c2 s := by
  change (if trBit h tr₁ c1 s = true then some (trBit h tr₁ c2 s) else none) =
    if trBit h tr₂ c1 s = true then some (trBit h tr₂ c2 s) else none
  rw [h1, h2]

private def trPos (h : ℕ) (tr : TraceVar k S B → Fin n) (tp : TapeIdx k) (s : ℕ) : ℤ :=
  tapePosOf h (fun r => (tr (.tapeMoveR tp, r)).val) (fun r => (tr (.tapeMoveL tp, r)).val) s

private def trTape (h : ℕ) (tr : TraceVar k S B → Fin n) (tp : TapeIdx k) (s : ℕ) :
    ℤ → Option Bool :=
  replayTape (trPos h tr tp) (trOpt h tr (.tapeWritePres tp) (.tapeWriteBit tp)) s

private def trStateAt (eState : State ≃ Fin Q) (h : ℕ) (tr : TraceVar k S B → Fin n) (s : ℕ)
    (q : State) : Prop :=
  ∀ b : Fin S, trBit h tr (.stateBit b) s = (eState q).val.testBit b.val

/-! ### `FO(≤, BIT)` simulation formulas -/

private noncomputable abbrev trBitAt (h : WordTerm α) (tr : TraceVar k S B → WordTerm α)
    (ch : TraceChan k S) (s : WordTerm α) : WordFormula α :=
  packedBit (wordLanguage Bool) h (trStream tr ch) s

private noncomputable def stateAtFormula (eState : State ≃ Fin Q) (h : WordTerm α)
    (tr : TraceVar k S B → WordTerm α) (s : WordTerm α) (q : State) : WordFormula α :=
  Formula.iInf fun b : Fin S =>
    if (eState q).val.testBit b.val then trBitAt h tr (.stateBit b) s
    else (trBitAt h tr (.stateBit b) s).not

private noncomputable def kindAtFormula [Finite State] (M : RandomAccessAltMachine k State)
    (eState : State ≃ Fin Q) (h : WordTerm α) (tr : TraceVar k S B → WordTerm α) (s : WordTerm α)
    (kd : AltStateKind) : WordFormula α :=
  letI : Fintype State := Fintype.ofFinite State
  Formula.iSup fun q : State =>
    if M.kind q = kd then stateAtFormula (k := k) eState h tr s q else ⊥

private noncomputable def dirAtFormula (h : WordTerm α) (tr : TraceVar k S B → WordTerm α)
    (tp : TapeIdx k) (s : WordTerm α) : SignType → WordFormula α
  | .pos => trBitAt h tr (.tapeMoveR tp) s ⊓ (trBitAt h tr (.tapeMoveL tp) s).not
  | .neg => (trBitAt h tr (.tapeMoveR tp) s).not ⊓ trBitAt h tr (.tapeMoveL tp) s
  | .zero => (trBitAt h tr (.tapeMoveR tp) s).not ⊓ (trBitAt h tr (.tapeMoveL tp) s).not

private noncomputable def trCellAt (h : WordTerm α) (tr : TraceVar k S B → WordTerm α)
    (tp : TapeIdx k) (t c : WordTerm α) (sym : Option Bool) : WordFormula α :=
  cellAtNat (wordLanguage Bool) B h
    (trStream tr (.tapeMoveR tp)) (trStream tr (.tapeMoveL tp))
    (trStream tr (.tapeWritePres tp)) (trStream tr (.tapeWriteBit tp)) t c sym

private noncomputable def trLastWrite (h : WordTerm α) (tr : TraceVar k S B → WordTerm α)
    (tp : TapeIdx k) (t : WordTerm α) (sym : Option Bool) : WordFormula α :=
  lastTapeWrite (wordLanguage Bool) B h
    (trStream tr (.tapeMoveR tp)) (trStream tr (.tapeMoveL tp))
    (trStream tr (.tapeWritePres tp)) (trStream tr (.tapeWriteBit tp)) t sym

private noncomputable def trOptAt (h : WordTerm α) (tr : TraceVar k S B → WordTerm α)
    (c1 c2 : TraceChan k S) (s : WordTerm α) (sym : Option Bool) : WordFormula α :=
  optBoolAt (wordLanguage Bool) h (trStream tr c1) (trStream tr c2) s sym

private noncomputable def letterFormula (b : Bool) (t : WordTerm α) : WordFormula α :=
  Relations.formula₁
    ((LHom.sumInl : wordLanguage Bool →ᴸ language (wordLanguage Bool)).onRelation
      (wordLanguage.letterSymb b)) t

end Trace

/-- Random-access input query consistency at step `s`: reads the maximal non-blank prefix of length
`L` from the index tape and matches `w[addr]?` against `(inPres, inBit)`. -/
private noncomputable def indexQueryFormula {α : Type*} {S B : ℕ}
    (h : WordTerm α) (tr : TraceVar k S B → WordTerm α) (s : WordTerm α) : WordFormula α :=
  let f2 := Sum.inl (β := Unit) ∘ Sum.inl (β := Unit); let f3 := Sum.inl (β := Unit) ∘ f2
  let h1 := h.relabel Sum.inl; let tr1 := fun p => (tr p).relabel Sum.inl
  let s1 := s.relabel Sum.inl
  let h2 := h.relabel f2; let tr2 := fun p => (tr p).relabel f2; let s2 := s.relabel f2
  let h3 := h.relabel f3; let tr3 := fun p => (tr p).relabel f3; let s3 := s.relabel f3
  let addrEq := Formula.iAlls Unit (
    (bit (wordLanguage Bool) (.var (.inl (.inr ()))) (.var (.inr ()))).iff (
      (le (wordLanguage Bool) (.var (.inl (.inl (.inr ())))) (.var (.inr ()))).not ⊓
      trCellAt (k := k) h3 tr3 (.inl ()) s3 (.var (.inr ())) (some true)))
  Formula.iExs Unit (
    trCellAt (k := k) h1 tr1 (.inl ()) s1 (.var (.inr ())) none ⊓
    Formula.iAlls Unit (
      (le (wordLanguage Bool) (.var (.inl (.inr ()))) (.var (.inr ()))).not.imp
      (trCellAt (k := k) h2 tr2 (.inl ()) s2 (.var (.inr ())) none).not) ⊓
    ((Formula.iExs Unit (
        addrEq ⊓
        ((letterFormula true (.var (.inr ())) ⊓ trOptAt h2 tr2 .inPres .inBit s2 (some true)) ⊔
         (letterFormula false (.var (.inr ())) ⊓ trOptAt h2 tr2 .inPres .inBit s2 (some false))))) ⊔
     ((Formula.iExs Unit addrEq).not ⊓ trOptAt h1 tr1 .inPres .inBit s1 none)))

/-- One-step transition legality formula at `s → s'`, unified across all tapes `tp : TapeIdx k`. -/
private noncomputable def stepValidFormula [Finite State] (M : RandomAccessAltMachine k State)
    {α : Type*} {Q S B : ℕ} (eState : State ≃ Fin Q)
    (h : WordTerm α) (tr : TraceVar k S B → WordTerm α) (s s' : WordTerm α) : WordFormula α :=
  letI : Fintype State := Fintype.ofFinite State
  indexQueryFormula (k := k) h tr s ⊓
  Formula.iSup fun q : State =>
    Formula.iSup fun ib : Option Bool =>
      Formula.iSup fun idxSym : Option Bool =>
        Formula.iSup fun wSyms : Fin k → Option Bool =>
          Formula.iSup fun b : Bool =>
            let act := M.tr q ib idxSym wSyms b
            let symAt : TapeIdx k → Option Bool
              | .inl () => idxSym
              | .inr i => wSyms i
            stateAtFormula (k := k) eState h tr s q ⊓
            trOptAt h tr .inPres .inBit s ib ⊓
            (if b then trBitAt h tr .choice s else (trBitAt h tr .choice s).not) ⊓
            (Formula.iInf fun tp : TapeIdx k => trLastWrite (k := k) h tr tp s (symAt tp)) ⊓
            stateAtFormula (k := k) eState h tr s' act.nextState ⊓
            (Formula.iInf fun tp : TapeIdx k =>
              dirAtFormula (k := k) h tr tp s (actDirAt act tp) ⊓
              trOptAt h tr (.tapeWritePres tp) (.tapeWriteBit tp) s (actWriteAt act tp))

/-- Agreement of two packed traces `tr₁` and `tr₂` on all steps `s < tPrev` and state at `tPrev`. -/
private noncomputable def traceAgreeFormula {α : Type*} {S B : ℕ}
    (h tPrev : WordTerm α) (tr₁ tr₂ : TraceVar k S B → WordTerm α) : WordFormula α :=
  Formula.iAlls Unit (
    (le (wordLanguage Bool) (tPrev.relabel Sum.inl) (.var (.inr ()))).not.imp
      (Formula.iInf fun ch : TraceChan k S =>
        (trBitAt (h.relabel Sum.inl) (fun p => (tr₁ p).relabel Sum.inl) ch (.var (.inr ()))).iff
        (trBitAt (h.relabel Sum.inl) (fun p => (tr₂ p).relabel Sum.inl) ch (.var (.inr ()))))) ⊓
  Formula.iInf fun b : Fin S =>
    (trBitAt h tr₁ (.stateBit b) tPrev).iff (trBitAt h tr₂ (.stateBit b) tPrev)

/-- Single-mode phase validity extending `(tPrev, trPrev)` to `(tNext, trNext)` with
`tPrev ≤ tNext ≤ T`. -/
private noncomputable def validPhaseFormula [Finite State] (M : RandomAccessAltMachine k State)
    {Q S B : ℕ} (eState : State ≃ Fin Q) (mode : Bool) :
    WordFormula ((Fin 3 ⊕ TraceVar k S B) ⊕ (Unit ⊕ TraceVar k S B)) :=
  let h : WordTerm _ := .var (.inl (.inl 0))
  let T : WordTerm _ := .var (.inl (.inl 1))
  let tPrev : WordTerm _ := .var (.inl (.inl 2))
  let trPrev : TraceVar k S B → WordTerm _ := fun p => .var (.inl (.inr p))
  let tNext : WordTerm _ := .var (.inr (.inl ()))
  let trNext : TraceVar k S B → WordTerm _ := fun p => .var (.inr (.inr p))
  let phaseKind : AltStateKind := if mode then .universal else .existential
  le (wordLanguage Bool) tPrev tNext ⊓
  le (wordLanguage Bool) tNext T ⊓
  traceAgreeFormula (k := k) h tPrev trPrev trNext ⊓
  Formula.iAlls Unit (
    (le (wordLanguage Bool) (tPrev.relabel Sum.inl) (.var (.inr ())) ⊓
     (le (wordLanguage Bool) (tNext.relabel Sum.inl) (.var (.inr ()))).not).imp (
      kindAtFormula M eState (h.relabel Sum.inl)
        (fun p => (trNext p).relabel Sum.inl) (.var (.inr ())) phaseKind ⊓
      Formula.iExs Unit (
        addEq (wordLanguage Bool) (.var (.inl (.inr ()))) (one (wordLanguage Bool))
          (.var (.inr ())) ⊓
        stepValidFormula M eState (h.relabel (Sum.inl ∘ Sum.inl))
          (fun p => (trNext p).relabel (Sum.inl ∘ Sum.inl))
          (.var (.inl (.inr ()))) (.var (.inr ()))))) ⊓
  (kindAtFormula M eState h trNext tNext phaseKind).not

/-- Wrap a phase-exit body with the universal (`mode = true`) or existential (`mode = false`)
quantifier over `(tNext, trNext)`. -/
private noncomputable def phaseQuant [Finite State] (M : RandomAccessAltMachine k State)
    {Q S B : ℕ} (eState : State ≃ Fin Q) (mode : Bool)
    (body : WordFormula ((Fin 3 ⊕ TraceVar k S B) ⊕ (Unit ⊕ TraceVar k S B))) :
    WordFormula (Fin 3 ⊕ TraceVar k S B) :=
  let valid := validPhaseFormula M eState mode
  if mode then Formula.iAlls (Unit ⊕ TraceVar k S B) (valid.imp body)
  else Formula.iExs (Unit ⊕ TraceVar k S B) (valid ⊓ body)

/-- Recursive alternating phase formula with `remAlt` remaining alternations. -/
private noncomputable def phaseFormula [Finite State] (M : RandomAccessAltMachine k State)
    {Q S B : ℕ} (eState : State ≃ Fin Q) :
    ℕ → Bool → WordFormula (Fin 3 ⊕ TraceVar k S B)
  | 0, mode =>
    phaseQuant M eState mode <|
      kindAtFormula M eState (.var (.inl (.inl 0))) (fun p => .var (.inr (.inr p)))
        (.var (.inr (.inl ()))) .accept
  | remAlt + 1, mode =>
    let h : WordTerm ((Fin 3 ⊕ TraceVar k S B) ⊕ (Unit ⊕ TraceVar k S B)) := .var (.inl (.inl 0))
    let trNext := fun p => Term.var (.inr (.inr p))
    let tNext := Term.var (.inr (.inl ()))
    let nextKind : AltStateKind := if !mode then .universal else .existential
    let cont := (phaseFormula M eState remAlt (!mode)).relabel fun
      | .inl 0 => .inl (.inl 0)
      | .inl 1 => .inl (.inl 1)
      | .inl 2 => .inr (.inl ())
      | .inr p => .inr (.inr p)
    phaseQuant M eState mode <|
      kindAtFormula M eState h trNext tNext .accept ⊔
      (kindAtFormula M eState h trNext tNext nextKind ⊓ cont)

/-- Mode-parameterized simulation sentence for a non-halted initial state. -/
private noncomputable def largeMachineModeSentence [Finite State]
    (M : RandomAccessAltMachine k State) {Q S : ℕ} (eState : State ≃ Fin Q)
    (B alt : ℕ) (mode : Bool) : WordSentence :=
  Formula.iExs (Fin 3 ⊕ TraceVar k S B) (
    let h : WordTerm (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) := .var (.inr (.inl 0))
    let T : WordTerm (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) := .var (.inr (.inl 1))
    let t0 : WordTerm (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) := .var (.inr (.inl 2))
    let tr0 : TraceVar k S B → WordTerm (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
      fun p => .var (.inr (.inr p))
    highestBit (wordLanguage Bool) (max (wordLanguage Bool)) h ⊓
    Formula.iExs Unit (scaleEq (wordLanguage Bool) B (h.relabel Sum.inl) (.var (.inr ())) ⊓
      addEq (wordLanguage Bool) (T.relabel Sum.inl) (one (wordLanguage Bool)) (.var (.inr ()))) ⊓
    t0.equal (zero (wordLanguage Bool)) ⊓
    stateAtFormula (k := k) eState h tr0 t0 M.q₀ ⊓
    (phaseFormula M eState alt mode).relabel Sum.inr)

/-- Top-level `FO(≤, BIT)` sentence simulating `M` on words of length `n ≥ N₀`. -/
private noncomputable def largeMachineSentence [Finite State] (M : RandomAccessAltMachine k State)
    {Q S : ℕ} (eState : State ≃ Fin Q) (B alt : ℕ) : WordSentence :=
  match M.kind M.q₀ with
  | .accept => ⊤
  | .reject => ⊥
  | .existential => largeMachineModeSentence M (S := S) eState B alt false
  | .universal => largeMachineModeSentence M (S := S) eState B alt true

/-! ### Run histories and `TraceMatchesRun` -/

/-- Step-by-step configuration history along a coin sequence `coins : ℕ → Bool`. -/
private def runAt (M : RandomAccessAltMachine k State) (input : List Bool)
    (coins : ℕ → Bool) : ℕ → RandomAccessAltCfg k State
  | 0 => M.initCfg
  | t + 1 => M.next input (coins t) (runAt M input coins t)

/-- Transition action executed at step `s` of `runAt M w coins`. -/
private def stepAct (M : RandomAccessAltMachine k State) (w : List Bool)
    (coins : ℕ → Bool) (s : ℕ) : RandomAccessAltAction k State :=
  let cfg := runAt M w coins s
  M.tr cfg.state (w[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
    (fun i => cfg.workTapes i (cfg.workTapePos i)) (coins s)

private theorem runAt_add (M : RandomAccessAltMachine k State) (input : List Bool)
    (coins : ℕ → Bool) (t d : ℕ) :
    runAt M input coins (t + d) =
      M.stepCoins input (List.ofFn fun i : Fin d => coins (t + i.val)) (runAt M input coins t) := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    rw [show t + (d + 1) = (t + 1) + d by omega, ih (t + 1), List.ofFn_succ]
    simp only [RandomAccessAltMachine.stepCoins_cons, runAt, Fin.val_zero, Nat.add_zero,
      Fin.val_succ, Nat.add_assoc, Nat.add_comm 1]

private theorem runAt_congr (M : RandomAccessAltMachine k State) (input : List Bool)
    {c₁ c₂ : ℕ → Bool} {t : ℕ} (hc : ∀ s < t, c₁ s = c₂ s) :
    runAt M input c₁ t = runAt M input c₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [runAt, ih (fun s hs => hc s (Nat.lt_succ_of_lt hs)), hc t (Nat.lt_succ_self t)]

private theorem runAt_steps_le (M : RandomAccessAltMachine k State) (input : List Bool)
    (coins : ℕ → Bool) (s : ℕ) : (runAt M input coins s).steps ≤ s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => exact (M.next_steps_le input (coins s) _).trans (Nat.add_le_add_right ih 1)

private theorem runAt_index_support (M : RandomAccessAltMachine k State) (input : List Bool)
    (coins : ℕ → Bool) (s : ℕ) :
    (runAt M input coins s).indexPos ≤ (runAt M input coins s).steps ∧
    ∀ z : ℤ, ((runAt M input coins s).steps : ℤ) ≤ z →
      (runAt M input coins s).indexTape z = none := by
  rw [show runAt M input coins s = M.stepCoins input (List.ofFn fun i : Fin s => coins i.val)
      M.initCfg by simpa only [Nat.zero_add, runAt] using runAt_add M input coins 0 s]
  exact M.stepCoins_index_support input _ M.initCfg (by simp only [RandomAccessAltMachine.initCfg,
    Nat.cast_zero, le_rfl]) (fun _ _ => rfl)

section RunTraces

variable {n Q S B : ℕ}

/-- Single-step legality of packed trace `trVal` against `runAt M w coins` at step `s`. -/
private structure StepMatches (M : RandomAccessAltMachine k State) (w : List Bool) (h : ℕ)
    (coins : ℕ → Bool) (trVal : TraceVar k S B → Fin n) (s : ℕ) : Prop where
  live : ¬ M.IsHalted (runAt M w coins s).state
  choice_eq : trBit h trVal .choice s = coins s
  in_eq : trOpt h trVal .inPres .inBit s = w[(runAt M w coins s).indexAddr]?
  dirR_eq : ∀ tp : TapeIdx k,
    trBit h trVal (.tapeMoveR tp) s = decide (actDirAt (stepAct M w coins s) tp = .pos)
  dirL_eq : ∀ tp : TapeIdx k,
    trBit h trVal (.tapeMoveL tp) s = decide (actDirAt (stepAct M w coins s) tp = .neg)
  write_eq : ∀ tp : TapeIdx k,
    trOpt h trVal (.tapeWritePres tp) (.tapeWriteBit tp) s = actWriteAt (stepAct M w coins s) tp

private theorem StepMatches.congr {M : RandomAccessAltMachine k State} {w : List Bool} {h s : ℕ}
    {coins₁ coins₂ : ℕ → Bool} {tr₁ tr₂ : TraceVar k S B → Fin n}
    (hm : StepMatches M w h coins₁ tr₁ s) (hc : ∀ u ≤ s, coins₂ u = coins₁ u)
    (hch : ∀ ch, trBit h tr₂ ch s = trBit h tr₁ ch s) : StepMatches M w h coins₂ tr₂ s := by
  have hr : runAt M w coins₂ s = runAt M w coins₁ s := runAt_congr M w fun u hu => hc u hu.le
  have ha : stepAct M w coins₂ s = stepAct M w coins₁ s := by simp only [stepAct, hr, hc s le_rfl]
  exact ⟨hr.symm ▸ hm.live, by rw [hch, hc s le_rfl]; exact hm.choice_eq,
    by rw [trOpt_congr (hch _) (hch _), hr]; exact hm.in_eq,
    fun tp => by rw [hch, ha]; exact hm.dirR_eq tp,
    fun tp => by rw [hch, ha]; exact hm.dirL_eq tp,
    fun tp => by rw [trOpt_congr (hch _) (hch _), ha]; exact hm.write_eq tp⟩

/-- Structured predicate saying packed trace `trVal` encodes `runAt M w coins` on `[0, tEnd]`. -/
private structure TraceMatchesRun (M : RandomAccessAltMachine k State)
    (eState : State ≃ Fin Q) (w : List Bool) (h : ℕ) (coins : ℕ → Bool) (tEnd : ℕ)
    (trVal : TraceVar k S B → Fin n) : Prop where
  state_eq : ∀ s ≤ tEnd, trStateAt eState h trVal s (runAt M w coins s).state
  step_eq : ∀ s < tEnd, StepMatches M w h coins trVal s

private theorem TraceMatchesRun.take {M : RandomAccessAltMachine k State}
    {eState : State ≃ Fin Q} {w : List Bool} {h : ℕ} {coins : ℕ → Bool} {t₁ t₂ : ℕ}
    {trVal : TraceVar k S B → Fin n} (hm : TraceMatchesRun M eState w h coins t₂ trVal)
    (hle : t₁ ≤ t₂) : TraceMatchesRun M eState w h coins t₁ trVal :=
  ⟨fun s hs => hm.state_eq s (hs.trans hle), fun s hs => hm.step_eq s (lt_of_lt_of_le hs hle)⟩

private theorem TraceMatchesRun.of_piecewise {M : RandomAccessAltMachine k State}
    {eState : State ≃ Fin Q} {w : List Bool} {h : ℕ} {coins coins' : ℕ → Bool}
    {tPrev tNext : ℕ} {trPrev trNext : TraceVar k S B → Fin n}
    (hmPrev : TraceMatchesRun M eState w h coins tPrev trPrev)
    (hcoins : ∀ s < tPrev, coins' s = coins s)
    (hch : ∀ s < tPrev, ∀ ch, trBit h trNext ch s = trBit h trPrev ch s)
    (hst_ge : ∀ s, tPrev ≤ s → s ≤ tNext →
      trStateAt eState h trNext s (runAt M w coins' s).state)
    (hstep_ge : ∀ s, tPrev ≤ s → s < tNext → StepMatches M w h coins' trNext s) :
    TraceMatchesRun M eState w h coins' tNext trNext :=
  ⟨fun s hs => if hsp : s < tPrev then fun b => by
      rw [hch s hsp, runAt_congr M w fun u hu => hcoins u (lt_trans hu hsp)]
      exact hmPrev.state_eq s hsp.le b
    else hst_ge s (by omega) hs,
   fun s hs => if hsp : s < tPrev then
      (hmPrev.step_eq s hsp).congr (fun u hu => hcoins u (lt_of_le_of_lt hu hsp)) (hch s hsp)
    else hstep_ge s (by omega) hs⟩

private theorem isLive_of_not_isHalted (M : RandomAccessAltMachine k State) {q : State}
    (h : ¬ M.IsHalted q) : M.kind q = .existential ∨ M.kind q = .universal := by
  cases hk : M.kind q with
  | accept => exact absurd (Or.inl hk) h | reject => exact absurd (Or.inr hk) h
  | existential => exact Or.inl rfl | universal => exact Or.inr rfl

private theorem TraceMatchesRun.pos_and_tape {M : RandomAccessAltMachine k State}
    {eState : State ≃ Fin Q} {w : List Bool} {h : ℕ} {coins : ℕ → Bool} {tEnd : ℕ}
    {trVal : TraceVar k S B → Fin n} (hm : TraceMatchesRun M eState w h coins tEnd trVal)
    (tp : TapeIdx k) :
    ∀ s ≤ tEnd,
      trPos h trVal tp s = cfgPosAt (runAt M w coins s) tp ∧
      trTape h trVal tp s = cfgTapeAt (runAt M w coins s) tp := by
  intro s hs
  induction s with
  | zero => cases tp <;> exact ⟨rfl, rfl⟩
  | succ s ih =>
    obtain ⟨hpos, htape⟩ := ih (Nat.le_of_succ_le hs)
    have hsm := hm.step_eq s hs
    have hnext := M.next_of_live w (coins s) (isLive_of_not_isHalted M hsm.live)
    have hdirSign (d : SignType) :
        ((decide (d = .pos)).toNat : ℤ) - ((decide (d = .neg)).toNat : ℤ) = (d : ℤ) := by
      cases d <;> decide
    refine ⟨?_, ?_⟩
    · rw [trPos, tapePosOf_succ, ← trPos, hpos]
      change _ = cfgPosAt (M.next w (coins s) (runAt M w coins s)) tp; rw [hnext]
      have hdiff : ((trBit h trVal (.tapeMoveR tp) s).toNat : ℤ) -
          ((trBit h trVal (.tapeMoveL tp) s).toNat : ℤ) =
          (actDirAt (stepAct M w coins s) tp : ℤ) := by
        rw [hsm.dirR_eq tp, hsm.dirL_eq tp, hdirSign]
      cases tp <;> exact congrArg (_ + ·) hdiff
    · rw [trTape, replayTape_succ, ← trTape, hpos, htape, hsm.write_eq tp]
      change _ = cfgTapeAt (M.next w (coins s) (runAt M w coins s)) tp; rw [hnext]
      cases tp <;> rfl

/-- Channel bit function unpacked from `runAt M w coins`. -/
private def runTraceBit (M : RandomAccessAltMachine k State) (eState : State ≃ Fin Q)
    (w : List Bool) (coins : ℕ → Bool) (ch : TraceChan k S) (s : ℕ) : Bool :=
  match ch with
  | .stateBit b => (eState (runAt M w coins s).state).val.testBit b.val
  | .choice => coins s
  | .inPres => (w[(runAt M w coins s).indexAddr]?).isSome
  | .inBit => (w[(runAt M w coins s).indexAddr]?).getD false
  | .tapeMoveR tp => decide (actDirAt (stepAct M w coins s) tp = .pos)
  | .tapeMoveL tp => decide (actDirAt (stepAct M w coins s) tp = .neg)
  | .tapeWritePres tp => (actWriteAt (stepAct M w coins s) tp).isSome
  | .tapeWriteBit tp => (actWriteAt (stepAct M w coins s) tp).getD false

/-- Pack a live computation `runAt M w coins` into a `Fin n`-valued trace. -/
private def packRunTrace (M : RandomAccessAltMachine k State)
    (eState : State ≃ Fin Q) (w : List Bool) (h : ℕ) (hpow : 2 ^ h < n) (coins : ℕ → Bool) :
    TraceVar k S B → Fin n := fun (ch, r) =>
  ⟨packWords (runTraceBit M eState w coins ch) h B r, lt_trans (packWords_lt ..) hpow⟩

private theorem traceMatchesRun_packRunTrace (M : RandomAccessAltMachine k State)
    (eState : State ≃ Fin Q) (w : List Bool) (h : ℕ) (hpow : 2 ^ h < n) (coins : ℕ → Bool)
    (tEnd : ℕ) (ht : tEnd < B * h)
    (hlive : ∀ s < tEnd, ¬ M.IsHalted (runAt M w coins s).state) :
    TraceMatchesRun M eState w h coins tEnd
      (packRunTrace M (S := S) (B := B) eState w h hpow coins) := by
  have hrb (ch : TraceChan k S) {s : ℕ} (hs : s < B * h) :
      trBit h (packRunTrace M (S := S) (B := B) eState w h hpow coins) ch s =
        runTraceBit M eState w coins ch s := readPackedBit_packWords _ hs
  have hopt (c1 c2 : TraceChan k S) {s : ℕ} (hs : s < B * h) (o : Option Bool)
      (h1 : runTraceBit M eState w coins c1 s = o.isSome)
      (h2 : runTraceBit M eState w coins c2 s = o.getD false) :
      trOpt h (packRunTrace M (S := S) (B := B) eState w h hpow coins) c1 c2 s = o := by
    simp only [trOpt, readOptBool, show readPackedBit h _ s = _ from hrb c1 hs,
      show readPackedBit h _ s = _ from hrb c2 hs, h1, h2]; cases o <;> rfl
  exact ⟨fun s hs b => hrb (.stateBit b) (lt_of_le_of_lt hs ht), fun s hs =>
    ⟨hlive s hs, hrb .choice (lt_trans hs ht), hopt .inPres .inBit (lt_trans hs ht) _ rfl rfl,
     fun tp => hrb (.tapeMoveR tp) (lt_trans hs ht),
     fun tp => hrb (.tapeMoveL tp) (lt_trans hs ht),
     fun tp => hopt (.tapeWritePres tp) (.tapeWriteBit tp) (lt_trans hs ht) _ rfl rfl⟩⟩

end RunTraces

/-! ### Simulation context and realization lemmas -/

/-- Bundled parameters for simulating `M` in `FO(≤, BIT)` on a large word `w`. -/
private structure SimCtx [Finite State] (M : RandomAccessAltMachine k State) (Q S B : ℕ) where
  eState : State ≃ Fin Q
  hS : ∀ q : State, (eState q).val < 2 ^ S
  w : List Bool
  hw : 2 ≤ w.length
  h : ℕ
  T : ℕ
  hhpos : 0 < h
  hpow : 2 ^ h < w.length
  h2space : 2 * (B * h) + 2 < w.length
  hTB : T < B * h

namespace SimCtx

variable [Finite State] {M : RandomAccessAltMachine k State} {Q S B : ℕ}

private theorem space_lt (ctx : SimCtx M Q S B) : B * ctx.h < ctx.w.length := by
  have := ctx.h2space; omega

private def hFin (ctx : SimCtx M Q S B) : Fin ctx.w.length :=
  ⟨ctx.h, lt_trans Nat.lt_two_pow_self ctx.hpow⟩

private def TFin (ctx : SimCtx M Q S B) : Fin ctx.w.length :=
  ⟨ctx.T, lt_trans ctx.hTB ctx.space_lt⟩

private def stepFin (ctx : SimCtx M Q S B) {t : ℕ} (ht : t ≤ ctx.T) : Fin ctx.w.length :=
  ⟨t, lt_trans (lt_of_le_of_lt ht ctx.hTB) ctx.space_lt⟩

private def phaseVal (ctx : SimCtx M Q S B) {tPrev : ℕ} (htPrev : tPrev ≤ ctx.T)
    (trPrev : TraceVar k S B → Fin ctx.w.length) : Fin 3 ⊕ TraceVar k S B → Fin ctx.w.length :=
  Sum.elim ![ctx.hFin, ctx.TFin, ctx.stepFin htPrev] trPrev

private def extVal (ctx : SimCtx M Q S B) {tPrev : ℕ} (htPrev : tPrev ≤ ctx.T)
    (trPrev : TraceVar k S B → Fin ctx.w.length) (tNext : Fin ctx.w.length)
    (trNext : TraceVar k S B → Fin ctx.w.length) :
    (Fin 3 ⊕ TraceVar k S B) ⊕ (Unit ⊕ TraceVar k S B) → Fin ctx.w.length :=
  Sum.elim (ctx.phaseVal htPrev trPrev) (Sum.elim (fun _ => tNext) trNext)

private abbrev Realize (ctx : SimCtx M Q S B) {α : Type*} (φ : WordFormula α)
    (v : α → Fin ctx.w.length) : Prop :=
  letI : (wordLanguage Bool).Structure (Fin ctx.w.length) := wordStructure ctx.w
  letI : Fact (2 ≤ ctx.w.length) := ⟨ctx.hw⟩
  φ.Realize v

end SimCtx

private theorem stateAt_unique {n Q S B : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S) (h s : ℕ) (tr : TraceVar k S B → Fin n)
    {q₁ q₂ : State} (h₁ : trStateAt eState h tr s q₁) (h₂ : trStateAt eState h tr s q₂) :
    q₁ = q₂ := by
  apply eState.injective; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < S
  · rw [← h₁ ⟨b, hb⟩, h₂ ⟨b, hb⟩]
  · have hge : S ≤ b := Nat.le_of_not_gt hb
    rw [Nat.testBit_lt_two_pow ((hS q₁).trans_le (Nat.pow_le_pow_right (by decide) hge)),
      Nat.testBit_lt_two_pow ((hS q₂).trans_le (Nat.pow_le_pow_right (by decide) hge))]

section RealizeHelpers

variable {n Q S B : ℕ} [Fact (2 ≤ n)] [(wordLanguage Bool).Structure (Fin n)] {α : Type*}

private theorem realize_stateAtFormula (eState : State ≃ Fin Q)
    (h : WordTerm α) (tr : TraceVar k S B → WordTerm α) (s : WordTerm α) (q : State)
    (v : α → Fin n) :
    (stateAtFormula (k := k) eState h tr s q).Realize v ↔
      trStateAt eState (h.realize v).val (fun p => (tr p).realize v) (s.realize v).val q := by
  fo_simp [stateAtFormula, trStateAt, trBit]
  refine forall_congr' fun b => ?_
  cases (eState q).val.testBit b.val
  · simp only [Bool.false_eq_true, ↓reduceIte, Formula.realize_not, realize_packedBit_iff]
    exact Bool.eq_false_iff.symm
  · simp only [↓reduceIte, realize_packedBit_iff]

private theorem realize_kindAtFormula [Finite State] (M : RandomAccessAltMachine k State)
    (eState : State ≃ Fin Q) (hS : ∀ q : State, (eState q).val < 2 ^ S)
    {h : WordTerm α} {tr : TraceVar k S B → WordTerm α} {s : WordTerm α}
    {kd : AltStateKind} {v : α → Fin n} {hv sv : ℕ} {trv : TraceVar k S B → Fin n} {q0 : State}
    (hq0 : trStateAt eState hv trv sv q0) (hh : (h.realize v).val = hv)
    (hs : (s.realize v).val = sv) (htr : ∀ p, (tr p).realize v = trv p) :
    (kindAtFormula M eState h tr s kd).Realize v ↔ M.kind q0 = kd := by
  let : Fintype State := Fintype.ofFinite State
  have hq0' : trStateAt eState (h.realize v).val (fun p => (tr p).realize v) (s.realize v).val q0 :=
    fun b => by simp only [trBit, hh, hs, htr]; exact hq0 b
  fo_simp [kindAtFormula]
  refine ⟨fun ⟨q, hq⟩ => ?_, fun hkd => ⟨q0, by
    simp only [hkd, ↓reduceIte, realize_stateAtFormula]; exact hq0'⟩⟩
  split_ifs at hq with hkq
  · rw [realize_stateAtFormula] at hq
    exact stateAt_unique eState hS _ _ _ hq0' hq ▸ hkq
  · exact False.elim hq

private theorem realize_dirAtFormula (h : WordTerm α) (tr : TraceVar k S B → WordTerm α)
    (tp : TapeIdx k) (s : WordTerm α) (d : SignType) (v : α → Fin n) :
    (dirAtFormula (k := k) h tr tp s d).Realize v ↔
      trBit (h.realize v).val (fun p => (tr p).realize v) (.tapeMoveR tp) (s.realize v).val =
        decide (d = .pos) ∧
      trBit (h.realize v).val (fun p => (tr p).realize v) (.tapeMoveL tp) (s.realize v).val =
        decide (d = .neg) := by
  cases d <;>
    simp only [dirAtFormula, Formula.realize_inf, Formula.realize_not, realize_packedBit_iff,
      trBit, trStream, Bool.eq_false_iff, ne_eq,
      show decide ((0 : SignType) = .pos) = false by decide,
      show decide ((0 : SignType) = .neg) = false by decide,
      show decide ((-1 : SignType) = .pos) = false by decide,
      show decide ((-1 : SignType) = .neg) = true by decide,
      show decide ((1 : SignType) = .pos) = true by decide,
      show decide ((1 : SignType) = .neg) = false by decide]

private theorem realize_traceAgreeFormula (h tPrev : WordTerm α)
    (tr₁ tr₂ : TraceVar k S B → WordTerm α) (v : α → Fin n) :
    (traceAgreeFormula (k := k) h tPrev tr₁ tr₂).Realize v ↔
      (∀ s : Fin n, s.val < (tPrev.realize v).val → ∀ ch : TraceChan k S,
        trBit (h.realize v).val (fun p => (tr₁ p).realize v) ch s.val =
        trBit (h.realize v).val (fun p => (tr₂ p).realize v) ch s.val) ∧
      (∀ b : Fin S,
        trBit (h.realize v).val (fun p => (tr₁ p).realize v) (.stateBit b)
          (tPrev.realize v).val =
        trBit (h.realize v).val (fun p => (tr₂ p).realize v) (.stateBit b)
          (tPrev.realize v).val) := by
  fo_simp [traceAgreeFormula, not_le, realize_packedBit_iff, trBit, ← Bool.eq_iff_iff]
  exact and_congr_left fun _ =>
    ⟨fun h s hs ch => h (fun _ => s) hs ch, fun h u hu ch => h (u ()) hu ch⟩

end RealizeHelpers

/-- Pure arithmetic characterization of the index-tape length `L0` and address `cfg.indexAddr`. -/
private theorem indexTape_length_and_addr_iff (M : RandomAccessAltMachine k State)
    {w : List Bool} {coins : ℕ → Bool} {s : ℕ} (hs : s < w.length) :
    let cfg := runAt M w coins s
    let L0 := (readIndexBits cfg.indexTape (cfg.steps + 1) 0).length
    L0 < w.length ∧
    (∀ L : Fin w.length,
      (cfg.indexTape (L.val : ℤ) = none ∧ ∀ c : Fin w.length,
        c.val < L.val → cfg.indexTape (c.val : ℤ) ≠ none) ↔ L.val = L0) ∧
    (∀ a : Fin w.length,
      (∀ c : Fin w.length, a.val.testBit c.val = true ↔
        c.val < L0 ∧ cfg.indexTape (c.val : ℤ) = some true) ↔ a.val = cfg.indexAddr) := by
  intro cfg L0
  have hsteps_le := runAt_steps_le M w coins s
  have hsupp := (runAt_index_support M w coins s).2
  have hL0_le : L0 ≤ cfg.steps := by
    by_contra hgt
    have h1 := readIndexBits_getElem_eq cfg.indexTape (cfg.steps + 1) 0 cfg.steps (by omega)
    simp only [zero_add] at h1
    rw [hsupp (cfg.steps : ℤ) le_rfl] at h1
    cases h1
  have hL0_lt : L0 < w.length := lt_of_le_of_lt (hL0_le.trans hsteps_le) hs
  have hL0_none : cfg.indexTape (L0 : ℤ) = none := by
    simpa only [zero_add] using readIndexBits_end_eq_none cfg.indexTape (cfg.steps + 1) 0
      ⟨cfg.steps, Nat.lt_succ_self _, by simpa only [zero_add] using hsupp (cfg.steps : ℤ) le_rfl⟩
  have hL0_pre (c : ℕ) (hc : c < L0) : cfg.indexTape (c : ℤ) ≠ none := by
    have h := readIndexBits_getElem_eq cfg.indexTape (cfg.steps + 1) 0 c hc
    simp only [zero_add] at h
    exact h.symm ▸ Option.some_ne_none _
  refine ⟨hL0_lt, fun L => ⟨fun ⟨h1, h2⟩ => ?_,
      fun heq => heq ▸ ⟨hL0_none, fun c hc => hL0_pre c.val hc⟩⟩, fun a => ?_⟩
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hL0_pre L.val hlt h1
    · exact h2 ⟨L0, hL0_lt⟩ hgt hL0_none
  · have hspec := readIndexBits_spec_unique cfg.indexTape (cfg.steps + 1) L0 (by omega)
      hL0_none hL0_pre
    have hbit (c : ℕ) : cfg.indexAddr.testBit c = true ↔
        c < L0 ∧ cfg.indexTape (c : ℤ) = some true := by
      rw [RandomAccessAltCfg.indexAddr, testBit_lsbValue]
      by_cases hc : c < L0
      · simp only [hc, true_and, hspec.2 c hc, Option.some.injEq]
      · rw [List.getD_eq_default _ _ (by omega)]
        simp only [Bool.false_eq_true, hc, false_and]
    refine ⟨fun ha => Nat.eq_of_testBit_eq fun c => Bool.eq_iff_iff.mpr ?_,
      fun ha c => by rw [ha, hbit c.val]⟩
    by_cases hc : c < w.length
    · rw [ha ⟨c, hc⟩, hbit c]
    · have h1 : a.val.testBit c = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))))
      have h2 : cfg.indexAddr.testBit c = false :=
        Bool.eq_false_iff.mpr fun h => absurd ((hbit c).mp h).1 (by omega)
      simp only [h1, h2]

/-- Realization of `indexQueryFormula` on a trace matching `runAt` up to `s`. -/
private theorem realize_indexQueryFormula.{u} [Finite State] {M : RandomAccessAltMachine k State}
    {Q S B : ℕ} (ctx : SimCtx M Q S B) {coins : ℕ → Bool} {s : ℕ} (hs : s < B * ctx.h)
    {trVal : TraceVar k S B → Fin ctx.w.length}
    (hmatch : TraceMatchesRun M ctx.eState ctx.w ctx.h coins s trVal)
    {α : Type u} (hT : WordTerm α) (trT : TraceVar k S B → WordTerm α) (sT : WordTerm α)
    (v : α → Fin ctx.w.length) :
    letI : (wordLanguage Bool).Structure (Fin ctx.w.length) := wordStructure ctx.w
    letI : Fact (2 ≤ ctx.w.length) := ⟨ctx.hw⟩
    (hT.realize v).val = ctx.h → (sT.realize v).val = s → (∀ p, (trT p).realize v = trVal p) →
    (ctx.Realize (indexQueryFormula (k := k) hT trT sT) v ↔
      trOpt ctx.h trVal .inPres .inBit s = ctx.w[(runAt M ctx.w coins s).indexAddr]?) := by
  let : (wordLanguage Bool).Structure (Fin ctx.w.length) := wordStructure ctx.w
  have : Fact (2 ≤ ctx.w.length) := ⟨ctx.hw⟩
  intro hhv hsv htrv
  have hitape := (hmatch.pos_and_tape (.inl ()) s le_rfl).2
  set cfg := runAt M ctx.w coins s
  set L0 := (readIndexBits cfg.indexTape (cfg.steps + 1) 0).length
  obtain ⟨hL0_lt, hL_unique, haddr_iff⟩ :=
    indexTape_length_and_addr_iff M (coins := coins) (lt_trans hs ctx.space_lt)
  have hcell {β : Type u} (g : α → β) (v' : β → Fin ctx.w.length) (hg : ∀ x, v' (g x) = v x)
      (sym : Option Bool) (u : Unit → Fin ctx.w.length) :
      (trCellAt (k := k) (hT.relabel (Sum.inl ∘ g)) (fun p => (trT p).relabel (Sum.inl ∘ g))
        (.inl ()) (sT.relabel (Sum.inl ∘ g)) (.var (.inr ())) sym).Realize (Sum.elim v' u) ↔
        cfg.indexTape ((u ()).val : ℤ) = sym := by
    have hr (tm : WordTerm α) : (tm.relabel (Sum.inl ∘ g)).realize (Sum.elim v' u) = tm.realize v :=
      (Term.realize_relabel ..).trans (congrArg (Term.realize · tm) (funext hg))
    have hhr : ((hT.relabel (Sum.inl ∘ g)).realize (Sum.elim v' u)).val = ctx.h := by rw [hr, hhv]
    rw [trCellAt, realize_cellAtNat _ _ _ _ _ _ _ _ _ (hhr ▸ ctx.hhpos) (hhr ▸ ctx.hpow)
      (hhr ▸ ctx.space_lt) (by rw [hr, hhr, hsv]; exact hs.le)]
    simp only [hr, hhv, hsv, htrv, Term.realize_var, Sum.elim_inr]
    exact iff_of_eq (congrArg (· = sym) (congrFun hitape ((u ()).val : ℤ)))
  have hc1 (uL : Unit → Fin ctx.w.length) := by
    simpa only [Function.comp_id] using hcell id v (fun _ => rfl) none uL
  have hc2 (uL uc : Unit → Fin ctx.w.length) := by
    simpa only [Function.comp_def] using
      hcell (Sum.inl (β := Unit)) (Sum.elim v uL) (fun _ => rfl) none uc
  have hc3 (uL ua uc : Unit → Fin ctx.w.length) := by
    simpa only [Function.comp_def] using
      hcell (Sum.inl (β := Unit) ∘ Sum.inl (β := Unit)) (Sum.elim (Sum.elim v uL) ua)
        (fun _ => rfl) (some true) uc
  have hU {P : Fin ctx.w.length → Prop} : (∀ u : Unit → Fin ctx.w.length, P (u ())) ↔ ∀ x, P x :=
    ⟨fun h x => h (fun _ => x), fun h u => h (u ())⟩
  fo_simp [SimCtx.Realize, indexQueryFormula, letterFormula, trOptAt, realize_optBoolAt, Fin.lt_def,
    LHom.map_onRelation, wordStructure.relMap_letterSymb, not_le, and_assoc, hhv, hsv, htrv, trOpt]
  simp_rw [hc1, hc2, hc3]
  have hL_eq (uL : Unit → Fin ctx.w.length) :
      (cfg.indexTape ((uL ()).val : ℤ) = none ∧ ∀ uc : Unit → Fin ctx.w.length,
        (uc ()).val < (uL ()).val → cfg.indexTape ((uc ()).val : ℤ) ≠ none) ↔ (uL ()).val = L0 :=
    (and_congr_right fun _ => hU).trans (hL_unique (uL ()))
  have ha_eq (ua : Unit → Fin ctx.w.length) :
      (∀ uc : Unit → Fin ctx.w.length, (ua ()).val.testBit (uc ()).val = true ↔
        (uc ()).val < L0 ∧ cfg.indexTape ((uc ()).val : ℤ) = some true) ↔
        (ua ()).val = cfg.indexAddr := hU.trans (haddr_iff (ua ()))
  refine ⟨fun ⟨uL, hL1, hL2, hcase⟩ => ?_, fun hin => ?_⟩
  · simp_rw [(hL_eq uL).mp ⟨hL1, hL2⟩, ha_eq] at hcase
    rcases hcase with ⟨ua, haVal, hcase'⟩ | ⟨hnoa, hnone⟩
    · rcases hcase' with ⟨hb, hopt⟩ | ⟨hb, hopt⟩ <;>
        exact hopt.trans ((congrArg some hb.symm).trans
          ((List.getElem?_eq_getElem (ua ()).isLt).symm.trans (congrArg (ctx.w[·]?) haVal)))
    · exact hnone.trans (List.getElem?_eq_none (not_lt.mp fun hlt =>
        hnoa ⟨fun _ => ⟨cfg.indexAddr, hlt⟩, rfl⟩)).symm
  · obtain ⟨hL1, hL2⟩ := (hL_eq (fun _ => ⟨L0, hL0_lt⟩)).mpr rfl
    refine ⟨fun _ => ⟨L0, hL0_lt⟩, hL1, hL2, ?_⟩
    simp_rw [ha_eq]
    by_cases hlt : cfg.indexAddr < ctx.w.length
    · rw [List.getElem?_eq_getElem hlt] at hin
      refine Or.inl ⟨fun _ => ⟨cfg.indexAddr, hlt⟩, rfl, ?_⟩
      cases hb : ctx.w[cfg.indexAddr] <;>
        [exact Or.inr ⟨rfl, hin.trans (congrArg some hb)⟩;
         exact Or.inl ⟨rfl, hin.trans (congrArg some hb)⟩]
    · exact Or.inr ⟨fun ⟨ua, hua⟩ => hlt (hua ▸ (ua ()).isLt),
        hin.trans (List.getElem?_eq_none (by omega))⟩

/-! ### Pure alternating-phase dynamics -/

private theorem isHalted_ne_mode (M : RandomAccessAltMachine k State) {q : State}
    (h : M.IsHalted q) (mode : Bool) : M.kind q ≠ if mode then .universal else .existential := by
  rcases h with h | h <;> cases mode <;> simp only [h, Bool.false_eq_true, ↓reduceIte,
    ne_eq, reduceCtorEq, not_false_eq_true]

private theorem not_isHalted_of_mode (M : RandomAccessAltMachine k State) {q : State}
    {mode : Bool} (h : M.kind q = if mode then .universal else .existential) : ¬ M.IsHalted q :=
  fun hh => isHalted_ne_mode M hh mode h

/-- Single-mode phase exit from `(tPrev, coins)` to `(tNext, coins')` within horizon `T`. -/
private def PhaseExit (M : RandomAccessAltMachine k State) (input : List Bool)
    (mode : Bool) (tPrev T : ℕ) (coins : ℕ → Bool) (tNext : ℕ) (coins' : ℕ → Bool) : Prop :=
  tPrev ≤ tNext ∧ tNext ≤ T ∧ (∀ s < tPrev, coins' s = coins s) ∧
  (∀ s, tPrev ≤ s → s < tNext →
    M.kind (runAt M input coins' s).state = if mode then .universal else .existential) ∧
  M.kind (runAt M input coins' tNext).state ≠ if mode then .universal else .existential

private theorem altCount_ge_one_of_mode_switch (M : RandomAccessAltMachine k State)
    {input : List Bool} {coins : List Bool} {cfg : RandomAccessAltCfg k State}
    {kd₁ kd₂ : AltStateKind}
    (hsw : (kd₁ = .existential ∧ kd₂ = .universal) ∨ (kd₁ = .universal ∧ kd₂ = .existential))
    (hstart : M.kind cfg.state = kd₁)
    (hend : M.kind (M.stepCoins input coins cfg).state = kd₂) :
    1 ≤ M.altCount input coins cfg := by
  induction coins generalizing cfg with
  | nil => rw [RandomAccessAltMachine.stepCoins_nil, hstart] at hend
           rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hend
  | cons b bs ih =>
    simp only [RandomAccessAltMachine.altCount_cons, RandomAccessAltMachine.stepCoins_cons]
      at hend ⊢
    cases hk' : M.kind (M.next input b cfg).state with
    | accept | reject =>
      rw [stepCoins_of_halted M input bs (by simp only [RandomAccessAltMachine.IsHalted, hk',
        true_or, or_true]), hk'] at hend
      rcases hsw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hend
    | existential =>
      rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := ih hk' hend; omega
      · simp only [RandomAccessAltMachine.altStep, hstart, hk']; omega
    | universal =>
      rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [RandomAccessAltMachine.altStep, hstart, hk']; omega
      · have := ih hk' hend; omega

/-- Target quantifier over `PhaseExit` for mode `mode` starting at `(tPrev, coins)`. -/
private abbrev PhaseGoal (M : RandomAccessAltMachine k State) (input : List Bool)
    (mode : Bool) (tPrev T : ℕ) (coins : ℕ → Bool) : Prop :=
  if mode then
    ∀ tNext coins', PhaseExit M input true tPrev T coins tNext coins' →
      M.AcceptsWithin input (T - tNext) (runAt M input coins' tNext)
  else
    ∃ tNext coins', PhaseExit M input false tPrev T coins tNext coins' ∧
      M.AcceptsWithin input (T - tNext) (runAt M input coins' tNext)

/-- Unified characterization of acceptance via single-mode phase exits. -/
private theorem acceptsWithin_iff_phaseExit (M : RandomAccessAltMachine k State)
    {input : List Bool} {mode : Bool} {tPrev T : ℕ} {coins : ℕ → Bool} (h1 : tPrev ≤ T)
    (hhalt : ∀ bs : List Bool, bs.length = T - tPrev →
      M.IsHalted (M.stepCoins input bs (runAt M input coins tPrev)).state) :
    M.AcceptsWithin input (T - tPrev) (runAt M input coins tPrev) ↔
      PhaseGoal M input mode tPrev T coins := by
  have hdone {tP : ℕ} {c : ℕ → Bool} (htP : tP ≤ T)
      (hk : M.kind (runAt M input c tP).state ≠ if mode then .universal else .existential) :
      M.AcceptsWithin input (T - tP) (runAt M input c tP) ↔ PhaseGoal M input mode tP T c := by
    have hself : PhaseExit M input mode tP T c tP c :=
      ⟨le_rfl, htP, fun _ _ => rfl, fun _ _ _ => by omega, hk⟩
    have huniq {tN c'} (he : PhaseExit M input mode tP T c tN c') :
        tN = tP ∧ runAt M input c' tN = runAt M input c tP :=
      have ht : tN = tP := le_antisymm (not_lt.mp fun hlt =>
        hk ((runAt_congr M input he.2.2.1) ▸ he.2.2.2.1 tP le_rfl hlt)) he.1
      ⟨ht, ht.symm ▸ runAt_congr M input he.2.2.1⟩
    cases mode <;> simp only [PhaseGoal, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun h => ⟨tP, c, hself, h⟩,
        fun ⟨_, _, he, h⟩ => match huniq he with | ⟨rfl, hr⟩ => hr.symm ▸ h⟩
    · exact ⟨fun h _ _ he => match huniq he with | ⟨rfl, hr⟩ => hr ▸ h, fun h => h tP c hself⟩
  obtain ⟨d, hd⟩ : ∃ d, T - tPrev = d := ⟨T - tPrev, rfl⟩
  induction d generalizing tPrev coins with
  | zero => exact hdone h1 (isHalted_ne_mode M (hhalt [] (by simp only [List.length_nil, hd])) mode)
  | succ d ih =>
    by_cases hk : M.kind (runAt M input coins tPrev).state =
        if mode then .universal else .existential
    · let coins1 (b : Bool) (s : ℕ) : Bool := if s = tPrev then b else coins s
      have hnext1 (b : Bool) :
          runAt M input (coins1 b) (tPrev + 1) = M.next input b (runAt M input coins tPrev) := by
        have hcongr := runAt_congr M input (c₁ := coins1 b) (c₂ := coins) (t := tPrev)
          fun s hs => by simp only [coins1, ne_of_lt hs, ↓reduceIte]
        simp only [runAt, hcongr, coins1, ↓reduceIte]
      have hpe_iff (b : Bool) (tNext : ℕ) (coins' : ℕ → Bool) :
          (PhaseExit M input mode tPrev T coins tNext coins' ∧ coins' tPrev = b) ↔
            PhaseExit M input mode (tPrev + 1) T (coins1 b) tNext coins' := by
        refine ⟨fun ⟨⟨hpt, htT, hca, hstay, hexit⟩, rfl⟩ =>
          ⟨lt_of_le_of_ne hpt fun heq => hexit (heq ▸ (runAt_congr M input hca).symm ▸ hk),
            htT, fun s hs => if hsp : s = tPrev then by simp only [coins1, hsp, ↓reduceIte]
              else by simp only [coins1, hsp, ↓reduceIte, hca s (by omega)],
            fun s hs1 hs2 => hstay s (by omega) hs2, hexit⟩,
          fun ⟨hpt, htT, hca, hstay, hexit⟩ => ?_⟩
        have hca' (s : ℕ) (hs : s < tPrev) : coins' s = coins s := by
          simp only [coins1, ne_of_lt hs, ↓reduceIte, hca s (by omega)]
        exact ⟨⟨by omega, htT, hca', fun s hs1 hs2 => if hsp : s = tPrev then
            hsp ▸ (runAt_congr M input hca').symm ▸ hk else hstay s (by omega) hs2, hexit⟩,
          by simpa only [coins1, ↓reduceIte] using hca tPrev (Nat.lt_succ_self _)⟩
      have hstep_ih (b : Bool) :
          M.AcceptsWithin input d (M.next input b (runAt M input coins tPrev)) ↔
            PhaseGoal M input mode (tPrev + 1) T (coins1 b) := by
        rw [← hnext1 b, show d = T - (tPrev + 1) by omega]
        exact ih (tPrev := tPrev + 1) (coins := coins1 b) (by omega)
          (fun bs hbs => (hnext1 b).symm ▸ hhalt (b :: bs) (by simp only [List.length_cons]; omega))
          (by omega)
      rw [hd, RandomAccessAltMachine.AcceptsWithin, hk]
      cases mode <;> simp only [PhaseGoal, Bool.false_eq_true, ↓reduceIte] at hstep_ih ⊢
      · exact ⟨fun ⟨b, hb⟩ => let ⟨tN, c', he, ha⟩ := (hstep_ih b).mp hb
            ⟨tN, c', ((hpe_iff ..).mpr he).1, ha⟩,
          fun ⟨tN, c', he, ha⟩ => ⟨c' tPrev,
            (hstep_ih _).mpr ⟨tN, c', (hpe_iff ..).mp ⟨he, rfl⟩, ha⟩⟩⟩
      · exact ⟨fun h tN c' he => (hstep_ih _).mp (h _) tN c' ((hpe_iff ..).mp ⟨he, rfl⟩),
          fun h b => (hstep_ih b).mpr fun tN c' he => h tN c' ((hpe_iff ..).mpr he).1⟩
    · exact hdone h1 hk

private theorem remRuns_of_mode_switch (M : RandomAccessAltMachine k State) {w : List Bool}
    {T remAlt : ℕ} {mode : Bool} {tPrev tNext : ℕ} {coins coins' : ℕ → Bool}
    (ht1 : tPrev ≤ tNext) (ht2 : tNext ≤ T) (hca : ∀ s < tPrev, coins' s = coins s)
    (hkPrev : M.kind (runAt M w coins tPrev).state = (if mode then .universal else .existential))
    (hnextMode : M.kind (runAt M w coins' tNext).state =
      (if !mode then .universal else .existential))
    (hruns : ∀ bs : List Bool, bs.length = T - tPrev →
      M.IsHalted (M.stepCoins w bs (runAt M w coins tPrev)).state ∧
      M.altCount w bs (runAt M w coins tPrev) ≤ remAlt) :
    1 ≤ remAlt ∧
    ∀ bs : List Bool, bs.length = T - tNext →
      M.IsHalted (M.stepCoins w bs (runAt M w coins' tNext)).state ∧
      M.altCount w bs (runAt M w coins' tNext) ≤ remAlt - 1 := by
  let seg := List.ofFn fun i : Fin (tNext - tPrev) => coins' (tPrev + i.val)
  have hstep : M.stepCoins w seg (runAt M w coins tPrev) = runAt M w coins' tNext := by
    rw [← runAt_congr M w hca, ← runAt_add, Nat.add_sub_of_le ht1]
  have hge1 : 1 ≤ M.altCount w seg (runAt M w coins tPrev) := by
    cases mode <;>
      exact altCount_ge_one_of_mode_switch M (by simp) hkPrev (hstep.symm ▸ hnextMode)
  have hseg (bs : List Bool) (hbs : bs.length = T - tNext) :
      M.IsHalted (M.stepCoins w bs (runAt M w coins' tNext)).state ∧
      M.altCount w seg (runAt M w coins tPrev) +
        M.altCount w bs (runAt M w coins' tNext) ≤ remAlt := by
    obtain ⟨hh, ha⟩ := hruns (seg ++ bs)
      (by simp only [List.length_append, seg, List.length_ofFn, hbs]; omega)
    exact ⟨by rwa [stepCoins_append, hstep] at hh, by rwa [altCount_append, hstep] at ha⟩
  exact ⟨le_trans hge1 (le_trans (Nat.le_add_right _ _)
      (hseg (List.replicate (T - tNext) false) List.length_replicate).2),
    fun bs hbs => ⟨(hseg bs hbs).1,
      Nat.le_sub_of_add_le' (le_trans (Nat.add_le_add_right hge1 _) (hseg bs hbs).2)⟩⟩

private theorem accept_or_flip_mode (M : RandomAccessAltMachine k State) {w : List Bool} {t : ℕ}
    {cfg : RandomAccessAltCfg k State} {mode : Bool}
    (hexit : M.kind cfg.state ≠ if mode then .universal else .existential)
    (hacc : M.AcceptsWithin w t cfg) :
    M.kind cfg.state = .accept ∨ M.kind cfg.state = if !mode then .universal else .existential := by
  cases hkn : M.kind cfg.state with
  | accept => exact Or.inl rfl
  | reject => exact absurd hacc (not_acceptsWithin_of_reject M w t hkn)
  | existential | universal => right; cases mode <;> simp_all

/-! ### Phase soundness, completeness, and quantifier lifting -/

section SimPhases

variable [Finite State] {M : RandomAccessAltMachine k State} {Q S B : ℕ}

/-- Unified soundness and completeness for `stepValidFormula` at step `s → s + 1`. -/
private theorem realize_stepValidFormula_iff
    (ctx : SimCtx M Q S B) {coins : ℕ → Bool} {s : ℕ} (hsB : s < B * ctx.h)
    {trVal : TraceVar k S B → Fin ctx.w.length}
    (hmatchS : TraceMatchesRun M ctx.eState ctx.w ctx.h coins s trVal)
    (hnhalt : ¬ M.IsHalted (runAt M ctx.w coins s).state)
    (hcoin : coins s = trBit ctx.h trVal .choice s)
    {α : Type*} (hT : WordTerm α) (trT : TraceVar k S B → WordTerm α) (sT sNextT : WordTerm α)
    (v : α → Fin ctx.w.length) :
    letI : (wordLanguage Bool).Structure (Fin ctx.w.length) := wordStructure ctx.w
    letI : Fact (2 ≤ ctx.w.length) := ⟨ctx.hw⟩
    (hT.realize v).val = ctx.h → (sT.realize v).val = s → (sNextT.realize v).val = s + 1 →
    (∀ p, (trT p).realize v = trVal p) →
    (ctx.Realize (stepValidFormula M ctx.eState hT trT sT sNextT) v ↔
      trStateAt ctx.eState ctx.h trVal (s + 1) (runAt M ctx.w coins (s + 1)).state ∧
      trOpt ctx.h trVal .inPres .inBit s = ctx.w[(runAt M ctx.w coins s).indexAddr]? ∧
      ∀ tp : TapeIdx k,
        trBit ctx.h trVal (.tapeMoveR tp) s =
          decide (actDirAt (stepAct M ctx.w coins s) tp = .pos) ∧
        trBit ctx.h trVal (.tapeMoveL tp) s =
          decide (actDirAt (stepAct M ctx.w coins s) tp = .neg) ∧
        trOpt ctx.h trVal (.tapeWritePres tp) (.tapeWriteBit tp) s =
          actWriteAt (stepAct M ctx.w coins s) tp) := by
  let : (wordLanguage Bool).Structure (Fin ctx.w.length) := wordStructure ctx.w
  have : Fact (2 ≤ ctx.w.length) := ⟨ctx.hw⟩
  let : Fintype State := Fintype.ofFinite State
  intro hhv hsv hsNv htrv
  set cfg := runAt M ctx.w coins s
  have hnextSt : (runAt M ctx.w coins (s + 1)).state = (stepAct M ctx.w coins s).nextState := by
    change (M.next ctx.w (coins s) cfg).state = _
    rw [M.next_of_live ctx.w (coins s) (isLive_of_not_isHalted M hnhalt)]; rfl
  have hlast (tp : TapeIdx k) (sym : Option Bool) :
      (trLastWrite (k := k) hT trT tp sT sym).Realize v ↔
        cfgTapeAt cfg tp (cfgPosAt cfg tp) = sym := by
    obtain ⟨hp, ht⟩ := hmatchS.pos_and_tape tp s le_rfl
    rw [trLastWrite, realize_lastTapeWrite _ _ _ _ _ _ _ _ (hhv ▸ ctx.hhpos) (hhv ▸ ctx.hpow)
      (by rw [hhv]; have := ctx.h2space; omega) (hhv ▸ hsv ▸ hsB.le)]
    simp only [hhv, hsv, htrv]
    change trTape ctx.h trVal tp s (trPos ctx.h trVal tp s) = sym ↔ _; rw [hp, ht]
  have hchoice (b : Bool) :
      ((if b then trBitAt hT trT .choice sT else (trBitAt hT trT .choice sT).not).Realize v) ↔
      b = coins s := by
    rw [hcoin]; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Formula.realize_not, realize_packedBit_iff,
        hhv, hsv, htrv, trBit]
      exact ⟨fun h => (Bool.eq_false_iff.mpr h).symm, fun h => Bool.eq_false_iff.mp h.symm⟩
    · simp only [↓reduceIte, realize_packedBit_iff, hhv, hsv, htrv, trBit, eq_comm]
  have hidx := realize_indexQueryFormula ctx hsB hmatchS hT trT sT v hhv hsv htrv
  rw [SimCtx.Realize] at hidx
  rw [SimCtx.Realize, stepValidFormula, Formula.realize_inf, hidx]
  simp only [Formula.realize_iSup, Formula.realize_inf, Formula.realize_iInf,
    realize_stateAtFormula, trOptAt, realize_optBoolAt, realize_dirAtFormula, hlast, hchoice,
    hhv, hsv, hsNv, htrv, trOpt, trBit, hnextSt]
  constructor
  · rintro ⟨hin, q, ib, idxSym, wSyms, b, ⟨⟨⟨⟨⟨hqst, hib⟩, rfl⟩, hread⟩, hqnext⟩, hwr⟩⟩
    obtain rfl : q = cfg.state :=
      (stateAt_unique ctx.eState ctx.hS ctx.h s trVal (hmatchS.state_eq s le_rfl) hqst).symm
    obtain rfl : ib = ctx.w[cfg.indexAddr]? := hib.symm.trans hin
    obtain rfl : idxSym = cfg.indexTape cfg.indexPos := (hread (.inl ())).symm
    obtain rfl : wSyms = fun i => cfg.workTapes i (cfg.workTapePos i) :=
      funext fun i => (hread (.inr i)).symm
    exact ⟨hqnext, hin, fun tp => ⟨(hwr tp).1.1, (hwr tp).1.2, (hwr tp).2⟩⟩
  · rintro ⟨hqnext, hin, hwr⟩
    exact ⟨hin, cfg.state, ctx.w[cfg.indexAddr]?, cfg.indexTape cfg.indexPos,
      fun i => cfg.workTapes i (cfg.workTapePos i), coins s,
      ⟨⟨⟨⟨⟨hmatchS.state_eq s le_rfl, hin⟩, rfl⟩, fun tp => by cases tp <;> rfl⟩, hqnext⟩,
       fun tp => ⟨⟨(hwr tp).1, (hwr tp).2.1⟩, (hwr tp).2.2⟩⟩⟩

/-- Soundness of `validPhaseFormula`. -/
private theorem validPhase_sound (ctx : SimCtx M Q S B) {mode : Bool} {tPrev : ℕ}
    (htPrev : tPrev ≤ ctx.T) {coins : ℕ → Bool} {trPrev trNext : TraceVar k S B → Fin ctx.w.length}
    {tNext : Fin ctx.w.length}
    (hmatchPrev : TraceMatchesRun M ctx.eState ctx.w ctx.h coins tPrev trPrev)
    (hvalid : ctx.Realize (validPhaseFormula M ctx.eState mode)
      (ctx.extVal htPrev trPrev tNext trNext)) :
    let coins' : ℕ → Bool := fun s =>
      if s < tPrev then coins s else trBit ctx.h trNext .choice s
    PhaseExit M ctx.w mode tPrev ctx.T coins tNext.val coins' ∧
    TraceMatchesRun M ctx.eState ctx.w ctx.h coins' tNext.val trNext := by
  let : (wordLanguage Bool).Structure (Fin ctx.w.length) := wordStructure ctx.w
  have : Fact (2 ≤ ctx.w.length) := ⟨ctx.hw⟩
  intro coins'
  rw [SimCtx.Realize, validPhaseFormula] at hvalid
  simp only [Formula.realize_inf, Formula.realize_not, realize_le, Term.realize_var,
    Fin.le_def, realize_traceAgreeFormula] at hvalid
  obtain ⟨⟨⟨⟨hpt, htT⟩, ⟨hchA, hstA⟩⟩, hsteps⟩, hnotEnd⟩ := hvalid
  change tPrev ≤ tNext.val at hpt; change tNext.val ≤ ctx.T at htT
  have hcoins_lt : ∀ s < tPrev, coins' s = coins s := fun s hs => by
    simp only [coins', hs, ↓reduceIte]
  have hch_agree (s : ℕ) (hs : s < tPrev) (ch : TraceChan k S) :
      trBit ctx.h trNext ch s = trBit ctx.h trPrev ch s :=
    (hchA ⟨s, lt_trans (lt_of_lt_of_le hs (htPrev.trans ctx.hTB.le)) ctx.space_lt⟩ hs ch).symm
  have hmatch_at (m : ℕ) (hm1 : tPrev ≤ m) (hm2 : m ≤ tNext.val) :
      TraceMatchesRun M ctx.eState ctx.w ctx.h coins' m trNext ∧
      (∀ s, tPrev ≤ s → s < m →
        M.kind (runAt M ctx.w coins' s).state = if mode then .universal else .existential) := by
    induction m, hm1 using Nat.le_induction with
    | base =>
      exact ⟨hmatchPrev.of_piecewise hcoins_lt hch_agree
          (fun s hs1 hs2 b => by
            obtain rfl : s = tPrev := by omega
            rw [runAt_congr M ctx.w hcoins_lt]
            exact (hstA b).symm.trans (hmatchPrev.state_eq s le_rfl b))
          (fun _ _ _ => by omega), fun _ _ _ => by omega⟩
    | succ m hm1 ih =>
      obtain ⟨hmatchM, hkM⟩ := ih (Nat.le_of_succ_le hm2)
      have hmB : m < B * ctx.h := lt_of_lt_of_le hm2 (htT.trans ctx.hTB.le)
      fo_simp [not_le, Fin.le_def, Fin.lt_def] at hsteps
      obtain ⟨hkindM, uSucc, hadd, hsv⟩ :=
        hsteps (fun _ => ⟨m, lt_trans hmB ctx.space_lt⟩) ⟨hm1, hm2⟩
      have hkm : M.kind (runAt M ctx.w coins' m).state =
          if mode then .universal else .existential :=
        (realize_kindAtFormula M ctx.eState ctx.hS (hmatchM.state_eq m le_rfl) rfl rfl
          (fun _ => rfl)).mp hkindM
      have hcoinM : coins' m = trBit ctx.h trNext .choice m := by
        simp only [coins', show ¬ m < tPrev by omega, ↓reduceIte]
      obtain ⟨hqnext, hinM, hwrM⟩ := (realize_stepValidFormula_iff ctx hmB hmatchM
        (not_isHalted_of_mode M hkm) hcoinM _ _ _ _ _ rfl rfl
        (by simpa only [Term.realize_var, Sum.elim_inr] using hadd.symm) (fun _ => rfl)).mp hsv
      refine ⟨hmatchM.of_piecewise (fun _ _ => rfl) (fun _ _ _ => rfl)
          (fun s hs1 hs2 => if hsm : s = m then hsm ▸ hmatchM.state_eq m le_rfl
            else (show s = m + 1 by omega) ▸ hqnext)
          (fun s hs1 hs2 => by
            obtain rfl : s = m := by omega
            exact ⟨not_isHalted_of_mode M hkm, hcoinM.symm, hinM, fun tp => (hwrM tp).1,
              fun tp => (hwrM tp).2.1, fun tp => (hwrM tp).2.2⟩),
        fun s hs1 hs2 => if hsm : s < m then hkM s hs1 hsm else (show s = m by omega) ▸ hkm⟩
  obtain ⟨hmatchEnd, hkindRange⟩ := hmatch_at tNext.val hpt le_rfl
  exact ⟨⟨hpt, htT, hcoins_lt, hkindRange,
    fun hkeq => hnotEnd ((realize_kindAtFormula M ctx.eState ctx.hS
      (hmatchEnd.state_eq tNext.val le_rfl) rfl rfl (fun _ => rfl)).mpr hkeq)⟩, hmatchEnd⟩

/-- Pack an extension of `trPrev` keeping `trPrev` on `s < tPrev` and `runAt M w coins'` on
`s ≥ tPrev`. -/
private def packExtTrace (M : RandomAccessAltMachine k State) {n Q S B : ℕ}
    (eState : State ≃ Fin Q) (w : List Bool) (h : ℕ) (hpow : 2 ^ h < n) (tPrev : ℕ)
    (trPrev : TraceVar k S B → Fin n) (coins' : ℕ → Bool) : TraceVar k S B → Fin n :=
  fun (ch, r) =>
    let fresh := packRunTrace M (S := S) (B := B) eState w h hpow coins'
    let f (s : ℕ) : Bool := if s < tPrev then trBit h trPrev ch s else trBit h fresh ch s
    ⟨packWords f h B r, lt_trans (packWords_lt f h B r) hpow⟩

/-- Completeness of `validPhaseFormula`. -/
private theorem validPhase_complete (ctx : SimCtx M Q S B) {mode : Bool} {tPrev tNext : ℕ}
    {coins coins' : ℕ → Bool} {trPrev : TraceVar k S B → Fin ctx.w.length}
    (hmatchPrev : TraceMatchesRun M ctx.eState ctx.w ctx.h coins tPrev trPrev)
    (hex : PhaseExit M ctx.w mode tPrev ctx.T coins tNext coins') :
    let trNext := packExtTrace M ctx.eState ctx.w ctx.h ctx.hpow tPrev trPrev coins'
    TraceMatchesRun M ctx.eState ctx.w ctx.h coins' tNext trNext ∧
    ctx.Realize (validPhaseFormula M ctx.eState mode)
      (ctx.extVal (hex.1.trans hex.2.1) trPrev (ctx.stepFin hex.2.1) trNext) := by
  let : (wordLanguage Bool).Structure (Fin ctx.w.length) := wordStructure ctx.w
  have : Fact (2 ≤ ctx.w.length) := ⟨ctx.hw⟩
  obtain ⟨htPrev, htNext, hcoins, hstay, hexit⟩ := hex
  set trNext := packExtTrace M ctx.eState ctx.w ctx.h ctx.hpow tPrev trPrev coins'
  have hlive : ∀ s < tNext, ¬ M.IsHalted (runAt M ctx.w coins' s).state := fun s hs =>
    if hsp : s < tPrev then (runAt_congr M ctx.w fun u hu => hcoins u (lt_trans hu hsp)).symm ▸
      (hmatchPrev.step_eq s hsp).live
    else not_isHalted_of_mode M (hstay s (by omega) hs)
  set fresh := packRunTrace M (S := S) (B := B) ctx.eState ctx.w ctx.h ctx.hpow coins'
  have hfresh := traceMatchesRun_packRunTrace M (S := S) (B := B) ctx.eState ctx.w ctx.h
    ctx.hpow coins' tNext (lt_of_le_of_lt htNext ctx.hTB) hlive
  have hbit (ch : TraceChan k S) {s : ℕ} (hs : s < B * ctx.h) :
      trBit ctx.h trNext ch s =
        if s < tPrev then trBit ctx.h trPrev ch s else trBit ctx.h fresh ch s := by
    simpa only [trNext, packExtTrace, trBit] using readPackedBit_packWords _ hs
  have hbit_lt {s : ℕ} (hs : s < tPrev) (ch : TraceChan k S) :
      trBit ctx.h trNext ch s = trBit ctx.h trPrev ch s := by
    rw [hbit ch (lt_of_lt_of_le hs (htPrev.trans (htNext.trans ctx.hTB.le))), ite_eq_left hs]
  have hmatchNext : TraceMatchesRun M ctx.eState ctx.w ctx.h coins' tNext trNext :=
    hmatchPrev.of_piecewise hcoins (fun _ hs => hbit_lt hs)
      (fun s hs1 hs2 b => (hbit _ (lt_of_le_of_lt hs2 (lt_of_le_of_lt htNext ctx.hTB))).trans
        ((ite_eq_right (by omega)).trans (hfresh.state_eq s hs2 b)))
      (fun s hs1 hs2 => (hfresh.step_eq s hs2).congr (fun _ _ => rfl) fun ch =>
        (hbit ch (lt_trans hs2 (lt_of_le_of_lt htNext ctx.hTB))).trans (ite_eq_right (by omega)))
  refine ⟨hmatchNext, ?_⟩
  rw [SimCtx.Realize, validPhaseFormula]
  simp only [Formula.realize_inf, Formula.realize_not, realize_le, Term.realize_var, Fin.le_def,
    realize_traceAgreeFormula]
  refine ⟨⟨⟨⟨htPrev, htNext⟩, ⟨fun _ hu ch => (hbit_lt hu ch).symm, fun b =>
      (hmatchPrev.state_eq tPrev le_rfl b).trans
        (runAt_congr M ctx.w hcoins ▸ hmatchNext.state_eq tPrev htPrev b).symm⟩⟩, ?_⟩,
    fun hkeq => hexit ((realize_kindAtFormula M ctx.eState ctx.hS
      (hmatchNext.state_eq tNext le_rfl) rfl rfl (fun _ => rfl)).mp hkeq)⟩
  fo_simp [not_le, Fin.le_def, Fin.lt_def]
  rintro us ⟨hs1, hs2⟩
  set s := (us ()).val
  have hsm := hmatchNext.step_eq s hs2
  exact ⟨(realize_kindAtFormula M ctx.eState ctx.hS (hmatchNext.state_eq s hs2.le) rfl rfl
    (fun _ => rfl)).mpr (hstay s hs1 hs2),
    fun _ => ⟨s + 1, lt_of_le_of_lt
      (Nat.succ_le_of_lt (lt_trans hs2 (lt_of_le_of_lt htNext ctx.hTB))) ctx.space_lt⟩, rfl,
    (realize_stepValidFormula_iff ctx (lt_trans hs2 (lt_of_le_of_lt htNext ctx.hTB))
      (hmatchNext.take hs2.le) hsm.live hsm.choice_eq.symm
      _ _ _ _ _ rfl rfl rfl (fun _ => rfl)).mpr
      ⟨hmatchNext.state_eq (s + 1) hs2, hsm.in_eq,
       fun tp => ⟨hsm.dirR_eq tp, hsm.dirL_eq tp, hsm.write_eq tp⟩⟩⟩

/-- Outer quantifier lift for `phaseFormula_iff`. -/
private theorem phaseQuant_iff (ctx : SimCtx M Q S B) (mode : Bool) (tPrev : ℕ)
    (htPrev : tPrev ≤ ctx.T) (coins : ℕ → Bool) (trPrev : TraceVar k S B → Fin ctx.w.length)
    (hmatchPrev : TraceMatchesRun M ctx.eState ctx.w ctx.h coins tPrev trPrev)
    (hhalt : ∀ bs : List Bool, bs.length = ctx.T - tPrev →
      M.IsHalted (M.stepCoins ctx.w bs (runAt M ctx.w coins tPrev)).state)
    (body : WordFormula ((Fin 3 ⊕ TraceVar k S B) ⊕ (Unit ⊕ TraceVar k S B)))
    (hbody : ∀ (tNext : Fin ctx.w.length) (trNext : TraceVar k S B → Fin ctx.w.length)
      (coins' : ℕ → Bool), PhaseExit M ctx.w mode tPrev ctx.T coins tNext.val coins' →
      TraceMatchesRun M ctx.eState ctx.w ctx.h coins' tNext.val trNext →
      (ctx.Realize body (ctx.extVal htPrev trPrev tNext trNext) ↔
        M.AcceptsWithin ctx.w (ctx.T - tNext.val) (runAt M ctx.w coins' tNext.val))) :
    ctx.Realize (phaseQuant M ctx.eState mode body) (ctx.phaseVal htPrev trPrev) ↔
      M.AcceptsWithin ctx.w (ctx.T - tPrev) (runAt M ctx.w coins tPrev) := by
  let : (wordLanguage Bool).Structure (Fin ctx.w.length) := wordStructure ctx.w
  have : Fact (2 ≤ ctx.w.length) := ⟨ctx.hw⟩
  have hu_split (u : Unit ⊕ TraceVar k S B → Fin ctx.w.length) :
      u = Sum.elim (fun _ => u (.inl ())) (fun p => u (.inr p)) :=
    funext fun x => by rcases x with ⟨⟩ | p <;> rfl
  let uOf {tN : ℕ} (ht : tN ≤ ctx.T) (c' : ℕ → Bool) : Unit ⊕ TraceVar k S B → Fin ctx.w.length :=
    Sum.elim (fun _ => ctx.stepFin ht)
      (packExtTrace M ctx.eState ctx.w ctx.h ctx.hpow tPrev trPrev c')
  rw [acceptsWithin_iff_phaseExit M (mode := mode) htPrev hhalt]
  cases mode <;> simp only [SimCtx.Realize, phaseQuant, Bool.false_eq_true, ↓reduceIte,
    Formula.realize_iExs, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp]
  · refine ⟨fun ⟨u, hval, hb⟩ => ?_, fun ⟨tNext, coins', hex, haccEnd⟩ => ?_⟩
    · rw [hu_split u] at hval hb
      obtain ⟨hex, hmatchEnd⟩ := validPhase_sound ctx (mode := false) htPrev hmatchPrev hval
      exact ⟨_, _, hex, (hbody _ _ _ hex hmatchEnd).mp hb⟩
    · obtain ⟨hmatchNext, hval⟩ := validPhase_complete ctx (mode := false) hmatchPrev hex
      exact ⟨uOf hex.2.1 coins', hval,
        (hbody (ctx.stepFin hex.2.1) _ coins' hex hmatchNext).mpr haccEnd⟩
  · refine ⟨fun hall tNext coins' hex => ?_, fun hall u hval => ?_⟩
    · obtain ⟨hmatchNext, hval⟩ := validPhase_complete ctx (mode := true) hmatchPrev hex
      exact (hbody (ctx.stepFin hex.2.1) _ coins' hex hmatchNext).mp
        (hall (uOf hex.2.1 coins') hval)
    · rw [hu_split u] at hval ⊢
      obtain ⟨hex, hmatchEnd⟩ := validPhase_sound ctx (mode := true) htPrev hmatchPrev hval
      exact (hbody _ _ _ hex hmatchEnd).mpr (hall _ _ hex)

/-- Main phase-induction equivalence for `phaseFormula`. -/
private theorem phaseFormula_iff (ctx : SimCtx M Q S B) :
    ∀ (remAlt : ℕ) (mode : Bool) (tPrev : ℕ) (htPrev : tPrev ≤ ctx.T)
      (coins : ℕ → Bool) (trPrev : TraceVar k S B → Fin ctx.w.length),
      TraceMatchesRun M ctx.eState ctx.w ctx.h coins tPrev trPrev →
      M.kind (runAt M ctx.w coins tPrev).state = (if mode then .universal else .existential) →
      (∀ bs : List Bool, bs.length = ctx.T - tPrev →
        M.IsHalted (M.stepCoins ctx.w bs (runAt M ctx.w coins tPrev)).state ∧
        M.altCount ctx.w bs (runAt M ctx.w coins tPrev) ≤ remAlt) →
      (ctx.Realize (phaseFormula M ctx.eState remAlt mode) (ctx.phaseVal htPrev trPrev) ↔
        M.AcceptsWithin ctx.w (ctx.T - tPrev) (runAt M ctx.w coins tPrev)) := by
  let : (wordLanguage Bool).Structure (Fin ctx.w.length) := wordStructure ctx.w
  have : Fact (2 ≤ ctx.w.length) := ⟨ctx.hw⟩
  intro remAlt
  induction remAlt with
  | zero =>
    intro mode tPrev htPrev coins trPrev hmatchPrev hkPrev hruns
    refine phaseQuant_iff ctx mode tPrev htPrev coins trPrev hmatchPrev
      (fun bs hbs => (hruns bs hbs).1) _ fun tNext trNext coins' hex hmatchEnd => ?_
    rw [SimCtx.Realize, realize_kindAtFormula M ctx.eState ctx.hS
      (hmatchEnd.state_eq tNext.val le_rfl) rfl rfl (fun _ => rfl)]
    exact ⟨acceptsWithin_of_accept M ctx.w _, fun haccEnd =>
      (accept_or_flip_mode M hex.2.2.2.2 haccEnd).resolve_right fun hnk => by
        have := (remRuns_of_mode_switch M hex.1 hex.2.1 hex.2.2.1 hkPrev hnk hruns).1; omega⟩
  | succ remAlt ih =>
    intro mode tPrev htPrev coins trPrev hmatchPrev hkPrev hruns
    refine phaseQuant_iff ctx mode tPrev htPrev coins trPrev hmatchPrev
      (fun bs hbs => (hruns bs hbs).1) _ fun tNext trNext coins' hex hmatchEnd => ?_
    simp only [SimCtx.Realize, Formula.realize_sup, Formula.realize_inf, Formula.realize_relabel]
    have hrelabel :
        (phaseFormula M ctx.eState remAlt (!mode)).Realize
          (ctx.extVal htPrev trPrev tNext trNext ∘ fun
            | .inl 0 => .inl (.inl 0) | .inl 1 => .inl (.inl 1)
            | .inl 2 => .inr (.inl ()) | .inr p => .inr (.inr p)) ↔
        ctx.Realize (phaseFormula M ctx.eState remAlt (!mode)) (ctx.phaseVal hex.2.1 trNext) :=
      iff_of_eq (congrArg _ (funext fun x => by
        rcases x with i | p
        · fin_cases i <;> rfl
        · rfl))
    have hkd (kd : AltStateKind) :=
      realize_kindAtFormula M ctx.eState ctx.hS (hmatchEnd.state_eq tNext.val le_rfl)
        (h := .var (.inl (.inl 0))) (tr := fun p => .var (.inr (.inr p)))
        (s := .var (.inr (.inl ()))) (v := ctx.extVal htPrev trPrev tNext trNext) (kd := kd)
        rfl rfl (fun _ => rfl)
    have hih hnk := ih (!mode) tNext.val hex.2.1 coins' trNext hmatchEnd hnk
      (remRuns_of_mode_switch M hex.1 hex.2.1 hex.2.2.1 hkPrev hnk hruns).2
    exact ⟨fun h => h.elim (fun ha => acceptsWithin_of_accept M ctx.w _ ((hkd .accept).mp ha))
        (fun ⟨hk, hc⟩ => (hih ((hkd _).mp hk)).mp (hrelabel.mp hc)),
      fun ha => (accept_or_flip_mode M hex.2.2.2.2 ha).elim (fun h => Or.inl ((hkd .accept).mpr h))
        (fun hnk => Or.inr ⟨(hkd _).mpr hnk, hrelabel.mpr ((hih hnk).mpr ha)⟩)⟩

end SimPhases

/-- Realization of `largeMachineSentence` on any word `w` large enough for `B`-word traces. -/
private theorem largeMachineSentence_realize_iff [Finite State]
    {M : RandomAccessAltMachine k State} {Q S B alt : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S) (hBpos : 1 ≤ B)
    {w : List Bool} (hw : 2 ≤ w.length) (hh2 : 2 ≤ Nat.log2 (w.length - 1))
    (hpow : 2 ^ Nat.log2 (w.length - 1) < w.length)
    (h2space : 2 * (B * Nat.log2 (w.length - 1)) + 2 < w.length)
    (hrunsT : M.RunsInTimeAndAlt w (B * Nat.log2 (w.length - 1) - 1) alt) :
    M.AcceptsWithin w (B * Nat.log2 (w.length - 1) - 1) M.initCfg ↔
      (largeMachineSentence M (S := S) eState B alt).Realize (ofWord w hw) := by
  set h := Nat.log2 (w.length - 1)
  set T := B * h - 1
  have hBh_pos : 1 ≤ B * h := by nlinarith
  let ctx : SimCtx M Q S B := ⟨eState, hS, w, hw, h, T, by omega, hpow, h2space, by omega⟩
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  have hmode_branch (mode : Bool)
      (hkq : M.kind M.q₀ = (if mode then .universal else .existential)) :
      M.AcceptsWithin w T M.initCfg ↔
        (largeMachineModeSentence M (S := S) eState B alt mode).Realize (ofWord w hw) := by
    rw [largeMachineModeSentence, Sentence.Realize]
    fo_simp [and_assoc, ← Fin.val_inj]
    have hparams (u : Fin 3 ⊕ TraceVar k S B → Fin w.length) :
        (2 ^ (u (.inl 0)).val ≤ w.length - 1 ∧ w.length - 1 < 2 ^ ((u (.inl 0)).val + 1) ∧
         (∃ bhu : Unit → Fin w.length, B * (u (.inl 0)).val = (bhu ()).val ∧
           (u (.inl 1)).val + 1 = (bhu ()).val) ∧ (u (.inl 2)).val = 0) ↔
        (u (.inl 0)).val = h ∧ (u (.inl 1)).val = T ∧ (u (.inl 2)).val = 0 := by
      have hn1 : w.length - 1 ≠ 0 := by omega
      refine ⟨fun ⟨h1, h2, ⟨_, hb1, hb2⟩, h3⟩ => ?_, fun ⟨h0, h1, h2⟩ =>
        ⟨h0 ▸ Nat.log2_self_le hn1, h0 ▸ (Nat.log2_lt hn1).mp (Nat.lt_succ_self h),
          ⟨fun _ => ⟨B * h, by omega⟩, by dsimp only; rw [h0],
            by dsimp only [T] at h1 ⊢; omega⟩, h2⟩⟩
      have hh_eq : (u (.inl 0)).val = h :=
        le_antisymm ((Nat.le_log2 hn1).mpr h1) (Nat.le_of_lt_succ ((Nat.log2_lt hn1).mpr h2))
      have : (u (.inl 1)).val + 1 = B * h := by rw [hb2, ← hb1, hh_eq]
      exact ⟨hh_eq, by dsimp only [T]; omega, h3⟩
    have hruns0 : ∀ bs : List Bool, bs.length = T - 0 →
        M.IsHalted (M.stepCoins w bs (runAt M w (fun _ => false) 0)).state ∧
        M.altCount w bs (runAt M w (fun _ => false) 0) ≤ alt := hrunsT
    refine ⟨fun hacc => ?_, fun ⟨u, hp1, hp2, hp3, hp4, hst0, hph⟩ => ?_⟩
    · let tr0 := packRunTrace M (S := S) (B := B) eState w h hpow (fun _ => false)
      have hm0 := traceMatchesRun_packRunTrace M (S := S) (B := B) eState w h hpow (fun _ => false)
        0 (by omega) (fun _ hs => by omega)
      obtain ⟨hp1, hp2, hp3, hp4⟩ :=
        (hparams (ctx.phaseVal (Nat.zero_le T) tr0)).mpr ⟨rfl, rfl, rfl⟩
      exact ⟨ctx.phaseVal (Nat.zero_le T) tr0, hp1, hp2, hp3, hp4,
        (realize_stateAtFormula eState _ _ _ M.q₀ _).mpr (hm0.state_eq 0 le_rfl),
        (phaseFormula_iff ctx alt mode 0 (Nat.zero_le T) (fun _ => false) tr0 hm0 hkq hruns0).mpr
          hacc⟩
    · obtain ⟨hu0, hu1, hu2⟩ := (hparams u).mp ⟨hp1, hp2, hp3, hp4⟩
      rw [realize_stateAtFormula] at hst0
      fo_simp [hu0, hu2] at hst0
      have hu_eq : u = ctx.phaseVal (Nat.zero_le T) (fun p => u (.inr p)) := funext fun x => by
        rcases x with i | p
        · fin_cases i <;> exact Fin.ext (by assumption)
        · rfl
      have hm0 : TraceMatchesRun M eState w h (fun _ => false) 0 (fun p => u (.inr p)) :=
        ⟨fun s hs b => (show s = 0 by omega) ▸ hst0 b, by omega⟩
      rw [hu_eq] at hph
      exact (phaseFormula_iff ctx alt mode 0 (Nat.zero_le T) (fun _ => false) _ hm0 hkq hruns0).mp
        hph
  unfold largeMachineSentence
  cases hkq : M.kind M.q₀ with
  | accept => simp only [Sentence.realize_top, iff_true]; exact acceptsWithin_of_accept M w T hkq
  | reject =>
    rw [Sentence.Realize, Formula.realize_bot, iff_false]
    exact not_acceptsWithin_of_reject M w T (cfg := M.initCfg) hkq
  | existential => exact hmode_branch false hkq
  | universal => exact hmode_branch true hkq

/-- **`BoundedAltLogTime ⊆ LH`**: every language decided by a bounded-alternation logarithmic-time
random-access machine is definable in `FO(≤, BIT)`. -/
public theorem BoundedAltLogTime_subset_LH {α : Type} (enc : α ↪ List Bool) :
    BoundedAltLogTime enc ⊆ LH enc := by
  rintro A ⟨k, State, hfin, M, c₁, c₂, alt, hdec⟩
  let Q := Nat.card State; let eState : State ≃ Fin Q := Finite.equivFin State; let S := Nat.size Q
  have hS (q : State) : (eState q).val < 2 ^ S := lt_trans (eState q).isLt (Nat.lt_size_self Q)
  let B := 2 * c₁ + c₂ + 2
  obtain ⟨N₀, hN₀5, hN₀⟩ := exists_large_threshold B
  let imgA : Set (List Bool) := {w | ∃ a, enc a = w ∧ a ∈ A}
  refine ⟨smallWordFormula imgA N₀ ⊔
      (largeLengthSentence N₀ ⊓ largeMachineSentence M (S := S) eState B alt),
    fun a ha => ?_⟩
  have hmem_img : enc a ∈ imgA ↔ a ∈ A :=
    ⟨fun ⟨a', heq, ha'⟩ => enc.injective heq ▸ ha', fun ha' => ⟨a, rfl, ha'⟩⟩
  rw [Sentence.realize_sup, realize_smallWordFormula, Sentence.realize_inf,
    realize_largeLengthSentence (by omega : 1 ≤ N₀)]
  by_cases hlt : (enc a).length < N₀
  · simp only [hlt, true_and, hmem_img, show ¬ N₀ ≤ (enc a).length by omega, false_and, or_false]
  · have hge : N₀ ≤ (enc a).length := by omega
    simp only [hlt, false_and, false_or, hge, true_and]
    obtain ⟨hh2, hpow, hlogn, h2space⟩ := hN₀ (enc a).length hge
    set h := Nat.log2 ((enc a).length - 1); set T := B * h - 1
    have htLeT : c₁ * (Nat.log2 (enc a).length + 1) + c₂ ≤ T := by
      have := Nat.mul_le_mul_left c₁ hlogn
      have : c₁ * (Nat.log2 (enc a).length + 1) + c₂ + 1 ≤ B * h := by dsimp only [B]; nlinarith
      omega
    obtain ⟨hruns0, hacc0⟩ := hdec a
    rw [hacc0, ← acceptsWithin_iff_of_halted M (enc a) htLeT fun bs hbs => (hruns0 bs hbs).1]
    exact largeMachineSentence_realize_iff eState hS (by dsimp only [B]; omega) ha hh2 hpow
      h2space (stepCoins_altCount_extend M (enc a) htLeT hruns0)

end MachineToFO

end Cslib.Complexity
