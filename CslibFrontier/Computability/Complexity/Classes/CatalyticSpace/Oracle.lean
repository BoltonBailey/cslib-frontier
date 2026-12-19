/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepMachine
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Program
public import CslibFrontier.Languages.Probabilistic.QueriesWith.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Tactic.Space

/-!
# Oracle catalytic space

Formalizes deterministic oracle catalytic Turing machines directly on the canonical
`Turing.MultiTapeMachine (k + 1) Bool State Unit Id` model ([KouckyMertzPyneSami2025],
arXiv:2504.08444v1, §2–§3, Definition 1 & Theorem 7), together with:

1. **Native oracle catalytic execution**:
   - `Cslib.Complexity.CatalyticStep.catalyticInitOracle`: preloads tape `Fin.last k` with the
     binary catalytic string `τ` and initializes the write-only oracle channel `()` to empty.
   - `Cslib.Complexity.CatalyticStep.stepWithOracle`: one deterministic step against a Boolean
     oracle `oracle : List Bool → Bool`, matching `OracleComp.interpret` of `runConfigFrom`
     (`stepWithOracle_iterate_eq_interpret_runConfigFrom`).
   - `Cslib.Complexity.CatalyticStep.DecidesCatalyticallyWithOracle`,
     `Cslib.Complexity.CSPACEWithOracle`, `Cslib.Complexity.CSPACEWithPromiseOracle`: deterministic
     catalytic space with a language or promise oracle, an explicit query-length bound `qLen`,
     fixed oracle answer-tape head `answerPos = 0`, and addressability `∀ n, c n ≤ 2 ^ s n`.
   - `Cslib.Complexity.CatalyticStep.DecidesCatalyticallyWithSingleOracleQuery`,
     `Cslib.Complexity.CSPACEWithSinglePromiseOracleQuery`: single-query oracle catalytic space
     whose catalyst restoration holds regardless of the oracle's answer (matching the §3 remark
     in [KouckyMertzPyneSami2025]).
2. **Abstract `CatalyticOracleStepMachine` model and space-computability combinators** (compiled
   into native `MultiTapeMachine` in
   `CslibFrontier/Computability/Complexity/Classes/CatalyticSpace/OracleStepMachine.lean`).

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §2–§3, Definition 1 & Theorem 7, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Native deterministic catalytic oracle execution -/

/-- Initial configuration of a `(k + 1)`-tape deterministic oracle machine with `k` blank clean
work tapes, tape `Fin.last k` preloaded with binary catalyst `τ`, and empty oracle channel `()`. -/
@[expose] def catalyticInitOracle {k : ℕ} {State : Type}
    (tm : MultiTapeMachine (k + 1) Bool State Unit Id) (input τ : List Bool) :
    MultiTapeMachine.Config (k + 1) Bool State Unit input where
  tapes :=
    { state := some tm.initial
      inputPos := 1
      workTapes := fun i => if i = Fin.last k then catalyticTape τ else fun _ => none
      workTapePos := fun _ => 0
      output := [] }
  channels := fun _ => {}

/-- One step of a deterministic oracle machine `tm` answered by `oracle : List Bool → Bool`:
ordinary transitions apply `Config.step`, while `.query () next` answers with `[oracle qBuf]`,
clears the write-only query buffer, and resets `answerPos` to `0`. -/
@[expose] def stepWithOracle {k : ℕ} {State : Type} {input : List Bool}
    (tm : MultiTapeMachine (k + 1) Bool State Unit Id) (oracle : List Bool → Bool)
    (cfg : MultiTapeMachine.Config (k + 1) Bool State Unit input) :
    MultiTapeMachine.Config (k + 1) Bool State Unit input :=
  match cfg.tapes.state with
  | none => cfg
  | some q =>
    match tm.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols with
    | .step act sym mv => cfg.step act sym mv
    | .query () next => cfg.receive () next [oracle (cfg.channels ()).queryBuffer]

/-- A halted configuration is fixed by `stepWithOracle`. -/
@[simp, scoped grind =]
theorem stepWithOracle_of_halt {k : ℕ} {State : Type} {input : List Bool}
    (tm : MultiTapeMachine (k + 1) Bool State Unit Id) (oracle : List Bool → Bool)
    {cfg : MultiTapeMachine.Config (k + 1) Bool State Unit input} (h : cfg.tapes.state = none) :
    stepWithOracle tm oracle cfg = cfg := by
  simp [stepWithOracle, h]

/-- A halted configuration is fixed by every iterate of `stepWithOracle`. -/
@[simp, scoped grind =]
theorem stepWithOracle_iterate_of_halt {k : ℕ} {State : Type} {input : List Bool}
    (tm : MultiTapeMachine (k + 1) Bool State Unit Id) (oracle : List Bool → Bool)
    {cfg : MultiTapeMachine.Config (k + 1) Bool State Unit input} (h : cfg.tapes.state = none)
    (t : ℕ) : (stepWithOracle tm oracle)^[t] cfg = cfg :=
  Function.iterate_fixed (stepWithOracle_of_halt tm oracle h) t

/-- Iterated `stepWithOracle` agrees identically with `OracleComp.interpret` of the clocked
`MultiTapeMachine.runConfigFrom` program against `fun q => [oracle q.2]`. -/
theorem stepWithOracle_iterate_eq_interpret_runConfigFrom {k : ℕ} {State : Type}
    {input : List Bool} (tm : MultiTapeMachine (k + 1) Bool State Unit Id)
    (oracle : List Bool → Bool) (t : ℕ)
    (cfg : MultiTapeMachine.Config (k + 1) Bool State Unit input) :
    (stepWithOracle tm oracle)^[t] cfg =
      OracleComp.interpret (m := Id) (fun q : Unit × List Bool => [oracle q.2])
        (tm.runConfigFrom pure (fun op w => OracleComp.query (op, w)) t cfg) := by
  induction t generalizing cfg with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases hs : cfg.tapes.state with
    | none =>
      simp only [stepWithOracle_of_halt tm oracle hs, runConfigFrom, hs, OracleComp.interpret_pure]
      exact stepWithOracle_iterate_of_halt tm oracle hs t
    | some q =>
      simp only [stepWithOracle, hs, runConfigFrom, pure_bind]
      cases htr : tm.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols with
      | step act sym mv => exact ih _
      | query op next =>
        cases op
        simpa only [OracleComp.interpret_id_query_bind] using ih _

/-- Number of oracle queries submitted during the first `t` steps of `tm` against `oracle`. -/
@[expose] def oracleQueryCount {k : ℕ} {State : Type} {input : List Bool}
    (tm : MultiTapeMachine (k + 1) Bool State Unit Id) (oracle : List Bool → Bool) (t : ℕ)
    (cfg : MultiTapeMachine.Config (k + 1) Bool State Unit input) : ℕ :=
  (OracleComp.queriesWith (fun q : Unit × List Bool => [oracle q.2])
    (tm.runConfigFrom pure (fun op w => OracleComp.query (op, w)) t cfg)).length

/-- `tm` catalytically decides `A` (under `enc`) relative to any oracle satisfying `Admissible`,
in clean space `s`, catalytic space `c`, and oracle query length `qLen`: clean heads stay within
`[-s a, s a]`, tape `Fin.last k` stays strictly binary on `[0, c a)` with head in `[-1, c a]`,
the write-only query buffer has length `≤ qLen a` and the single-bit oracle answer head stays at
`0` at every step, and `tm` halts with output `[decide (a ∈ A)]` while restoring tape `Fin.last k`
identically to `catalyticTape τ`. -/
@[expose] def DecidesCatalyticallyWithOracle {α : Type} {k : ℕ} {State : Type}
    (tm : MultiTapeMachine (k + 1) Bool State Unit Id) (enc : α ↪ List Bool) (A : Set α)
    (Admissible : (List Bool → Bool) → Prop) (s c qLen : α → ℕ) : Prop :=
  ∀ (a : α) (τ : List Bool), τ.length = c a →
    ∀ oracle : List Bool → Bool, Admissible oracle →
      (∀ t, CleanInWindow (s a)
        ((stepWithOracle tm oracle)^[t] (catalyticInitOracle tm (enc a) τ)).tapes) ∧
      (∀ t, IsBinaryCatalytic (c a)
        (((stepWithOracle tm oracle)^[t] (catalyticInitOracle tm (enc a) τ)).tapes.workTapes
          (Fin.last k))
        (((stepWithOracle tm oracle)^[t] (catalyticInitOracle tm (enc a) τ)).tapes.workTapePos
          (Fin.last k))) ∧
      (∀ t, (((stepWithOracle tm oracle)^[t]
        (catalyticInitOracle tm (enc a) τ)).channels ()).queryBuffer.length ≤ qLen a) ∧
      (∀ t, (((stepWithOracle tm oracle)^[t]
        (catalyticInitOracle tm (enc a) τ)).channels ()).answerPos = 0) ∧
      ∃ T, ((stepWithOracle tm oracle)^[T] (catalyticInitOracle tm (enc a) τ)).tapes.Halted ∧
        ((stepWithOracle tm oracle)^[T] (catalyticInitOracle tm (enc a) τ)).tapes.workTapes
          (Fin.last k) = catalyticTape τ ∧
        ((stepWithOracle tm oracle)^[T] (catalyticInitOracle tm (enc a) τ)).tapes.output =
          [open scoped Classical in decide (a ∈ A)]

/-- Single-query variant of `DecidesCatalyticallyWithOracle` matching the §3 remark in
[KouckyMertzPyneSami2025]: for **every** oracle `oracle : List Bool → Bool` (even off-promise or
dishonest), the machine makes at most one oracle query, maintains all space, query-length, and
answer-head bounds, and halts restoring the catalytic tape identically; whenever
`Admissible oracle`, its output equals `[decide (a ∈ A)]`. -/
@[expose] def DecidesCatalyticallyWithSingleOracleQuery {α : Type} {k : ℕ} {State : Type}
    (tm : MultiTapeMachine (k + 1) Bool State Unit Id) (enc : α ↪ List Bool) (A : Set α)
    (Admissible : (List Bool → Bool) → Prop) (s c qLen : α → ℕ) : Prop :=
  ∀ (a : α) (τ : List Bool), τ.length = c a →
    ∀ oracle : List Bool → Bool,
      (∀ t, CleanInWindow (s a)
        ((stepWithOracle tm oracle)^[t] (catalyticInitOracle tm (enc a) τ)).tapes) ∧
      (∀ t, IsBinaryCatalytic (c a)
        (((stepWithOracle tm oracle)^[t] (catalyticInitOracle tm (enc a) τ)).tapes.workTapes
          (Fin.last k))
        (((stepWithOracle tm oracle)^[t] (catalyticInitOracle tm (enc a) τ)).tapes.workTapePos
          (Fin.last k))) ∧
      (∀ t, (((stepWithOracle tm oracle)^[t]
        (catalyticInitOracle tm (enc a) τ)).channels ()).queryBuffer.length ≤ qLen a) ∧
      (∀ t, (((stepWithOracle tm oracle)^[t]
        (catalyticInitOracle tm (enc a) τ)).channels ()).answerPos = 0) ∧
      ∃ T, oracleQueryCount tm oracle T (catalyticInitOracle tm (enc a) τ) ≤ 1 ∧
        ((stepWithOracle tm oracle)^[T] (catalyticInitOracle tm (enc a) τ)).tapes.Halted ∧
        ((stepWithOracle tm oracle)^[T] (catalyticInitOracle tm (enc a) τ)).tapes.workTapes
          (Fin.last k) = catalyticTape τ ∧
        (Admissible oracle →
          ((stepWithOracle tm oracle)^[T] (catalyticInitOracle tm (enc a) τ)).tapes.output =
            [open scoped Classical in decide (a ∈ A)])

end Cslib.Complexity.CatalyticStep

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine CatalyticStep

variable {α : Type} {enc : α ↪ List Bool} {s s₁ s₂ c qLen qLen₁ qLen₂ : ℕ → ℕ}

/-! ### Deterministic oracle catalytic space classes -/

/-- Deterministic catalytic space `CSPACE[s, c]^O` relative to a language oracle
`O : Set (List Bool)` with queries of length at most `qLen(|enc a|)` and addressability
`∀ n, c n ≤ 2 ^ s n` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2–§3). -/
@[expose] def CSPACEWithOracle (enc : α ↪ List Bool) (s c qLen : ℕ → ℕ)
    (O : Set (List Bool)) : Set (Set α) :=
  {A | (∀ n, c n ≤ 2 ^ s n) ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State)
      (tm : MultiTapeMachine (k + 1) Bool State Unit Id),
      DecidesCatalyticallyWithOracle tm enc A
        (fun oracle => ∀ x, oracle x = open scoped Classical in decide (x ∈ O))
        (fun a => s (enc a).length) (fun a => c (enc a).length) (fun a => qLen (enc a).length)}

/-- Deterministic catalytic space `CSPACE[s, c]^Q` relative to a promise oracle
`Q : PromiseProblem (List Bool)` with queries of length at most `qLen(|enc a|)` and addressability
`∀ n, c n ≤ 2 ^ s n` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §3, Theorem 7). -/
@[expose] def CSPACEWithPromiseOracle (enc : α ↪ List Bool) (s c qLen : ℕ → ℕ)
    (Q : PromiseProblem (List Bool)) : Set (Set α) :=
  {A | (∀ n, c n ≤ 2 ^ s n) ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State)
      (tm : MultiTapeMachine (k + 1) Bool State Unit Id),
      DecidesCatalyticallyWithOracle tm enc A Q.SolvedBy
        (fun a => s (enc a).length) (fun a => c (enc a).length) (fun a => qLen (enc a).length)}

/-- Single-query universally restoring catalytic space relative to a promise oracle
`Q : PromiseProblem (List Bool)` (matching the §3 remark in [KouckyMertzPyneSami2025]). -/
@[expose] def CSPACEWithSinglePromiseOracleQuery (enc : α ↪ List Bool) (s c qLen : ℕ → ℕ)
    (Q : PromiseProblem (List Bool)) : Set (Set α) :=
  {A | (∀ n, c n ≤ 2 ^ s n) ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State)
      (tm : MultiTapeMachine (k + 1) Bool State Unit Id),
      DecidesCatalyticallyWithSingleOracleQuery tm enc A Q.SolvedBy
        (fun a => s (enc a).length) (fun a => c (enc a).length) (fun a => qLen (enc a).length)}

/-- `CSPACEWithPromiseOracle` at `PromiseProblem.ofSet O` coincides with `CSPACEWithOracle O`. -/
@[simp] theorem CSPACEWithPromiseOracle_ofSet (O : Set (List Bool)) :
    CSPACEWithPromiseOracle enc s c qLen (PromiseProblem.ofSet O) =
      CSPACEWithOracle enc s c qLen O := by
  ext A
  have hadm : ∀ oracle : List Bool → Bool, (PromiseProblem.ofSet O).SolvedBy oracle ↔
      ∀ x, oracle x = open scoped Classical in decide (x ∈ O) := by
    intro oracle
    rw [PromiseProblem.solvedBy_ofSet]
    constructor <;> intro h x
    · by_cases hx : x ∈ O
      · simp [hx, (h x).mp hx]
      · simp only [hx, decide_false]
        cases ho : oracle x with
        | false => rfl
        | true => exact (hx ((h x).mpr ho)).elim
    · rw [h x]
      simp
  simp only [CSPACEWithPromiseOracle, CSPACEWithOracle, Set.mem_ofPred_eq,
    DecidesCatalyticallyWithOracle, hadm]

/-- Monotonicity of `CSPACEWithPromiseOracle` in the clean space and query-length bounds. -/
theorem CSPACEWithPromiseOracle_mono {Q : PromiseProblem (List Bool)}
    (hs : ∀ n, s₁ n ≤ s₂ n) (hq : ∀ n, qLen₁ n ≤ qLen₂ n) :
    CSPACEWithPromiseOracle enc s₁ c qLen₁ Q ⊆ CSPACEWithPromiseOracle enc s₂ c qLen₂ Q := by
  rintro A ⟨haddr, k, State, hFin, tm, hdec⟩
  refine ⟨fun n => (haddr n).trans (Nat.pow_le_pow_right (by omega) (hs n)),
    k, State, hFin, tm, fun a τ hτ oracle hadm => ?_⟩
  obtain ⟨hclean, hcat, hqbuf, hans, hhalt⟩ := hdec a τ hτ oracle hadm
  exact ⟨fun t i => (hclean t i).trans (hs _), hcat, fun t => (hqbuf t).trans (hq _), hans, hhalt⟩

end Cslib.Complexity

/-! ### Abstract `CatalyticOracleStepMachine` model and encoding combinators -/

namespace Cslib.Complexity.CatalyticStep

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-- Fixed 6-bit header encoding `(inSym, catSym, ansSym)`. -/
@[expose] def oracleHeaderBits (inSym catSym ansSym : Option Bool) : List Bool :=
  [optBit0 inSym, optBit1 inSym, optBit0 catSym, optBit1 catSym, optBit0 ansSym, optBit1 ansSym]

/-- `oracleHeaderBits` always has length `6`. -/
@[simp, scoped grind =]
theorem length_oracleHeaderBits (inSym catSym ansSym : Option Bool) :
    (oracleHeaderBits inSym catSym ansSym).length = 6 := rfl

/-- Input passed to one macro-step of a catalytic oracle step machine. -/
structure OracleStepInput (σ : Type*) : Type _ where
  /-- Current clean state. -/
  state : σ
  /-- Current symbol under the read-only input head (`none` on endmarkers). -/
  inSym : Option Bool
  /-- Current symbol under the catalytic tape head (`none` outside `[0, c)`). -/
  catSym : Option Bool
  /-- Current symbol at cell `0` of the oracle answer tape (`none` before the first query). -/
  ansSym : Option Bool

/-- Output of one macro-step of a catalytic oracle step machine. -/
inductive OracleStepAction (σ : Type*) : Type _ where
  /-- Halt and emit `[accept]`. -/
  | halt (accept : Bool)
  /-- Append `bit` to the write-only oracle query buffer and transition to `next`. -/
  | emitQueryBit (next : σ) (bit : Bool)
  /-- Submit the current query buffer to the oracle, install its 1-bit reply at answer cell `0`,
  clear the query buffer, and transition to `next`. -/
  | submitQuery (next : σ)
  /-- Move to `next`, shift the input head by `inDir`, flip the catalytic bit if `catFlip`, and
  shift the catalytic head by `catDir`. -/
  | cont (next : σ) (inDir : StepDir) (catFlip : Bool) (catDir : StepDir)

/-- Lift a plain `StepAction` into an `OracleStepAction`. -/
@[expose] def OracleStepAction.ofStepAction {σ : Type*} : StepAction σ → OracleStepAction σ
  | .halt b => .halt b
  | .cont s idir flip cdir => .cont s idir flip cdir

/-- `OracleStepAction.ofStepAction` preserves `.halt`. -/
@[simp, scoped grind =]
theorem OracleStepAction.ofStepAction_halt {σ : Type*} (b : Bool) :
    OracleStepAction.ofStepAction (σ := σ) (.halt b) = .halt b := rfl

/-- `OracleStepAction.ofStepAction` preserves `.cont`. -/
@[simp, scoped grind =]
theorem OracleStepAction.ofStepAction_cont {σ : Type*} (s : σ) (idir : StepDir) (flip : Bool)
    (cdir : StepDir) :
    OracleStepAction.ofStepAction (.cont s idir flip cdir) = .cont s idir flip cdir := rfl

/-- Unframed encoding of `OracleStepInput σ`: 6 fixed header bits followed by `encS state`. -/
@[expose] def encOracleStepInput {σ : Type} (encS : σ ↪ List Bool) :
    OracleStepInput σ ↪ List Bool where
  toFun x := oracleHeaderBits x.inSym x.catSym x.ansSym ++ encS x.state
  inj' a b h := by
    rcases a with ⟨sa, ia, ca, aa⟩
    rcases b with ⟨sb, ib, cb, ab⟩
    simp only [oracleHeaderBits, List.cons_append, List.nil_append, List.cons.injEq] at h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, hs⟩
    have hi : ia = ib := by rw [← optOfBits_bits ia, ← optOfBits_bits ib, h0, h1]
    have hc : ca = cb := by rw [← optOfBits_bits ca, ← optOfBits_bits cb, h2, h3]
    have ha : aa = ab := by rw [← optOfBits_bits aa, ← optOfBits_bits ab, h4, h5]
    rw [encS.injective hs, hi, hc, ha]

/-- Length of `encOracleStepInput`. -/
@[simp, scoped grind =]
theorem length_encOracleStepInput {σ : Type} (encS : σ ↪ List Bool) (x : OracleStepInput σ) :
    (encOracleStepInput encS x).length = 6 + (encS x.state).length := by
  simp only [encOracleStepInput, oracleHeaderBits, Function.Embedding.coeFn_mk, List.length_append,
    List.length_cons, List.length_nil]

/-- Unframed encoding of `OracleStepAction σ`: `[false, false, b]` for `.halt b`, and a uniform
7-bit header followed by `encS next` for `.emitQueryBit`, `.submitQuery`, and `.cont`. -/
@[expose] def encOracleStepAction {σ : Type} (encS : σ ↪ List Bool) :
    OracleStepAction σ ↪ List Bool where
  toFun
    | .halt b => [false, false, b]
    | .emitQueryBit s bit => [false, true, bit, false, false, false, false] ++ encS s
    | .submitQuery s => [true, false, false, false, false, false, false] ++ encS s
    | .cont s idir flip cdir =>
      [true, true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1] ++ encS s
  inj' a b h := by
    rcases a with ba | ⟨sa, ba⟩ | sa | ⟨sa, ida, fla, cda⟩ <;>
      rcases b with bb | ⟨sb, bb⟩ | sb | ⟨sb, idb, flb, cdb⟩ <;>
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true, true_and,
        Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, List.cons_ne_nil] at h
    · exact congrArg OracleStepAction.halt h
    · exact congrArg₂ OracleStepAction.emitQueryBit (encS.injective h.2) h.1
    · exact congrArg OracleStepAction.submitQuery (encS.injective h)
    · rcases h with ⟨h0, h1, h2, h3, h4, hs⟩
      have hi : ida = idb := by rw [← StepDir.ofBits_bits ida, ← StepDir.ofBits_bits idb, h0, h1]
      have hc : cda = cdb := by rw [← StepDir.ofBits_bits cda, ← StepDir.ofBits_bits cdb, h3, h4]
      rw [encS.injective hs, hi, h2, hc]

/-- Length of an encoded `.halt` oracle step action. -/
@[simp, scoped grind =]
theorem length_encOracleStepAction_halt {σ : Type} (encS : σ ↪ List Bool) (b : Bool) :
    (encOracleStepAction encS (.halt b)).length = 3 := rfl

/-- Length of an encoded `.emitQueryBit` oracle step action. -/
@[simp, scoped grind =]
theorem length_encOracleStepAction_emit {σ : Type} (encS : σ ↪ List Bool) (s : σ) (bit : Bool) :
    (encOracleStepAction encS (.emitQueryBit s bit)).length = 7 + (encS s).length := by
  change ([false, true, bit, false, false, false, false] ++ encS s).length = 7 + (encS s).length
  simp only [List.length_append, List.length_cons, List.length_nil]

/-- Length of an encoded `.submitQuery` oracle step action. -/
@[simp, scoped grind =]
theorem length_encOracleStepAction_submit {σ : Type} (encS : σ ↪ List Bool) (s : σ) :
    (encOracleStepAction encS (.submitQuery s)).length = 7 + (encS s).length := by
  change ([true, false, false, false, false, false, false] ++ encS s).length = 7 + (encS s).length
  simp only [List.length_append, List.length_cons, List.length_nil]

/-- Length of an encoded `.cont` oracle step action. -/
@[simp, scoped grind =]
theorem length_encOracleStepAction_cont {σ : Type} (encS : σ ↪ List Bool) (s : σ)
    (idir : StepDir) (flip : Bool) (cdir : StepDir) :
    (encOracleStepAction encS (.cont s idir flip cdir)).length = 7 + (encS s).length := by
  change ([true, true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1] ++ encS s).length =
    7 + (encS s).length
  simp only [List.length_append, List.length_cons, List.length_nil]

/-! #### `ComputableInSpaceWithOutput` combinators for `OracleStepInput` and `OracleStepAction` -/

private theorem oracleStepInput_bits {σ : Type} (encS : σ ↪ List Bool) :
    ComputableInSpaceWithOutput (fun x : OracleStepInput σ => encOracleStepInput encS x)
      (encOracleStepInput encS) encBits fun x => (encOracleStepInput encS x).length :=
  (ComputableInSpaceWithOutput.of_inO
    (ComputableInOWithOutput.id' (encMid := encOracleStepInput encS))).of_enc_eq fun _ => rfl

private theorem oracleStepInput_bit_inSpace {σ : Type} (encS : σ ↪ List Bool) (k : ℕ) :
    ComputableInSpaceWithOutput
      (fun x : OracleStepInput σ => (encOracleStepInput encS x).getD k false)
      (encOracleStepInput encS) encBool fun x => (encOracleStepInput encS x).length := by
  have hbits := oracleStepInput_bits encS
  space

/-- Extract `OracleStepInput.state` in linear space. -/
theorem computableInSpace_oracleStepInput_state {σ : Type} (encS : σ ↪ List Bool) :
    ComputableInSpaceWithOutput (fun x : OracleStepInput σ => x.state)
      (encOracleStepInput encS) encS fun x => (encOracleStepInput encS x).length := by
  have hbits := oracleStepInput_bits encS
  have hpair : ComputableInSpaceWithOutput
      (fun x : OracleStepInput σ => (encOracleStepInput encS x, (6 : ℕ)))
      (encOracleStepInput encS) (encProd encBits encNat)
      fun x => (encOracleStepInput encS x).length := by
    space
  have hdrop := ComputableInSpaceWithOutput.budget_comp_linear
    ComputableInSpaceWithOutput.bitsDrop hpair
  refine hdrop.of_enc_eq fun x => ?_
  simp [encBits_apply, encOracleStepInput, oracleHeaderBits]

/-- Extract `OracleStepInput.ansSym` in linear space. -/
theorem computableInSpace_oracleStepInput_ansSym {σ : Type} (encS : σ ↪ List Bool) :
    ComputableInSpaceWithOutput (fun x : OracleStepInput σ => x.ansSym)
      (encOracleStepInput encS) (encOption encBool)
      fun x => (encOracleStepInput encS x).length := by
  have h4 := oracleStepInput_bit_inSpace encS 4
  have h5 := oracleStepInput_bit_inSpace encS 5
  have h : ComputableInSpaceWithOutput
      (fun x : OracleStepInput σ =>
        if (encOracleStepInput encS x).getD 4 false then
          some ((encOracleStepInput encS x).getD 5 false)
        else none)
      (encOracleStepInput encS) (encOption encBool)
      fun x => (encOracleStepInput encS x).length := by
    space
  refine h.of_enc_eq fun x => ?_
  rcases x with ⟨s, i, c, _ | b⟩ <;> simp [encOracleStepInput, oracleHeaderBits, optBit0, optBit1]

/-- Project an `OracleStepInput` to a plain `StepInput` (dropping `ansSym`) in linear space. -/
theorem computableInSpace_oracleStepInput_toStepInput {σ : Type} (encS : σ ↪ List Bool) :
    ComputableInSpaceWithOutput (fun x : OracleStepInput σ => StepInput.mk x.state x.inSym x.catSym)
      (encOracleStepInput encS) (encStepInput encS)
      fun x => (encOracleStepInput encS x).length := by
  have hst : ComputableInSpaceWithOutput (fun x : OracleStepInput σ => encS x.state)
      (encOracleStepInput encS) encBits fun x => (encOracleStepInput encS x).length :=
    (computableInSpace_oracleStepInput_state encS).of_enc_eq fun _ => rfl
  have h0 := oracleStepInput_bit_inSpace encS 0
  have h1 := oracleStepInput_bit_inSpace encS 1
  have h2 := oracleStepInput_bit_inSpace encS 2
  have h3 := oracleStepInput_bit_inSpace encS 3
  have h : ComputableInSpaceWithOutput
      (fun x : OracleStepInput σ =>
        (encOracleStepInput encS x).getD 0 false :: (encOracleStepInput encS x).getD 1 false ::
          (encOracleStepInput encS x).getD 2 false :: (encOracleStepInput encS x).getD 3 false ::
          encS x.state)
      (encOracleStepInput encS) encBits fun x => (encOracleStepInput encS x).length := by
    space
  refine h.of_enc_eq fun x => ?_
  simp [encBits_apply, encOracleStepInput, oracleHeaderBits, encStepInput, headerBits]

/-- Construct `OracleStepAction.emitQueryBit` in space `Bs`. -/
theorem computableInSpace_oracleStepAction_emit {α σ : Type} {encIn : α ↪ List Bool}
    {encS : σ ↪ List Bool} {Bs : α → ℕ} {fs : α → σ} {fb : α → Bool}
    (hfs : ComputableInSpaceWithOutput fs encIn encS Bs)
    (hfb : ComputableInSpaceWithOutput fb encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun a => OracleStepAction.emitQueryBit (fs a) (fb a))
      encIn (encOracleStepAction encS) Bs := by
  have hs : ComputableInSpaceWithOutput (fun a => encS (fs a)) encIn encBits Bs :=
    hfs.of_enc_eq fun _ => rfl
  have hc0 : ComputableInSpaceWithOutput (fun _ : α => [false, false, false, false])
      encIn encBits Bs := by space
  have hf0 : ComputableInSpaceWithOutput (fun _ : α => false) encIn encBool Bs := by space
  have ht0 : ComputableInSpaceWithOutput (fun _ : α => true) encIn encBool Bs := by space
  have h := ComputableInSpaceWithOutput.budget_bitsCons hf0
    (ComputableInSpaceWithOutput.budget_bitsCons ht0
      (ComputableInSpaceWithOutput.budget_bitsCons hfb
        (ComputableInSpaceWithOutput.budget_bitsAppend hc0 hs)))
  exact h.of_enc_eq fun _ => rfl

/-- Construct `OracleStepAction.submitQuery` in space `Bs`. -/
theorem computableInSpace_oracleStepAction_submit {α σ : Type} {encIn : α ↪ List Bool}
    {encS : σ ↪ List Bool} {Bs : α → ℕ} {fs : α → σ}
    (hfs : ComputableInSpaceWithOutput fs encIn encS Bs) :
    ComputableInSpaceWithOutput (fun a => OracleStepAction.submitQuery (fs a))
      encIn (encOracleStepAction encS) Bs := by
  have hs : ComputableInSpaceWithOutput (fun a => encS (fs a)) encIn encBits Bs :=
    hfs.of_enc_eq fun _ => rfl
  have h := ComputableInSpaceWithOutput.budget_bitsAppend
    (ComputableInSpaceWithOutput.budget_const [true, false, false, false, false, false, false]) hs
  exact h.of_enc_eq fun _ => rfl

/-- Construct `OracleStepAction.cont` in space `Bs`. -/
theorem computableInSpace_oracleStepAction_cont {α σ : Type} {encIn : α ↪ List Bool}
    {encS : σ ↪ List Bool} {Bs : α → ℕ} {fs : α → σ} {fid fcd : α → StepDir} {ffl : α → Bool}
    (hfs : ComputableInSpaceWithOutput fs encIn encS Bs)
    (hfid0 : ComputableInSpaceWithOutput (fun a => (fid a).bit0) encIn encBool Bs)
    (hfid1 : ComputableInSpaceWithOutput (fun a => (fid a).bit1) encIn encBool Bs)
    (hffl : ComputableInSpaceWithOutput ffl encIn encBool Bs)
    (hfcd0 : ComputableInSpaceWithOutput (fun a => (fcd a).bit0) encIn encBool Bs)
    (hfcd1 : ComputableInSpaceWithOutput (fun a => (fcd a).bit1) encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun a => OracleStepAction.cont (fs a) (fid a) (ffl a) (fcd a))
      encIn (encOracleStepAction encS) Bs := by
  have hs : ComputableInSpaceWithOutput (fun a => encS (fs a)) encIn encBits Bs :=
    hfs.of_enc_eq fun _ => rfl
  have h : ComputableInSpaceWithOutput
      (fun a => true :: true :: (fid a).bit0 :: (fid a).bit1 :: ffl a :: (fcd a).bit0 ::
        (fcd a).bit1 :: encS (fs a)) encIn encBits Bs := by
    space
  exact h.of_enc_eq fun _ => rfl

/-- Lift any space-computable `StepAction σ` function to `OracleStepAction.ofStepAction` in the
same space budget (prepending `false` to `.halt` and `true` to `.cont`). -/
theorem computableInSpace_oracleStepAction_ofStepAction {α σ : Type} {encIn : α ↪ List Bool}
    {encS : σ ↪ List Bool} {Bs : α → ℕ} {f : α → StepAction σ}
    (hf : ComputableInSpaceWithOutput f encIn (encStepAction encS) Bs) :
    ComputableInSpaceWithOutput (fun a => OracleStepAction.ofStepAction (f a))
      encIn (encOracleStepAction encS) Bs := by
  have hbits : ComputableInSpaceWithOutput (fun a => encStepAction encS (f a)) encIn encBits Bs :=
    hf.of_enc_eq fun _ => rfl
  have h0 : ComputableInSpaceWithOutput (fun a => (encStepAction encS (f a)).getD 0 false)
      encIn encBool Bs := by space
  refine (ComputableInSpaceWithOutput.budget_bitsCons h0 hbits).of_enc_eq fun a => ?_
  cases f a <;> rfl

/-! #### Abstract `CatalyticOracleStepMachine` semantics -/

/-- A two-way catalytic oracle step machine with abstract clean state `σ`. -/
structure CatalyticOracleStepMachine (σ : Type*) : Type _ where
  /-- Initial clean state. -/
  init : σ
  /-- Macro-step transition inspecting `(state, inSym, catSym, ansSym)`. -/
  step : OracleStepInput σ → OracleStepAction σ

/-- Abstract configuration of a `CatalyticOracleStepMachine` on input `w`. -/
structure CatalyticOracleStepCfg (σ : Type*) (w : List Bool) : Type _ where
  /-- Current clean state, or `none` once halted. -/
  state : Option σ
  /-- Emitted output bit once halted (`none` while running). -/
  out : Option Bool
  /-- Input head position in `0, …, w.length + 1` (starts at `1`). -/
  inPos : Fin (w.length + 2)
  /-- Full catalytic tape contents. -/
  catTape : ℤ → Option Bool
  /-- Catalytic head position (starts at `0`). -/
  catPos : ℤ
  /-- Current contents of the write-only oracle query buffer. -/
  qBuf : List Bool
  /-- Current contents of the oracle answer tape (head fixed at `0`). -/
  ans : List Bool
  /-- Cumulative number of oracle queries submitted so far. -/
  queriesMade : ℕ

/-- Initial abstract configuration of an oracle step machine on `(w, τ)`. -/
@[expose] def CatalyticOracleStepMachine.initCfg {σ : Type*}
    (M : CatalyticOracleStepMachine σ) (w τ : List Bool) : CatalyticOracleStepCfg σ w where
  state := some M.init
  out := none
  inPos := ⟨1, by omega⟩
  catTape := catalyticTape τ
  catPos := 0
  qBuf := []
  ans := []
  queriesMade := 0

/-- One abstract macro-step of `M` on input `w` answered by `oracle`. -/
@[expose] def CatalyticOracleStepMachine.macroStep {σ : Type*}
    (M : CatalyticOracleStepMachine σ) (w : List Bool) (oracle : List Bool → Bool)
    (c : CatalyticOracleStepCfg σ w) : CatalyticOracleStepCfg σ w :=
  match c.state with
  | none => c
  | some s =>
    match M.step ⟨s, inputSymAt w c.inPos, c.catTape c.catPos, c.ans[0]?⟩ with
    | .halt b => { c with state := none, out := some b }
    | .emitQueryBit s' bit => { c with state := some s', qBuf := c.qBuf ++ [bit] }
    | .submitQuery s' =>
      { c with
        state := some s', qBuf := [], ans := [oracle c.qBuf], queriesMade := c.queriesMade + 1 }
    | .cont s' idir flip cdir =>
      { c with
        state := some s'
        out := none
        inPos := moveInputPos c.inPos idir.toSign
        catTape := if flip then flipCell c.catTape c.catPos else c.catTape
        catPos := c.catPos + cdir.toInt }

/-- A halted abstract oracle configuration is fixed by `macroStep`. -/
@[simp, scoped grind =]
theorem CatalyticOracleStepMachine.macroStep_of_halt {σ : Type*}
    (M : CatalyticOracleStepMachine σ) (w : List Bool) (oracle : List Bool → Bool)
    {c : CatalyticOracleStepCfg σ w} (h : c.state = none) :
    M.macroStep w oracle c = c := by
  simp [CatalyticOracleStepMachine.macroStep, h]

end Cslib.Complexity.CatalyticStep
