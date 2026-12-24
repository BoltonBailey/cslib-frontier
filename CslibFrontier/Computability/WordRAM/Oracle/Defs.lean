/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Oracle.Codec
public import CslibFrontier.Computability.WordRAM.Randomized.Defs
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Languages.Probabilistic.Iteration.Add
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Support

/-!
# Canonical Oracle Word-RAM machine and clocked execution

Extends `Cslib.WordRAM` with explicit external oracle instructions (`OracleInstr.oracle`) that
read a contiguous word slice from RAM, invoke an external stateful oracle (in `WordRAMOracleComp`
or via a `FunctionOracleCodec` in `FunctionOracleComp`), and write reply words and reply length back
to RAM.

## Execution, clock, fault, and slice-bounds model

* **Base instructions:** Delegate to `WordRAM.stepRand` via `OracleProgram.toBaseProgram`, taking
  `1` tick (`OracleCfg.ofRandCfg`).
* **Pre-query request marshalling and post-query reply marshalling:** When
  `p[s.pc]? = some (.oracle op reqPtr reqLen repPtr repLenDst)` and the request slice
  `[regs reqPtr, regs reqPtr + regs reqLen)` satisfies `SliceInBounds w`:
  - If `regs reqLen = 0`, the call invokes `doQuery op []` and evaluates `finishOracleStep` in tick
    `1`.
  - If `regs reqLen = k + 1`, tick `1` transitions to `.marshallingReq k s` without calling
    `doQuery`, spends `k` further `.marshallingReq` countdown ticks to reach `.marshallingReq 0 s`,
    and invokes `doQuery op reqWords` on tick `1 + reqLen` (re-reading `p[s.pc]?`), followed by
    `finishOracleStep`.
  The generic `doQuery` clock treats the entire evaluator computation as one atomic action, even
  though `doQuery`'s `ProbOracleComp spec` type permits multiple external queries inside that
  action. If `rep? = some rep` satisfies `OracleReplyValid w s repPtr rep`, `finishOracleStep`
  writes the reply slice (`writeSlice`) and reply length, advances `pc + 1`, and enters
  `.running s'` (when `rep.length = 0`) or `.marshallingRep (rep.length - 1) s'` (spending
  `rep.length` idle ticks before resuming `.running s'`), for `1 + reqLen + rep.length` ticks total
  on every accepted call while unconditionally enforcing `1 + reqLen` ticks before `doQuery` even
  on timeouts and reply faults (`isCostBounded_runOracleWords`, `isCostBounded_runOracle`).
* **Request-overflow vs. reply faults:** Out-of-bounds request slices (`¬ SliceInBounds`)
  transition directly to `.faulted` in `1` tick **without calling `doQuery`**, leaving any external
  handler state untouched. Once `doQuery op reqWords` runs (on tick `1 + reqLen`), a missing reply
  (`none`), non-fitting reply length or words, or an out-of-bounds reply slice
  (`¬ OracleReplyValid`) transitions to `.faulted` on that tick with no RAM reply writes or reply
  marshalling delay, though an external handler state update inside `doQuery` may have occurred.
* **Clocked iteration:** `runOracleWith` stays opaque downstream and is defined by
  `OracleComp.iterate`, exporting the interface equations `runOracleWith_eq_iterate`,
  `runOracleWith_zero`, `runOracleWith_succ`, `runOracleWith_add`, and single-step
  `stepOracleWith_*` rewrites alongside absorbing halted/faulted behavior.

## Main definitions

* `Cslib.WordRAM.OracleInstr`, `Cslib.WordRAM.OracleProgram`: base instructions plus explicit
  RAM-slice oracle queries.
* `Cslib.WordRAM.OracleCfg`: machine configurations (`running`, `marshallingReq`, `marshallingRep`,
  `halted`, `faulted`).
* `Cslib.WordRAM.OracleReplyValid`, `Cslib.WordRAM.finishOracleStep`: reply-validity contract and
  post-query reply marshalling step.
* `Cslib.WordRAM.stepOracleWith`, `Cslib.WordRAM.runOracleWith`: shared 1-tick operational step
  and clocked run via `OracleComp.iterate`.
* `Cslib.WordRAM.runOracleWords`, `Cslib.WordRAM.runOracleCodec`, `Cslib.WordRAM.runOracle`:
  word-slice and `FunctionOracleComp` specializations.

## Main results

* `Cslib.WordRAM.runOracleWith_oracle_of_le`, `Cslib.WordRAM.runOracleWith_oracle_query`,
  `Cslib.WordRAM.runOracleWith_finishOracleStep`, `Cslib.WordRAM.runOracleWith_oracle`: pre-query
  request marshalling (`1 + reqLen` ticks before `doQuery`) and exact `1 + reqLen + rep.length`
  total latency for every accepted oracle call.
* `Cslib.WordRAM.isCostBounded_runOracleWords`, `Cslib.WordRAM.isCostBounded_runOracle`:
  unconditional per-run request-length cost bounds (`∑ (1 + reqLen_i) ≤ T` in words and
  `≤ max 1 w * T` in packed bits) even on timeouts and reply faults.
* `Cslib.WordRAM.runOracleWith_bounded_init`: word-boundedness invariant from fitting inputs.
* `Cslib.WordRAM.runOracleWith_eq_sample_runRand`: exact two-way embedding with `WordRAM.runRand`
  on oracle-free programs (`IsOracleFree`).
* `Cslib.WordRAM.exists_data_runOracleWith_eq_pure_halted_iff_executes`: exact two-way deterministic
  `Executes` / `Runs` embedding on `IsOracleFree` + `IsRandFree` programs.
-/

public section

namespace Cslib.WordRAM

open Cslib.Probability

variable {B B' : Basis} {r : ℕ}

/-! ## Oracle instructions and programs -/

/-- Instruction set of an Oracle Word-RAM: a base `Instr B r` (deterministic or `rand`) or an
explicit slice-based external oracle query on `Op`. -/
inductive OracleInstr (B : Basis) (r : ℕ) (Op : Type*) where
  /-- Standard deterministic or randomized Word-RAM instruction. -/
  | base (i : Instr B r)
  /-- Query external oracle `op` with slice `mem[regs reqPtr .. + regs reqLen]`, write reply words
  starting at `mem[regs repPtr]` and store reply word count into `regs[repLenDst]`. -/
  | oracle (op : Op) (reqPtr reqLen repPtr repLenDst : Fin r)
  deriving DecidableEq

/-- An Oracle Word-RAM program is a list of oracle-extended instructions. -/
abbrev OracleProgram (B : Basis) (r : ℕ) (Op : Type*) := List (OracleInstr B r Op)

namespace OracleInstr

/-- Whether an instruction avoids external oracle calls. -/
@[expose] def IsOracleFree {Op : Type*} : OracleInstr B r Op → Prop
  | .base _ => True
  | .oracle .. => False

instance {Op : Type*} (i : OracleInstr B r Op) : Decidable i.IsOracleFree :=
  match i with
  | .base _ => isTrue trivial
  | .oracle .. => isFalse id

/-- Whether an instruction avoids `Instr.rand`. -/
@[expose] def IsRandFree {Op : Type*} : OracleInstr B r Op → Prop
  | .base i => i.IsRandFree
  | .oracle .. => True

instance {Op : Type*} (i : OracleInstr B r Op) : Decidable i.IsRandFree :=
  match i with
  | .base i => inferInstanceAs (Decidable i.IsRandFree)
  | .oracle .. => isTrue trivial

end OracleInstr

namespace OracleProgram

variable {Op : Type*}

/-- Lift a closed Word-RAM program into an oracle-extended program. -/
@[expose] def ofProgram (p : Program B r) : OracleProgram B r Op :=
  p.map OracleInstr.base

/-- Length-preserving base program erasing oracle instructions to `.jump 0`, keeping every
`.base` instruction at its exact program counter so `WordRAM.stepRand` executes it directly. -/
@[expose] def toBaseProgram (p : OracleProgram B r Op) : Program B r :=
  p.map fun
    | .base i => i
    | .oracle .. => .jump 0

/-- A program is oracle-free when every instruction is a base instruction. -/
@[expose] def IsOracleFree (p : OracleProgram B r Op) : Prop :=
  ∀ i ∈ p, i.IsOracleFree

instance (p : OracleProgram B r Op) : Decidable p.IsOracleFree :=
  inferInstanceAs (Decidable (∀ i ∈ p, i.IsOracleFree))

/-- A program is `rand`-free when none of its base instructions is `Instr.rand`. -/
@[expose] def IsRandFree (p : OracleProgram B r Op) : Prop :=
  ∀ i ∈ p, i.IsRandFree

instance (p : OracleProgram B r Op) : Decidable p.IsRandFree :=
  inferInstanceAs (Decidable (∀ i ∈ p, i.IsRandFree))

@[simp]
theorem toBaseProgram_getElem?_base {p : OracleProgram B r Op} {k : ℕ} {i : Instr B r}
    (hp : p[k]? = some (.base i)) : p.toBaseProgram[k]? = some i := by
  simp [toBaseProgram, hp]

@[simp]
theorem toBaseProgram_ofProgram (p : Program B r) :
    (ofProgram (Op := Op) p).toBaseProgram = p := by
  simp [ofProgram, toBaseProgram, Function.comp_def]

@[simp]
theorem ofProgram_isOracleFree (p : Program B r) : (ofProgram (Op := Op) p).IsOracleFree := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  trivial

@[simp]
theorem ofProgram_getElem? (p : Program B r) (k : ℕ) :
    (ofProgram (Op := Op) p)[k]? = (p[k]?).map OracleInstr.base := by
  simp [ofProgram]

theorem ofProgram_toBaseProgram_of_isOracleFree {p : OracleProgram B r Op} (hp : p.IsOracleFree) :
    ofProgram p.toBaseProgram = p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.IsOracleFree := hp x (List.mem_cons_self ..)
    have hxs : IsOracleFree xs := fun y hy => hp y (List.mem_cons_of_mem x hy)
    cases x with
    | base i =>
      change OracleInstr.base i :: ofProgram (toBaseProgram xs) = OracleInstr.base i :: xs
      exact congrArg (OracleInstr.base i :: ·) (ih hxs)
    | oracle _ _ _ _ _ => cases hx

end OracleProgram

/-! ## Oracle machine configurations and single step -/

/-- Clocked configuration of an Oracle Word-RAM, separating pre-query request marshalling
(`.marshallingReq`, charging `reqLen` ticks before invoking `doQuery` on tick `1 + reqLen`) from
post-query reply marshalling (`.marshallingRep`, charging `rep.length` ticks before resuming). -/
inductive OracleCfg (r : ℕ) where
  /-- Active execution at machine state `s`. -/
  | running (s : State r)
  /-- Pre-query request marshalling countdown holding the pre-call state `s` for `remaining`
  further ticks before re-reading `p[s.pc]?` and invoking `doQuery`. -/
  | marshallingReq (remaining : ℕ) (s : State r)
  /-- Post-query reply marshalling countdown holding the already-updated machine state `next` for
  `remaining` further ticks before resuming active execution (`.running next`). -/
  | marshallingRep (remaining : ℕ) (next : State r)
  /-- Halted with scalar word `v` and final machine data `data`. -/
  | halted (v : ℕ) (data : Data r)
  /-- Faulted on an invalid base op, out-of-bounds request slice (before invoking `doQuery`),
  malformed/out-of-range reply (after `doQuery`), or out-of-bounds `pc`. -/
  | faulted

namespace OracleCfg

/-- Embed a randomized configuration into `OracleCfg`. -/
@[expose] def ofRandCfg : RandCfg r → OracleCfg r
  | .running s => .running s
  | .halted v d => .halted v d
  | .faulted => .faulted

theorem ofRandCfg_injective : Function.Injective (ofRandCfg (r := r)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [ofRandCfg]

@[simp]
theorem ofRandCfg_eq_halted_iff {cfg : RandCfg r} {v : ℕ} {d : Data r} :
    ofRandCfg cfg = .halted v d ↔ cfg = .halted v d := by
  cases cfg <;> simp [ofRandCfg]

/-- Scalar return value when halted (`none` while running, marshalling, or faulted). -/
@[expose] def result? : OracleCfg r → Option ℕ
  | .halted v _ => some v
  | _ => none

@[simp]
theorem result?_halted (v : ℕ) (d : Data r) : (OracleCfg.halted v d).result? = some v := rfl

theorem eq_halted_of_result?_eq_some {cfg : OracleCfg r} {v : ℕ} (h : cfg.result? = some v) :
    ∃ d, cfg = .halted v d := by
  cases cfg with
  | halted v' d => simp only [result?, Option.some.injEq] at h; exact ⟨d, h ▸ rfl⟩
  | running _ | marshallingReq _ _ | marshallingRep _ _ | faulted => simp [result?] at h

/-- Word-boundedness lifted to oracle configurations. -/
@[expose] def Bounded (w : ℕ) : OracleCfg r → Prop
  | .running s => s.data.Bounded w
  | .marshallingReq _ s => s.data.Bounded w
  | .marshallingRep _ s => s.data.Bounded w
  | .halted v d => Fits w v ∧ d.Bounded w
  | .faulted => True

theorem Bounded.ofRandCfg {w : ℕ} {cfg : RandCfg r} (h : cfg.Bounded w) :
    (ofRandCfg cfg).Bounded w := by
  cases cfg <;> exact h

end OracleCfg

/-- Validity condition for an oracle reply written at `s.data.regs repPtr`: the length word fits,
every reply word fits, and the written slice lies within the `w`-bit address space. -/
@[expose] def OracleReplyValid (w : ℕ) (s : State r) (repPtr : Fin r) (rep : List ℕ) : Prop :=
  Fits w rep.length ∧ (∀ v ∈ rep, Fits w v) ∧ SliceInBounds w (s.data.regs repPtr) rep.length

instance (w : ℕ) (s : State r) (repPtr : Fin r) (rep : List ℕ) :
    Decidable (OracleReplyValid w s repPtr rep) :=
  inferInstanceAs (Decidable
    (Fits w rep.length ∧ (∀ v ∈ rep, Fits w v) ∧ SliceInBounds w (s.data.regs repPtr) rep.length))

/-- Post-query completion of an oracle call after `doQuery` returns an optional decoded reply slice:
faults on that tick on a reply fault (`none`, out-of-range reply length, non-`w`-bit reply word,
or reply slice overflow, i.e., `¬ OracleReplyValid`, after `doQuery` has run and possibly updated
external handler state) with no RAM writes or reply marshalling delay; otherwise writes the reply
slice and length, advances `pc + 1`, and enters `.running s'` (when `rep.length = 0`) or spends
`rep.length` `.marshallingRep` countdown ticks holding `s'` before resuming `.running s'`. -/
@[expose] def finishOracleStep (w : ℕ) (s : State r) (repPtr repLenDst : Fin r)
    (rep? : Option (List ℕ)) : OracleCfg r :=
  match rep? with
  | none => .faulted
  | some rep =>
    if _h : OracleReplyValid w s repPtr rep then
      let data' := (writeSlice s.data (s.data.regs repPtr) rep).set repLenDst rep.length
      let s' : State r := ⟨s.pc + 1, data'⟩
      match rep.length with
      | 0 => .running s'
      | k + 1 => .marshallingRep k s'
    else .faulted

theorem finishOracleStep_bounded {w : ℕ} {s : State r} (hs : s.data.Bounded w)
    (repPtr repLenDst : Fin r) (rep? : Option (List ℕ)) :
    (finishOracleStep w s repPtr repLenDst rep?).Bounded w := by
  cases rep? with
  | none => trivial
  | some rep =>
    simp only [finishOracleStep]
    split_ifs with hfit
    · have hb : ((writeSlice s.data (s.data.regs repPtr) rep).set repLenDst rep.length).Bounded w :=
        (hs.writeSlice _ hfit.2.1).set hfit.1
      cases hlen : rep.length with
      | zero => simpa [OracleCfg.Bounded, hlen] using hb
      | succ k => simpa [OracleCfg.Bounded, hlen] using hb
    · trivial

/-- Word-slice oracle computation monad (raw `List ℕ` word payloads). -/
abbrev WordRAMOracleComp (Op α : Type) :=
  ProbOracleComp (fun _ : Op × List ℕ => List ℕ) α

/-- Query helper for direct word-slice channels (`WordRAMOracleComp`). -/
@[expose] def queryWordSlice {Op : Type} (op : Op) (req : List ℕ) :
    WordRAMOracleComp Op (Option (List ℕ)) :=
  some <$> ProbOracleComp.query (op, req)

/-- Query helper translating RAM word slices via `FunctionOracleCodec` into `FunctionOracleComp`. -/
@[expose] def queryWithCodec {Op : Type} (codec : FunctionOracleCodec) (op : Op) (req : List ℕ) :
    FunctionOracleComp Op (Option (List ℕ)) :=
  codec.decodeRep <$> ProbOracleComp.query (op, codec.encodeReq req)

/-- Single 1-tick step of an Oracle Word-RAM parameterized by a query evaluator `doQuery`. Base
instructions delegate to `WordRAM.stepRand` on `p.toBaseProgram`; request-overflow faults
(`¬ SliceInBounds`) fault immediately without calling `doQuery`. For in-bounds `.oracle`
instructions, nonzero requests marshal through `.marshallingReq` for `reqLen` ticks before
invoking `doQuery` on tick `1 + reqLen` (and `0`-word requests invoke `doQuery` on tick `1`), after
which `finishOracleStep` either faults on `¬ OracleReplyValid` / `none` or marshals the reply via
`.marshallingRep` for `rep.length` ticks. -/
@[expose] def stepOracleWith {Op Query : Type} {spec : Query → Type}
    (w : ℕ) (p : OracleProgram B r Op)
    (doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))) :
    OracleCfg r → ProbOracleComp spec (OracleCfg r)
  | .halted v d => pure (.halted v d)
  | .faulted => pure .faulted
  | .marshallingReq 0 s =>
    match p[s.pc]? with
    | some (.oracle op reqPtr reqLen repPtr repLenDst) =>
      if _hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen) then do
        let reqWords := readMemSlice s.data.mem (s.data.regs reqPtr) (s.data.regs reqLen)
        let rep? ← doQuery op reqWords
        pure (finishOracleStep w s repPtr repLenDst rep?)
      else
        pure .faulted
    | _ => pure .faulted
  | .marshallingReq (k + 1) s => pure (.marshallingReq k s)
  | .marshallingRep 0 next => pure (.running next)
  | .marshallingRep (k + 1) next => pure (.marshallingRep k next)
  | .running s =>
    match p[s.pc]? with
    | none => pure .faulted
    | some (.base _) => do
      let rcfg ← ProbOracleComp.sample (stepRand w p.toBaseProgram (.running s))
      pure (OracleCfg.ofRandCfg rcfg)
    | some (.oracle op reqPtr reqLen repPtr repLenDst) =>
      if _hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen) then
        match s.data.regs reqLen with
        | 0 => do
          let rep? ← doQuery op []
          pure (finishOracleStep w s repPtr repLenDst rep?)
        | k + 1 => pure (.marshallingReq k s)
      else
        pure .faulted

/-- Clocked `T`-step execution parameterized by `doQuery`, defined via `OracleComp.iterate`.
Kept opaque and marked `@[irreducible]` downstream; rewrite using `runOracleWith_zero`,
`runOracleWith_succ`, `runOracleWith_add`, and `runOracleWith_eq_iterate`. -/
def runOracleWith {Op Query : Type} {spec : Query → Type}
    (w : ℕ) (p : OracleProgram B r Op)
    (doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ)))
    (T : ℕ) (cfg : OracleCfg r) : ProbOracleComp spec (OracleCfg r) :=
  OracleComp.iterate T (stepOracleWith w p doQuery) cfg

section RunOracleWith

variable {Op Query : Type} {spec : Query → Type}
  {doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))}

theorem runOracleWith_eq_iterate (w : ℕ) (p : OracleProgram B r Op) (T : ℕ) (cfg : OracleCfg r) :
    runOracleWith w p doQuery T cfg = OracleComp.iterate T (stepOracleWith w p doQuery) cfg := by
  rfl

@[simp]
theorem runOracleWith_zero (w : ℕ) (p : OracleProgram B r Op) (cfg : OracleCfg r) :
    runOracleWith w p doQuery 0 cfg = pure cfg := by
  rfl

theorem runOracleWith_succ (w : ℕ) (p : OracleProgram B r Op) (T : ℕ) (cfg : OracleCfg r) :
    runOracleWith w p doQuery (T + 1) cfg = (do
      let cfg' ← stepOracleWith w p doQuery cfg
      runOracleWith w p doQuery T cfg') :=
  OracleComp.iterate_succ_bind T (stepOracleWith w p doQuery) cfg

@[simp]
theorem stepOracleWith_halted (w : ℕ) (p : OracleProgram B r Op) (v : ℕ) (d : Data r) :
    stepOracleWith w p doQuery (.halted v d) = pure (.halted v d) := rfl

@[simp]
theorem stepOracleWith_faulted (w : ℕ) (p : OracleProgram B r Op) :
    stepOracleWith w p doQuery .faulted = pure .faulted := rfl

@[simp]
theorem stepOracleWith_marshallingReq_succ (w : ℕ) (p : OracleProgram B r Op) (k : ℕ)
    (s : State r) :
    stepOracleWith w p doQuery (.marshallingReq (k + 1) s) = pure (.marshallingReq k s) := rfl

@[simp]
theorem stepOracleWith_marshallingRep_zero (w : ℕ) (p : OracleProgram B r Op) (next : State r) :
    stepOracleWith w p doQuery (.marshallingRep 0 next) = pure (.running next) := rfl

@[simp]
theorem stepOracleWith_marshallingRep_succ (w : ℕ) (p : OracleProgram B r Op) (k : ℕ)
    (next : State r) :
    stepOracleWith w p doQuery (.marshallingRep (k + 1) next) = pure (.marshallingRep k next) := rfl

@[simp]
theorem runOracleWith_halted (w : ℕ) (p : OracleProgram B r Op) (T v : ℕ) (d : Data r) :
    runOracleWith w p doQuery T (.halted v d) = pure (.halted v d) :=
  OracleComp.iterate_eq_pure T (stepOracleWith w p doQuery) (.halted v d) rfl

@[simp]
theorem runOracleWith_faulted (w : ℕ) (p : OracleProgram B r Op) (T : ℕ) :
    runOracleWith w p doQuery T .faulted = pure .faulted :=
  OracleComp.iterate_eq_pure T (stepOracleWith w p doQuery) .faulted rfl

theorem runOracleWith_marshallingReq (w : ℕ) (p : OracleProgram B r Op) (t k : ℕ) (s : State r) :
    runOracleWith w p doQuery t (.marshallingReq (t + k) s) = pure (.marshallingReq k s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_add, runOracleWith_succ, stepOracleWith_marshallingReq_succ, pure_bind, ih]

theorem runOracleWith_marshallingRep (w : ℕ) (p : OracleProgram B r Op) (k : ℕ) (next : State r) :
    runOracleWith w p doQuery (k + 1) (.marshallingRep k next) = pure (.running next) := by
  induction k with
  | zero => simp [runOracleWith_succ]
  | succ k ih =>
    rw [runOracleWith_succ, stepOracleWith_marshallingRep_succ, pure_bind, ih]

theorem runOracleWith_finishOracleStep {w : ℕ} {p : OracleProgram B r Op} {s : State r}
    {repPtr repLenDst : Fin r} {rep : List ℕ}
    (hval : OracleReplyValid w s repPtr rep) :
    runOracleWith w p doQuery rep.length
        (finishOracleStep w s repPtr repLenDst (some rep)) =
      pure (.running ⟨s.pc + 1,
        (writeSlice s.data (s.data.regs repPtr) rep).set repLenDst rep.length⟩) := by
  cases hlen : rep.length with
  | zero => simp [finishOracleStep, hval, hlen]
  | succ k =>
    simp only [finishOracleStep, hval, hlen, ↓reduceDIte]
    exact runOracleWith_marshallingRep w p k _

theorem stepOracleWith_op {w : ℕ} {p : OracleProgram B r Op} {s : State r} {o : WordRAM.Op B r}
    {x : Data r} (hp : p[s.pc]? = some (.base (.op o))) (ho : o.eval w s.data = some x) :
    stepOracleWith w p doQuery (.running s) = pure (.running ⟨s.pc + 1, x⟩) := by
  simp [stepOracleWith, hp, stepRand_op (OracleProgram.toBaseProgram_getElem?_base hp) ho,
    OracleCfg.ofRandCfg]

theorem stepOracleWith_jump {w : ℕ} {p : OracleProgram B r Op} {s : State r} {t : ℕ}
    (hp : p[s.pc]? = some (.base (.jump t))) :
    stepOracleWith w p doQuery (.running s) = pure (.running ⟨t, s.data⟩) := by
  simp [stepOracleWith, hp, stepRand_jump (OracleProgram.toBaseProgram_getElem?_base hp),
    OracleCfg.ofRandCfg]

theorem stepOracleWith_branch {w : ℕ} {p : OracleProgram B r Op} {s : State r}
    {c : Cond r} {t : ℕ} (hp : p[s.pc]? = some (.base (.branch c t))) :
    stepOracleWith w p doQuery (.running s) =
      pure (.running ⟨if c.Holds s.data then t else s.pc + 1, s.data⟩) := by
  simp [stepOracleWith, hp, stepRand_branch (OracleProgram.toBaseProgram_getElem?_base hp),
    OracleCfg.ofRandCfg]

theorem stepOracleWith_halt {w : ℕ} {p : OracleProgram B r Op} {s : State r} {i : Fin r}
    (hp : p[s.pc]? = some (.base (.halt i))) :
    stepOracleWith w p doQuery (.running s) = pure (.halted (s.data.regs i) s.data) := by
  simp [stepOracleWith, hp, stepRand_halt (OracleProgram.toBaseProgram_getElem?_base hp),
    OracleCfg.ofRandCfg]

theorem stepOracleWith_oracle_zero {w : ℕ} {p : OracleProgram B r Op} {s : State r} {op : Op}
    {reqPtr reqLen repPtr repLenDst : Fin r}
    (hp : p[s.pc]? = some (.oracle op reqPtr reqLen repPtr repLenDst))
    (hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen))
    (hzero : s.data.regs reqLen = 0) :
    stepOracleWith w p doQuery (.running s) = (do
      let rep? ← doQuery op []
      pure (finishOracleStep w s repPtr repLenDst rep?)) := by
  simp only [stepOracleWith, hp, hreq, ↓reduceDIte]
  rw [hzero]

theorem stepOracleWith_oracle_succ {w : ℕ} {p : OracleProgram B r Op} {s : State r} {op : Op}
    {reqPtr reqLen repPtr repLenDst : Fin r} {k : ℕ}
    (hp : p[s.pc]? = some (.oracle op reqPtr reqLen repPtr repLenDst))
    (hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen))
    (hsucc : s.data.regs reqLen = k + 1) :
    stepOracleWith w p doQuery (.running s) = pure (.marshallingReq k s) := by
  simp only [stepOracleWith, hp, hreq, ↓reduceDIte]
  rw [hsucc]

theorem stepOracleWith_marshallingReq_zero {w : ℕ} {p : OracleProgram B r Op} {s : State r}
    {op : Op} {reqPtr reqLen repPtr repLenDst : Fin r}
    (hp : p[s.pc]? = some (.oracle op reqPtr reqLen repPtr repLenDst))
    (hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen)) :
    stepOracleWith w p doQuery (.marshallingReq 0 s) = (do
      let reqWords := readMemSlice s.data.mem (s.data.regs reqPtr) (s.data.regs reqLen)
      let rep? ← doQuery op reqWords
      pure (finishOracleStep w s repPtr repLenDst rep?)) := by
  simp [stepOracleWith, hp, hreq]

/-- During the first `t` ticks (`1 ≤ t ≤ reqLen`) of an in-bounds `.oracle` instruction,
`runOracleWith` stays purely in `.marshallingReq` and emits no external query. -/
theorem runOracleWith_oracle_of_le {w : ℕ} {p : OracleProgram B r Op} {s : State r} {op : Op}
    {reqPtr reqLen repPtr repLenDst : Fin r} {t : ℕ}
    (hp : p[s.pc]? = some (.oracle op reqPtr reqLen repPtr repLenDst))
    (hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen))
    (ht0 : 0 < t) (ht : t ≤ s.data.regs reqLen) :
    runOracleWith w p doQuery t (.running s) =
      pure (.marshallingReq (s.data.regs reqLen - t) s) := by
  cases t with
  | zero => omega
  | succ t' =>
    have hsucc : s.data.regs reqLen = (t' + (s.data.regs reqLen - (t' + 1))) + 1 := by omega
    rw [runOracleWith_succ, stepOracleWith_oracle_succ hp hreq hsucc, pure_bind,
      runOracleWith_marshallingReq]

theorem runOracleWith_add (w : ℕ) (p : OracleProgram B r Op) (T₁ T₂ : ℕ) (cfg : OracleCfg r) :
    runOracleWith w p doQuery (T₁ + T₂) cfg = (do
      let cfg' ← runOracleWith w p doQuery T₁ cfg
      runOracleWith w p doQuery T₂ cfg') :=
  OracleComp.iterate_add T₁ T₂ (stepOracleWith w p doQuery) cfg

/-- After `1 + s.data.regs reqLen` ticks on an in-bounds `.oracle` instruction, `runOracleWith`
invokes `doQuery` on the request slice and finishes with `finishOracleStep`. -/
theorem runOracleWith_oracle_query {w : ℕ} {p : OracleProgram B r Op} {s : State r} {op : Op}
    {reqPtr reqLen repPtr repLenDst : Fin r}
    (hp : p[s.pc]? = some (.oracle op reqPtr reqLen repPtr repLenDst))
    (hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen)) :
    runOracleWith w p doQuery (1 + s.data.regs reqLen) (.running s) = (do
      let reqWords := readMemSlice s.data.mem (s.data.regs reqPtr) (s.data.regs reqLen)
      let rep? ← doQuery op reqWords
      pure (finishOracleStep w s repPtr repLenDst rep?)) := by
  rcases Nat.eq_zero_or_pos (s.data.regs reqLen) with hzero | hpos
  · rw [hzero, Nat.add_zero, runOracleWith_succ, stepOracleWith_oracle_zero hp hreq hzero]
    simp only [readMemSlice, List.range_zero, List.map_nil, bind_assoc, pure_bind,
      runOracleWith_zero]
  · rw [show 1 + s.data.regs reqLen = s.data.regs reqLen + 1 by omega, runOracleWith_add,
      runOracleWith_oracle_of_le hp hreq hpos le_rfl, Nat.sub_self, pure_bind,
      runOracleWith_succ, stepOracleWith_marshallingReq_zero hp hreq]
    simp only [bind_assoc, pure_bind, runOracleWith_zero]

theorem runOracleWith_oracle {w : ℕ} {p : OracleProgram B r Op} {s : State r} {op : Op}
    {reqPtr reqLen repPtr repLenDst : Fin r} {rep : List ℕ}
    (hp : p[s.pc]? = some (.oracle op reqPtr reqLen repPtr repLenDst))
    (hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen))
    (hrep : doQuery op (readMemSlice s.data.mem (s.data.regs reqPtr) (s.data.regs reqLen)) =
      pure (some rep))
    (hval : OracleReplyValid w s repPtr rep) :
    runOracleWith w p doQuery
        (1 + (readMemSlice s.data.mem (s.data.regs reqPtr) (s.data.regs reqLen)).length +
          rep.length)
        (.running s) =
      pure (.running ⟨s.pc + 1,
        (writeSlice s.data (s.data.regs repPtr) rep).set repLenDst rep.length⟩) := by
  rw [length_readMemSlice, runOracleWith_add, runOracleWith_oracle_query hp hreq]
  dsimp only
  rw [hrep, pure_bind, pure_bind]
  exact runOracleWith_finishOracleStep hval

theorem stepOracleWith_oracle_overflow {w : ℕ} {p : OracleProgram B r Op} {s : State r} {op : Op}
    {reqPtr reqLen repPtr repLenDst : Fin r}
    (hp : p[s.pc]? = some (.oracle op reqPtr reqLen repPtr repLenDst))
    (hreq : ¬ SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen)) :
    stepOracleWith w p doQuery (.running s) = pure .faulted := by
  simp [stepOracleWith, hp, hreq]

theorem stepOracleWith_bounded {w : ℕ} {p : OracleProgram B r Op} {cfg cfg' : OracleCfg r}
    (hcfg : cfg.Bounded w) (hmem : cfg' ∈ (stepOracleWith w p doQuery cfg).support) :
    cfg'.Bounded w := by
  cases cfg with
  | halted _ _ | faulted | marshallingRep k _ =>
    first
    | exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ hcfg
    | (cases k <;> exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ hcfg)
  | marshallingReq k s =>
    cases k with
    | succ k => exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ hcfg
    | zero =>
      cases hpc : p[s.pc]? with
      | none =>
        simp only [stepOracleWith, hpc] at hmem
        exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ trivial
      | some instr =>
        cases instr with
        | base _ =>
          simp only [stepOracleWith, hpc] at hmem
          exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ trivial
        | oracle op reqPtr reqLen repPtr repLenDst =>
          by_cases hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen)
          · simp only [stepOracleWith, hpc, hreq, ↓reduceDIte,
              OracleComp.mem_supportWith_bind_iff] at hmem
            obtain ⟨rep?, _, heq⟩ := hmem
            exact (OracleComp.eq_of_mem_supportWith_pure heq).symm ▸
              finishOracleStep_bounded hcfg repPtr repLenDst rep?
          · simp only [stepOracleWith, hpc, hreq, ↓reduceDIte] at hmem
            exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ trivial
  | running s =>
    cases hpc : p[s.pc]? with
    | none =>
      simp only [stepOracleWith, hpc] at hmem
      exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ trivial
    | some instr =>
      cases instr with
      | base _ =>
        simp only [stepOracleWith, hpc, OracleComp.mem_supportWith_bind_iff] at hmem
        obtain ⟨rcfg, hrcfg, heq⟩ := hmem
        change rcfg ∈ (ProbOracleComp.sample (stepRand w p.toBaseProgram (.running s))).support
          at hrcfg
        rw [ProbOracleComp.support_sample, ProbComp.support_eval] at hrcfg
        exact (OracleComp.eq_of_mem_supportWith_pure heq) ▸
          OracleCfg.Bounded.ofRandCfg (stepRand_bounded (cfg := .running s) hcfg hrcfg)
      | oracle op reqPtr reqLen repPtr repLenDst =>
        by_cases hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen)
        · simp only [stepOracleWith, hpc, hreq, ↓reduceDIte] at hmem
          cases hlen : s.data.regs reqLen with
          | zero =>
            simp only [hlen, OracleComp.mem_supportWith_bind_iff] at hmem
            obtain ⟨rep?, _, heq⟩ := hmem
            exact (OracleComp.eq_of_mem_supportWith_pure heq).symm ▸
              finishOracleStep_bounded hcfg repPtr repLenDst rep?
          | succ k =>
            simp only [hlen] at hmem
            exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ hcfg
        · simp only [stepOracleWith, hpc, hreq, ↓reduceDIte] at hmem
          exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ trivial

theorem runOracleWith_bounded {w T : ℕ} {p : OracleProgram B r Op} {cfg cfg' : OracleCfg r}
    (hcfg : cfg.Bounded w) (hmem : cfg' ∈ (runOracleWith w p doQuery T cfg).support) :
    cfg'.Bounded w :=
  OracleComp.iterate_invariant (possible := fun _ => Set.univ)
    (fun _ s => s.Bounded w) hcfg (fun _ _ _ hs _ hstep => stepOracleWith_bounded hs hstep)
    cfg' hmem

theorem runOracleWith_bounded_init {w T : ℕ} {p : OracleProgram B r Op} {input : List ℕ}
    {cfg : OracleCfg r} (hi : InputFits w input)
    (hmem : cfg ∈ (runOracleWith w p doQuery T (.running (.init input))).support) :
    cfg.Bounded w :=
  runOracleWith_bounded (cfg := .running (.init input)) (Data.Bounded.init hi) hmem

private def reqCredit (p : OracleProgram B r Op) : OracleCfg r → ℕ
  | .marshallingReq rem s =>
    match p[s.pc]? with
    | some (.oracle _ _ reqLen _ _) => s.data.regs reqLen - rem
    | _ => 0
  | _ => 0

private theorem reqCredit_finishOracleStep (p : OracleProgram B r Op) (w : ℕ) (s : State r)
    (repPtr repLenDst : Fin r) (rep? : Option (List ℕ)) :
    reqCredit p (finishOracleStep w s repPtr repLenDst rep?) = 0 := by
  cases rep? with
  | none => rfl
  | some rep =>
    simp only [finishOracleStep]
    split_ifs
    · cases rep.length <;> rfl
    · rfl

private theorem isCostBounded_runOracleWith_aux {w : ℕ} {p : OracleProgram B r Op}
    {cost : Query → ℕ} {scale : ℕ}
    (hdo : ∀ op req, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (doQuery op req) (scale * (1 + req.length)))
    (T : ℕ) (cfg : OracleCfg r) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (runOracleWith w p doQuery T cfg) (scale * (T + reqCredit p cfg)) := by
  induction T generalizing cfg with
  | zero => exact OracleComp.IsCostBounded.pure cfg _
  | succ T ih =>
    have hfin (cfg' : OracleCfg r) (h0 : reqCredit p cfg' = 0) :
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
          (runOracleWith w p doQuery T cfg') (scale * (T + 1 + reqCredit p cfg)) :=
      (ih cfg').mono (Nat.mul_le_mul_left scale (by omega))
    have hq (s : State r) (op : Op) (req : List ℕ) (repPtr repLenDst : Fin r)
        (hle : req.length ≤ reqCredit p cfg) :
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
          ((doQuery op req >>= fun rep? => pure (finishOracleStep w s repPtr repLenDst rep?)) >>=
            runOracleWith w p doQuery T) (scale * (T + 1 + reqCredit p cfg)) := by
      simp only [bind_assoc, pure_bind]
      refine ((hdo op req).bind fun rep? =>
        (ih _).mono (by rw [reqCredit_finishOracleStep, Nat.add_zero])).mono ?_
      nlinarith
    rw [runOracleWith_succ]
    cases cfg with
    | halted _ _ | faulted => simpa only [stepOracleWith, pure_bind] using hfin _ rfl
    | marshallingRep k _ =>
      cases k <;> simpa only [stepOracleWith, pure_bind] using hfin _ rfl
    | marshallingReq k s =>
      cases k with
      | succ k =>
        rw [stepOracleWith_marshallingReq_succ, pure_bind]
        refine (ih _).mono (Nat.mul_le_mul_left scale ?_)
        rcases hp : p[s.pc]? with _ | ⟨_⟩ | ⟨_, _, _, _, _⟩ <;> simp only [reqCredit, hp] <;> omega
      | zero =>
        rcases hp : p[s.pc]? with _ | ⟨_⟩ | ⟨op, reqPtr, reqLen, repPtr, repLenDst⟩
        · simpa only [stepOracleWith, hp, pure_bind] using hfin .faulted rfl
        · simpa only [stepOracleWith, hp, pure_bind] using hfin .faulted rfl
        · by_cases hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen)
          · simp only [stepOracleWith, hp, hreq, ↓reduceDIte]
            exact hq s op _ repPtr repLenDst (by simp [length_readMemSlice, reqCredit, hp])
          · simpa only [stepOracleWith, hp, hreq, ↓reduceDIte, pure_bind] using hfin .faulted rfl
    | running s =>
      rcases hp : p[s.pc]? with _ | ⟨_⟩ | ⟨op, reqPtr, reqLen, repPtr, repLenDst⟩
      · simpa only [stepOracleWith, hp, pure_bind] using hfin .faulted rfl
      · simp only [stepOracleWith, hp, bind_assoc, pure_bind]
        exact ProbOracleComp.isCostBounded_sample_bind fun rcfg =>
          hfin (OracleCfg.ofRandCfg rcfg) (by cases rcfg <;> rfl)
      · by_cases hreq : SliceInBounds w (s.data.regs reqPtr) (s.data.regs reqLen)
        · simp only [stepOracleWith, hp, hreq, ↓reduceDIte]
          cases hlen : s.data.regs reqLen with
          | zero => exact hq s op [] repPtr repLenDst (by simp)
          | succ k =>
            rw [pure_bind]
            exact (ih _).mono (Nat.mul_le_mul_left scale (by simp [reqCredit, hp, hlen]))
        · simpa only [stepOracleWith, hp, hreq, ↓reduceDIte, pure_bind] using hfin .faulted rfl

/-- **Unconditional request-length cost bound:** if every `doQuery op req` has external query cost
at most `scale * (1 + req.length)`, then any `T`-tick run from `.running s` has total external
query cost at most `scale * T`, even when `T` expires mid-call or a reply faults. -/
theorem isCostBounded_runOracleWith {w : ℕ} {p : OracleProgram B r Op}
    {cost : Query → ℕ} {scale : ℕ}
    (hdo : ∀ op req, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (doQuery op req) (scale * (1 + req.length)))
    (T : ℕ) (s : State r) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (runOracleWith w p doQuery T (.running s)) (scale * T) := by
  simpa only [reqCredit, Nat.add_zero] using isCostBounded_runOracleWith_aux hdo T (.running s)

end RunOracleWith

/-! ## Word-slice and `FunctionOracleComp` specializations -/

section Specializations

variable {Op : Type}

/-- Clocked `T`-step run over direct `List ℕ` word-slice oracle channels. -/
@[expose] def runOracleWords (w : ℕ) (p : OracleProgram B r Op) (T : ℕ) (cfg : OracleCfg r) :
    WordRAMOracleComp Op (OracleCfg r) :=
  runOracleWith w p queryWordSlice T cfg

/-- Clocked `T`-step run over `FunctionOracleComp` using a `FunctionOracleCodec`. -/
@[expose] def runOracleCodec (w : ℕ) (p : OracleProgram B r Op) (codec : FunctionOracleCodec)
    (T : ℕ)
    (cfg : OracleCfg r) : FunctionOracleComp Op (OracleCfg r) :=
  runOracleWith w p (queryWithCodec codec) T cfg

/-- Canonical `FunctionOracleComp` clocked run using `FunctionOracleCodec.packed w`. -/
@[expose] def runOracle (w : ℕ) (p : OracleProgram B r Op) (T : ℕ) (cfg : OracleCfg r) :
    FunctionOracleComp Op (OracleCfg r) :=
  runOracleCodec w p (.packed w) T cfg

/-- **Unconditional word-query cost bound for `runOracleWords`:** across any `T`-tick run from
`.running s` (including truncated and faulting runs), `∑ (1 + req_i.length) ≤ T`. -/
theorem isCostBounded_runOracleWords (w : ℕ) (p : OracleProgram B r Op) (T : ℕ) (s : State r) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun q : Op × List ℕ => 1 + q.2.length)
      (runOracleWords w p T (.running s)) T := by
  have hdo : ∀ (op : Op) (req : List ℕ),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun q : Op × List ℕ => 1 + q.2.length)
        (queryWordSlice op req) (1 * (1 + req.length)) := fun op req => by
    rw [queryWordSlice, Nat.one_mul, OracleComp.isCostBounded_map_iff]
    exact OracleComp.IsCostBounded.query (Sum.inr (op, req))
  simpa only [runOracleWords, Nat.one_mul] using isCostBounded_runOracleWith hdo T s

/-- **Unconditional bit-query cost bound for `runOracle`:** across any `T`-tick run from
`.running s` (including truncated and faulting runs), `∑ (1 + reqBits_i.length) ≤ max 1 w * T`. -/
theorem isCostBounded_runOracle (w : ℕ) (p : OracleProgram B r Op) (T : ℕ) (s : State r) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun q : Op × List Bool => 1 + q.2.length)
      (runOracle w p T (.running s)) (max 1 w * T) := by
  have hdo : ∀ (op : Op) (req : List ℕ),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun q : Op × List Bool => 1 + q.2.length)
        (queryWithCodec (.packed w) op req) (max 1 w * (1 + req.length)) := fun op req => by
    rw [queryWithCodec, OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.query
      (Sum.inr (op, (FunctionOracleCodec.packed w).encodeReq req))).mono ?_
    simp only [Sum.elim_inr]
    cases req with
    | nil =>
      simp only [FunctionOracleCodec.packed_encodeReq_nil, List.length_nil]
      nlinarith [le_max_left 1 w]
    | cons b ws =>
      simp only [FunctionOracleCodec.packed_encodeReq_cons, List.length_cons]
      have htake : ((unpackBitsRaw w ws).take b).length ≤ (unpackBitsRaw w ws).length := by
        simp [List.length_take]
      have hunpack : (unpackBitsRaw w ws).length = w * ws.length := by
        simp only [unpackBitsRaw, List.length_flatMap, BitString.length_lowBits,
          List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
      have h1 : 1 ≤ max 1 w := le_max_left 1 w
      have hw : w ≤ max 1 w := le_max_right 1 w
      nlinarith
  exact isCostBounded_runOracleWith hdo T s

end Specializations

/-! ## Exact two-way embedding with `WordRAM.runRand` and deterministic `WordRAM.Executes` -/

section Embedding

variable {Op Query : Type} {spec : Query → Type}
  {doQuery : Op → List ℕ → ProbOracleComp spec (Option (List ℕ))}

theorem stepOracleWith_ofProgram (w : ℕ) (p : Program B r) (cfg : RandCfg r) :
    stepOracleWith w (OracleProgram.ofProgram p) doQuery (.ofRandCfg cfg) = (do
      let rcfg ← ProbOracleComp.sample (stepRand w p cfg)
      pure (OracleCfg.ofRandCfg rcfg)) := by
  cases cfg with
  | halted v d => simp [OracleCfg.ofRandCfg, stepRand_halted]
  | faulted => simp [OracleCfg.ofRandCfg, stepRand_faulted]
  | running s =>
    cases hpc : p[s.pc]? with
    | none =>
      simp [OracleCfg.ofRandCfg, stepOracleWith, hpc, stepRand_none hpc]
    | some _ =>
      simp [OracleCfg.ofRandCfg, stepOracleWith, hpc]

theorem runOracleWith_ofProgram (w : ℕ) (p : Program B r) (T : ℕ) (cfg : RandCfg r) :
    runOracleWith w (OracleProgram.ofProgram p) doQuery T (.ofRandCfg cfg) = (do
      let rcfg ← ProbOracleComp.sample (runRand w p T cfg)
      pure (OracleCfg.ofRandCfg rcfg)) := by
  induction T generalizing cfg with
  | zero => simp [runOracleWith_zero, runRand_zero]
  | succ T ih =>
    rw [runOracleWith_succ, stepOracleWith_ofProgram, runRand_succ, ProbOracleComp.sample_bind,
      bind_assoc, bind_assoc]
    refine congrArg (ProbOracleComp.sample (stepRand w p cfg) >>= ·) (funext fun rcfg => ?_)
    rw [pure_bind, ih rcfg]

/-- **Two-way randomized embedding.** Every oracle-free `OracleProgram` (`IsOracleFree`) agrees
step-for-step with `WordRAM.runRand` on its erased base program `p.toBaseProgram`. -/
theorem runOracleWith_eq_sample_runRand {w T : ℕ} {p : OracleProgram B r Op}
    (hp : p.IsOracleFree) (cfg : RandCfg r) :
    runOracleWith w p doQuery T (.ofRandCfg cfg) = (do
      let rcfg ← ProbOracleComp.sample (runRand w p.toBaseProgram T cfg)
      pure (OracleCfg.ofRandCfg rcfg)) := by
  conv_lhs => rw [← OracleProgram.ofProgram_toBaseProgram_of_isOracleFree hp]
  exact runOracleWith_ofProgram w p.toBaseProgram T cfg

private theorem pure_eq_bind_sample_iff {α β : Type} {f : α → β} (hf : Function.Injective f)
    {m : ProbComp α} {a : α} :
    (ProbOracleComp.sample (spec := spec) m >>= fun x => pure (f x)) = pure (f a) ↔
      m = pure a := by
  constructor
  · intro h
    induction m using OracleComp.induction with
    | pure x =>
      simp only [ProbOracleComp.sample_pure, pure_bind] at h
      have hmem : f x ∈ (pure (f a) : ProbOracleComp spec β).support := by rw [← h]; simp
      exact congrArg pure (hf (OracleComp.eq_of_mem_supportWith_pure hmem))
    | query_bind q cont _ =>
      exfalso
      have h0 : OracleComp.IsCostBounded (fun _ : ℕ ⊕ Query => 1)
          (ProbOracleComp.sample (spec := spec) (PFunctor.FreeM.bind (OracleComp.query q) cont) >>=
            fun x => pure (f x)) 0 :=
        h.symm ▸ OracleComp.IsCostBounded.pure (f a) 0
      rw [ProbOracleComp.sample, OracleComp.substitute_bind, OracleComp.substitute_query,
        PFunctor.FreeM.bind_eq_bind, bind_assoc, OracleComp.query] at h0
      have hle := (OracleComp.IsCostBounded.liftBind_iff.mp h0).1
      omega
  · rintro rfl; simp

/-- **Two-way deterministic state-and-memory embedding.** On an oracle-free, `rand`-free
`OracleProgram`, clocked execution halts cleanly with `(v, d)` iff deterministic `Runs` + `halt`
reaches `d` and outputs `v` in `≤ T` steps. -/
theorem runOracleWith_eq_pure_halted_iff {w T : ℕ} {p : OracleProgram B r Op}
    (ho : p.IsOracleFree) (hr : p.IsRandFree) {s : State r} {v : ℕ} {d : Data r} :
    runOracleWith w p doQuery T (.running s) = pure (OracleCfg.halted v d) ↔
      ∃ t m, m + 1 ≤ T ∧ Runs w p.toBaseProgram s t m ∧ step w p.toBaseProgram t = .halt v ∧
        t.data = d := by
  have hr' : p.toBaseProgram.IsRandFree := by
    rw [← OracleProgram.ofProgram_toBaseProgram_of_isOracleFree ho] at hr
    intro i hi
    exact hr (.base i) (by simp [OracleProgram.ofProgram, hi])
  change runOracleWith w p doQuery T (.ofRandCfg (.running s)) =
      pure (OracleCfg.ofRandCfg (.halted v d)) ↔ _
  rw [runOracleWith_eq_sample_runRand ho (.running s),
    pure_eq_bind_sample_iff OracleCfg.ofRandCfg_injective]
  exact runRand_eq_pure_halted_iff_of_isRandFree hr'

/-- **Two-way scalar deterministic embedding** matching `WordRAM.Executes`. -/
theorem exists_data_runOracleWith_eq_pure_halted_iff_executes {w T : ℕ}
    {p : OracleProgram B r Op} (ho : p.IsOracleFree) (hr : p.IsRandFree) {s : State r} {v : ℕ} :
    (∃ d, runOracleWith w p doQuery T (.running s) = pure (OracleCfg.halted v d)) ↔
      ∃ n ≤ T, Executes w p.toBaseProgram s v n := by
  simp only [runOracleWith_eq_pure_halted_iff ho hr]
  constructor
  · rintro ⟨d, t, m, hmT, hrun, hhalt, rfl⟩
    exact ⟨m + 1, hmT, t, m, hrun, hhalt, rfl⟩
  · rintro ⟨n, hnT, t, m, hrun, hhalt, rfl⟩
    exact ⟨t.data, t, m, hnT, hrun, hhalt, rfl⟩

end Embedding

attribute [irreducible] runOracleWith

end Cslib.WordRAM
