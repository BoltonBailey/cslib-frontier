/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.AuxPDASpace.Basic
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Circuit.Boolean.Tableau.LocalValueGame
import CslibFrontier.Computability.Complexity.Classes.AuxPDASpace.DetPdaCompiler
import CslibFrontier.Computability.Complexity.Classes.AuxPDASpace.UpperBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

/-!
# Cook's lower bound (`P ⊆ DetAuxPDASpace(log₂ n)`) and characterization equalities

Completes Cook's theorem [Cook1971] characterizing deterministic polynomial time by logarithmic-
space auxiliary pushdown automata:

$$\mathsf{P} = \mathsf{DetAuxPDASpace}(\log_2 n) = \mathsf{AuxPDASpace}(\log_2 n)$$

for every injective binary encoding `enc : α ↪ List Bool`.

## Proof overview

For any `A ∈ P enc`, the local circuit-value game on the `(n + 2) ^ D`-step tableau of a
polynomial-time decider (`Cslib.Circuits.Boolean.Tableau.ValueGame`) evaluates wire claims where
only `(wire, value, outcome)` vary across calls. We evaluate this game tree deterministically by
depth-first search (`dfsMachine`), serializing each parent's wire index LSB-first onto the pushdown
stack (`wireBits`) and reconstructing it MSB-first on pop via `2 * acc + b` in `O(log n)` work
space. Compiling `dfsMachine` via `exists_detAuxPDA_decidesInSpace` establishes
`P ⊆ DetAuxPDASpace(log₂ n)`. Combining this with the upper bound `AuxPDASpace(log₂ n) ⊆ AL ⊆ P`
from `AuxPDASpace.UpperBound` yields all three equalities of Cook's theorem.

## Main results

* `Cslib.Complexity.DetAuxPDASpace_log_eq_P`: **`DetAuxPDASpace(log₂ n) = P`** [Cook1971].
* `Cslib.Complexity.AuxPDASpace_log_eq_P`: **`AuxPDASpace(log₂ n) = P`** [Cook1971].
* `Cslib.Complexity.DetAuxPDASpace_log_eq_AuxPDASpace_log`:
  **`DetAuxPDASpace(log₂ n) = AuxPDASpace(log₂ n)`** [Cook1971].
* `Cslib.Complexity.LogCFL_subset_P`: **`LogCFL ⊆ P`** over any injective binary encoding, as a
  corollary of Cook's theorem (`AuxPDASpace(log₂ n) = P`) [Cook1971].

## Implementation notes

* The DFS step invariants `DfsInv` and `DfsWireLoopInv` are modeled as `Prop`-valued structures
  carrying `DetPushdownQueryMachine.ValidStep` and named bounds, eliminating positional projection
  chains across the stack-serialization and evaluation inductions.
* `dfs_eval_correct` establishes exact stack balance and win-value soundness by induction on the
  wire-index rank `if o.isSome then 0 else w + 1`.

## References

* [S. A. Cook, *Characterizations of Pushdown Machines in Terms of Time-Bounded Computers*,
  JACM 18(1), 1971][Cook1971]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
  Cslib.Circuits.Boolean.Tableau.ValueGame

/-! ### 1. Deterministic DFS evaluator state and wire serialization -/

/-- Modes of the deterministic DFS evaluator for `LocalValueGame.localMachine`. -/
private inductive DfsMode where
  | descend
  | pushBits
  | pushTag0
  | pushTag1
  | retMode
  | popTag0
  | popV
  | popBits
  | afterPop
  deriving DecidableEq

private instance : Fintype DfsMode where
  elems := {.descend, .pushBits, .pushTag0, .pushTag1, .retMode, .popTag0, .popV, .popBits,
    .afterPop}
  complete x := by cases x <;> simp

/-- Abstract state of the deterministic DFS evaluator (`O(log n)` bits, zero `List Bool` fields). -/
private structure DfsState where
  n : ℕ
  T : ℕ
  w : ℕ
  v : Bool
  o : Option Bool
  savedW : ℕ
  savedV : Bool
  tag0 : Bool
  tag1 : Bool
  ret : Bool
  mode : DfsMode
  op : DetPdaOp

noncomputable section

private enc_structure encDfsState : DfsState where
  n : encNat, T : encNat, w : encNat, v : encBool, o : (encSilentOption encBool),
  savedW : encNat, savedV : encBool, tag0 : encBool, tag1 : encBool, ret : encBool,
  mode : (encFinite DfsMode), op : (encFinite DetPdaOp)

end

attribute [local fun_prop] encDfsState_mk_budget encDfsState_n_budget encDfsState_T_budget
  encDfsState_w_budget encDfsState_v_budget encDfsState_o_budget encDfsState_savedW_budget
  encDfsState_savedV_budget encDfsState_tag0_budget encDfsState_tag1_budget
  encDfsState_ret_budget encDfsState_mode_budget encDfsState_op_budget

/-- Stack bits produced when pushing wire index `w : ℕ` LSB-first onto a stack. -/
private def wireBits : ℕ → List (Option Bool)
  | 0 => []
  | w + 1 => wireBits ((w + 1) / 2) ++ [some (decide ((w + 1) % 2 = 1))]

private theorem wireBits_eq (w : ℕ) (hw : w ≠ 0) :
    wireBits w = wireBits (w / 2) ++ [some (decide (w % 2 = 1))] := by
  cases w with
  | zero => exact absurd rfl hw
  | succ w => rw [wireBits]

/-- Tableau time horizon `(n + 2) ^ D` for input length `n` and degree `D`. -/
private abbrev dfsHorizon (D n : ℕ) : ℕ := (n + 2) ^ D

/-! ### 2. Tableau-game DFS pushdown query machine -/

section TableauDFS

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
  (tm : MultiTapeTM k Bool State)

private def DfsWin (x : List Bool) (T w : ℕ) (v : Bool) (o : Option Bool) : Prop :=
  match o with
  | some r => r = true
  | none => MultiTapeATM.WordGame.Wins (update tm (encLocal x))
      (position tm (encLocal x) ⟨x, T, w, v⟩)

private theorem dfsLocalNext_spec {x : List Bool} {T w : ℕ} {v : Bool}
    (hw : w < x.length + numGates k State T) (b : Bool) :
    ∃ w' v' o', w' < x.length + numGates k State T ∧
      (localMachine tm ⟨0, 0, 0, false⟩).next ((⟨x.length, T, w, v⟩, none), x[w]?, b) =
        (⟨x.length, T, w', v'⟩, o') ∧
      (o' = none → w' < w) ∧
      (DfsWin tm x T w' v' o' ↔
        match Claim.outcome tm ⟨x, T, w, v⟩ with
        | some r => r = true
        | none => MultiTapeATM.WordGame.Wins (update tm (encLocal x))
            (position tm (encLocal x) (Claim.next tm ⟨x, T, w, v⟩ b))) := by
  cases ho : Claim.outcome tm ⟨x, T, w, v⟩ with
  | some r =>
    exact ⟨w, v, some r, hw, localMachine_next_of_outcome_some ⟨0, 0, 0, false⟩ ho b,
      nofun, Iff.rfl⟩
  | none =>
    have hlt : (Claim.next tm ⟨x, T, w, v⟩ b).wire < w := next_lt ho hw b
    refine ⟨(Claim.next tm ⟨x, T, w, v⟩ b).wire, (Claim.next tm ⟨x, T, w, v⟩ b).value, none,
      hlt.trans hw, localMachine_next_of_outcome_none ⟨0, 0, 0, false⟩ ho b, fun _ => hlt, ?_⟩
    have hcn : Claim.next tm ⟨x, T, w, v⟩ b =
        ⟨x, T, (Claim.next tm ⟨x, T, w, v⟩ b).wire, (Claim.next tm ⟨x, T, w, v⟩ b).value⟩ :=
      Claim.ext (by rw [Claim.next_eq]) (by rw [Claim.next_eq]) rfl rfl
    simp only [DfsWin]
    rw [← hcn]

private def dfsQuery (st : DfsState) : ℕ :=
  match st.mode with
  | .descend | .afterPop => st.w
  | _ => 0

private noncomputable def dfsNext : DfsState × Option Bool × Option (Option Bool) → DfsState
  | (st, bIn, top) =>
    match st.mode with
    | .descend =>
      match st.o with
      | some r => { st with ret := r, mode := .retMode, op := .stay }
      | none =>
        let nxt := (localMachine tm ⟨0, 0, 0, false⟩).next
          ((⟨st.n, st.T, st.w, st.v⟩, none), bIn, false)
        { st with
          w := nxt.1.wire
          v := nxt.1.value
          o := nxt.2
          savedW := st.w
          savedV := st.v
          tag0 := false
          tag1 := false
          mode := .pushBits
          op := .pushDelim }
    | .pushBits =>
      if st.savedW = 0 then
        { st with
          mode := .pushTag0
          op := if st.savedV then .pushTrue else .pushFalse }
      else
        { st with
          savedW := st.savedW / 2
          mode := .pushBits
          op := if st.savedW % 2 = 1 then .pushTrue else .pushFalse }
    | .pushTag0 =>
      { st with
        mode := .pushTag1
        op := if st.tag0 then .pushTrue else .pushFalse }
    | .pushTag1 =>
      { st with
        mode := .descend
        op := if st.tag1 then .pushTrue else .pushFalse }
    | .retMode =>
      match top with
      | none => { st with op := .halt }
      | some (some t1) => { st with tag1 := t1, mode := .popTag0, op := .pop }
      | some none => { st with op := .halt }
    | .popTag0 =>
      match top with
      | some (some t0) => { st with tag0 := t0, mode := .popV, op := .pop }
      | _ => { st with op := .halt }
    | .popV =>
      match top with
      | some (some pv) => { st with savedV := pv, savedW := 0, mode := .popBits, op := .pop }
      | _ => { st with op := .halt }
    | .popBits =>
      match top with
      | some (some b) =>
        { st with savedW := 2 * st.savedW + b.toNat, mode := .popBits, op := .pop }
      | some none =>
        { st with
          w := st.savedW
          v := st.savedV
          o := none
          savedW := 0
          mode := .afterPop
          op := .pop }
      | none => { st with op := .halt }
    | .afterPop =>
      if !st.tag1 then
        let nxt := (localMachine tm ⟨0, 0, 0, false⟩).next
          ((⟨st.n, st.T, st.w, st.v⟩, none), bIn, true)
        { st with
          w := nxt.1.wire
          v := nxt.1.value
          o := nxt.2
          savedW := st.w
          savedV := st.v
          tag0 := st.ret
          tag1 := true
          mode := .pushBits
          op := .pushDelim }
      else
        let u := (localMachine tm ⟨0, 0, 0, false⟩).universal (⟨st.n, st.T, st.w, st.v⟩, none)
        let r' := if u then (st.tag0 && st.ret) else (st.tag0 || st.ret)
        { st with ret := r', mode := .retMode, op := .stay }

private noncomputable def dfsStart (D n : ℕ) : DfsState where
  n := n
  T := dfsHorizon D n
  w := outWire k State n (dfsHorizon D n)
  v := true
  o := none
  savedW := 0
  savedV := false
  tag0 := false
  tag1 := false
  ret := false
  mode := .descend
  op := .stay

private noncomputable def dfsMachine : DetPushdownQueryMachine DfsState where
  init := dfsStart (k := k) (State := State) 0 0
  query := dfsQuery
  next := dfsNext tm
  pdaOp := DfsState.op
  accept := DfsState.ret

private theorem dfsMachine_halted (st : DfsState) :
    (dfsMachine tm).halted st = decide (st.op = DetPdaOp.halt) := rfl

private theorem dfsMachine_query (st : DfsState) : (dfsMachine tm).query st = dfsQuery st := rfl

private theorem dfsMachine_next (p : DfsState × Option Bool × Option (Option Bool)) :
    (dfsMachine tm).next p = dfsNext tm p := rfl

private theorem dfsMachine_pdaOp (st : DfsState) : (dfsMachine tm).pdaOp st = st.op := rfl

/-! ### 3. DFS invariants, stack serialization, and trace correctness -/

/-- Step invariant maintained throughout a live `dfsMachine` run on `x` with horizon `T`. -/
private structure DfsInv (x : List Bool) (T : ℕ) (r : DfsState × List (Option Bool)) : Prop where
  /-- The configuration is not halted and does not pop an empty stack. -/
  validStep : (dfsMachine tm).ValidStep x r.1 r.2
  /-- Stored input length matches `x.length`. -/
  n_eq : r.1.n = x.length
  /-- Stored tableau time horizon matches `T`. -/
  T_eq : r.1.T = T
  /-- Current wire index lies in the tableau. -/
  w_lt : r.1.w < x.length + numGates k State T
  /-- Saved caller wire index lies in the tableau. -/
  savedW_lt : r.1.savedW < x.length + numGates k State T

/-- Loop invariant for the bit-push and bit-pop phases where `w` stays fixed
and `savedW ≤ bound`. -/
private structure DfsWireLoopInv (x : List Bool) (T w bound : ℕ)
    (r : DfsState × List (Option Bool)) : Prop where
  /-- The configuration takes a valid live step. -/
  validStep : (dfsMachine tm).ValidStep x r.1 r.2
  /-- Stored input length matches `x.length`. -/
  n_eq : r.1.n = x.length
  /-- Stored tableau time horizon matches `T`. -/
  T_eq : r.1.T = T
  /-- Active wire index stays equal to `w`. -/
  w_eq : r.1.w = w
  /-- Saved wire accumulator stays bounded by `bound`. -/
  savedW_le : r.1.savedW ≤ bound

section
variable {tm}

private theorem DfsWireLoopInv.mono_bound {x : List Bool} {T w b₁ b₂ : ℕ}
    {r : DfsState × List (Option Bool)} (h : DfsWireLoopInv tm x T w b₁ r) (hle : b₁ ≤ b₂) :
    DfsWireLoopInv tm x T w b₂ r where
  validStep := h.validStep
  n_eq := h.n_eq
  T_eq := h.T_eq
  w_eq := h.w_eq
  savedW_le := h.savedW_le.trans hle

private theorem DfsWireLoopInv.toDfsInv {x : List Bool} {T w bound : ℕ}
    {r : DfsState × List (Option Bool)} (h : DfsWireLoopInv tm x T w bound r)
    (hw : w < x.length + numGates k State T) (hb : bound < x.length + numGates k State T) :
    DfsInv tm x T r where
  validStep := h.validStep
  n_eq := h.n_eq
  T_eq := h.T_eq
  w_lt := h.w_eq.symm ▸ hw
  savedW_lt := h.savedW_le.trans_lt hb

end

/-- Generalized `pushBits` loop over an arbitrary underlying stack `base`. -/
private theorem dfs_pushBits_gen {x : List Bool} {T w : ℕ} {v : Bool} {o : Option Bool}
    {sv t0 t1 ret : Bool} :
    ∀ (sw : ℕ) (op : DetPdaOp) (_ : op ≠ .halt) (base : List (Option Bool)),
      ∃ N,
        (∀ i < N, DfsWireLoopInv tm x T w sw ((dfsMachine tm).run x i
          ⟨x.length, T, w, v, o, sw, sv, t0, t1, ret, .pushBits, op⟩ base)) ∧
        (dfsMachine tm).run x N
          ⟨x.length, T, w, v, o, sw, sv, t0, t1, ret, .pushBits, op⟩ base =
          (⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .descend,
              if t1 then .pushTrue else .pushFalse⟩,
            some t1 :: some t0 :: some sv :: wireBits sw ++ base) := by
  intro sw
  induction sw using Nat.strong_induction_on with
  | ind sw ih =>
    intro op hop base
    have hlive : (dfsMachine tm).halted
        ⟨x.length, T, w, v, o, sw, sv, t0, t1, ret, .pushBits, op⟩ = false := by
      simp [dfsMachine_halted, hop]
    by_cases h0 : sw = 0
    · subst h0
      -- Base case `sw = 0`: push `sv`, `t0`, and `t1` in three steps.
      have hl1 : decide ((if sv then DetPdaOp.pushTrue else .pushFalse) = .halt) = false := by
        cases sv <;> decide
      have hl2 : decide ((if t0 then DetPdaOp.pushTrue else .pushFalse) = .halt) = false := by
        cases t0 <;> decide
      have hs1 : (dfsMachine tm).step x
          ⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .pushBits, op⟩ base =
          (⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .pushTag0,
            if sv then .pushTrue else .pushFalse⟩, some sv :: base) := by
        rw [DetPushdownQueryMachine.step, hlive]
        cases sv <;> simp [dfsMachine_next, dfsMachine_pdaOp, dfsNext, detPdaApply]
      have hs2 : (dfsMachine tm).step x
          ⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .pushTag0,
            if sv then .pushTrue else .pushFalse⟩ (some sv :: base) =
          (⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .pushTag1,
            if t0 then .pushTrue else .pushFalse⟩, some t0 :: some sv :: base) := by
        rw [DetPushdownQueryMachine.step, dfsMachine_halted, hl1]
        cases t0 <;> simp [dfsMachine_next, dfsMachine_pdaOp, dfsNext, detPdaApply]
      have hs3 : (dfsMachine tm).step x
          ⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .pushTag1,
            if t0 then .pushTrue else .pushFalse⟩ (some t0 :: some sv :: base) =
          (⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .descend,
            if t1 then .pushTrue else .pushFalse⟩, some t1 :: some t0 :: some sv :: base) := by
        rw [DetPushdownQueryMachine.step, dfsMachine_halted, hl2]
        cases t1 <;> simp [dfsMachine_next, dfsMachine_pdaOp, dfsNext, detPdaApply]
      refine ⟨3, fun i hi => ?_, ?_⟩
      · have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · refine ⟨⟨hlive, fun hp => ?_⟩, rfl, rfl, rfl, le_rfl⟩
          cases sv <;> simp [DetPushdownQueryMachine.run, dfsMachine_pdaOp, dfsMachine_next,
            dfsNext] at hp
        · simp only [DetPushdownQueryMachine.run, hs1]
          refine ⟨⟨?_, fun hp => ?_⟩, rfl, rfl, rfl, le_rfl⟩
          · rw [dfsMachine_halted]
            exact hl1
          · cases t0 <;> simp [dfsMachine_pdaOp, dfsMachine_next, dfsNext] at hp
        · simp only [DetPushdownQueryMachine.run, hs1, hs2]
          refine ⟨⟨?_, fun hp => ?_⟩, rfl, rfl, rfl, le_rfl⟩
          · rw [dfsMachine_halted]
            exact hl2
          · cases t1 <;> simp [dfsMachine_pdaOp, dfsMachine_next, dfsNext] at hp
      · simp only [DetPushdownQueryMachine.run, hs1, hs2, hs3, wireBits]
        rfl
    · -- Recursive case `sw ≠ 0`: push `sw % 2` and recurse on `sw / 2`.
      set b := decide (sw % 2 = 1)
      let op1 : DetPdaOp := if sw % 2 = 1 then .pushTrue else .pushFalse
      have hop1 : op1 ≠ .halt := by
        dsimp only [op1]
        split_ifs <;> decide
      have hst1 : (dfsMachine tm).step x
          ⟨x.length, T, w, v, o, sw, sv, t0, t1, ret, .pushBits, op⟩ base =
          (⟨x.length, T, w, v, o, sw / 2, sv, t0, t1, ret, .pushBits, op1⟩, some b :: base) := by
        rw [DetPushdownQueryMachine.step, hlive]
        simp only [Bool.false_eq_true, ↓reduceIte, dfsMachine_next, dfsMachine_pdaOp,
          dfsNext, h0, op1, b]
        congr 1
        by_cases hm : sw % 2 = 1 <;> simp [hm, detPdaApply]
      have hdiv_lt : sw / 2 < sw := Nat.div_lt_self (Nat.pos_of_ne_zero h0) one_lt_two
      obtain ⟨N, hinv, hfin⟩ := ih (sw / 2) hdiv_lt op1 hop1 (some b :: base)
      refine ⟨N + 1, fun i hi => ?_, ?_⟩
      · cases i with
        | zero =>
          refine ⟨⟨hlive, fun hp => ?_⟩, rfl, rfl, rfl, le_rfl⟩
          simp only [DetPushdownQueryMachine.run, dfsMachine_pdaOp, dfsMachine_next, dfsNext,
            h0, ↓reduceIte] at hp
          split_ifs at hp
        | succ i =>
          simp only [DetPushdownQueryMachine.run, hst1]
          exact (hinv i (by omega)).mono_bound hdiv_lt.le
      · rw [DetPushdownQueryMachine.run, hst1, hfin, wireBits_eq sw h0]
        simp [b, List.append_assoc]

/-- Popping `wireBits sw` from stack `wireBits sw ++ base` starting in `popBits` with accumulator
`acc` reconstructs `acc * 2 ^ (wireBits sw).length + sw` (in particular, `sw` when `acc = 0`). -/
private theorem dfs_popBits_gen {x : List Bool} {T w : ℕ} {v : Bool} {o : Option Bool}
    {sv t0 t1 ret : Bool} :
    ∀ (sw acc : ℕ) (op : DetPdaOp) (_ : op ≠ .halt) (base : List (Option Bool)),
      ∃ N,
        (∀ i < N, DfsWireLoopInv tm x T w (acc * 2 ^ (wireBits sw).length + sw)
          ((dfsMachine tm).run x i
            ⟨x.length, T, w, v, o, acc, sv, t0, t1, ret, .popBits, op⟩ (wireBits sw ++ base))) ∧
        (dfsMachine tm).run x N
          ⟨x.length, T, w, v, o, acc, sv, t0, t1, ret, .popBits, op⟩ (wireBits sw ++ base) =
          (⟨x.length, T, w, v, o, acc * 2 ^ (wireBits sw).length + sw, sv, t0, t1, ret, .popBits,
              if sw = 0 then op else .pop⟩, base) := by
  intro sw
  induction sw using Nat.strong_induction_on with
  | ind sw ih =>
    intro acc op hop base
    by_cases h0 : sw = 0
    · subst h0
      exact ⟨0, fun i hi => by omega, by simp [DetPushdownQueryMachine.run, wireBits]⟩
    · have hdiv_lt : sw / 2 < sw := Nat.div_lt_self (Nat.pos_of_ne_zero h0) one_lt_two
      set b := decide (sw % 2 = 1)
      have hwb : wireBits sw ++ base = wireBits (sw / 2) ++ (some b :: base) := by
        rw [wireBits_eq sw h0, List.append_assoc]
        rfl
      have hlen : (wireBits sw).length = (wireBits (sw / 2)).length + 1 := by
        rw [wireBits_eq sw h0, List.length_append, List.length_singleton]
      -- First pop `wireBits (sw / 2)` inductively, then shift in the LSB `b`.
      obtain ⟨N, hinv, hfin⟩ := ih (sw / 2) hdiv_lt acc op hop (some b :: base)
      let opMid : DetPdaOp := if sw / 2 = 0 then op else .pop
      have hopMid : opMid ≠ .halt := by
        dsimp only [opMid]
        split_ifs
        · exact hop
        · decide
      have hliveMid : (dfsMachine tm).halted
          ⟨x.length, T, w, v, o, acc * 2 ^ (wireBits (sw / 2)).length + sw / 2, sv, t0, t1, ret,
            .popBits, opMid⟩ = false := by
        simp [dfsMachine_halted, hopMid]
      have hval_eq : 2 * (acc * 2 ^ (wireBits (sw / 2)).length + sw / 2) + b.toNat =
          acc * 2 ^ (wireBits sw).length + sw := by
        have hb : b.toNat = sw % 2 := by
          dsimp only [b]
          have : sw % 2 = 0 ∨ sw % 2 = 1 := by omega
          rcases this with h | h <;> simp [h]
        have hdiv : 2 * (sw / 2) + sw % 2 = sw := Nat.div_add_mod sw 2
        rw [hlen, pow_succ', hb]
        linarith
      have hlast_step : (dfsMachine tm).step x
          ⟨x.length, T, w, v, o, acc * 2 ^ (wireBits (sw / 2)).length + sw / 2, sv, t0, t1, ret,
            .popBits, opMid⟩ (some b :: base) =
          (⟨x.length, T, w, v, o, acc * 2 ^ (wireBits sw).length + sw, sv, t0, t1, ret,
            .popBits, .pop⟩, base) := by
        rw [DetPushdownQueryMachine.step, hliveMid]
        simp only [Bool.false_eq_true, ↓reduceIte, dfsMachine_next, dfsMachine_pdaOp, dfsNext,
          List.head?_cons, detPdaApply, List.tail_cons, hval_eq]
      have hle_mid : acc * 2 ^ (wireBits (sw / 2)).length + sw / 2 ≤
          acc * 2 ^ (wireBits sw).length + sw := by
        have h1 : 2 ^ (wireBits (sw / 2)).length ≤ 2 ^ (wireBits sw).length := by
          rw [hlen, pow_succ']
          omega
        have h2 : acc * 2 ^ (wireBits (sw / 2)).length ≤ acc * 2 ^ (wireBits sw).length :=
          Nat.mul_le_mul_left acc h1
        omega
      refine ⟨N + 1, fun i hi => ?_, ?_⟩
      · rw [hwb]
        by_cases hiN : i < N
        · exact (hinv i hiN).mono_bound hle_mid
        · obtain rfl : i = N := by omega
          rw [hfin]
          exact ⟨⟨hliveMid, fun _ => List.cons_ne_nil _ _⟩, rfl, rfl, rfl, hle_mid⟩
      · rw [hwb, DetPushdownQueryMachine.run_add, hfin]
        change (dfsMachine tm).run x 1
          ⟨x.length, T, w, v, o, acc * 2 ^ (wireBits (sw / 2)).length + sw / 2, sv, t0, t1, ret,
            .popBits, opMid⟩ (some b :: base) = _
        rw [DetPushdownQueryMachine.run, hlast_step]
        simp only [DetPushdownQueryMachine.run, h0, ↓reduceIte]

private theorem dfsRun_of_halted {x : List Bool} {s : DfsState} {st : List (Option Bool)}
    (hh : (dfsMachine tm).halted s = true) :
    ∀ n, (dfsMachine tm).run x n s st = (s, st) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [DetPushdownQueryMachine.run, DetPushdownQueryMachine.step, hh, ↓reduceIte, ih]

private def DfsTrace (x : List Bool) (T : ℕ)
    (s₁ s₂ : DfsState × List (Option Bool)) : Prop :=
  ∃ N, (∀ i < N, DfsInv tm x T ((dfsMachine tm).run x i s₁.1 s₁.2)) ∧
    (dfsMachine tm).run x N s₁.1 s₁.2 = s₂

private theorem dfsTrace_trans {x : List Bool} {T : ℕ}
    {s₁ s₂ s₃ : DfsState × List (Option Bool)}
    (h₁ : DfsTrace tm x T s₁ s₂) (h₂ : DfsTrace tm x T s₂ s₃) :
    DfsTrace tm x T s₁ s₃ := by
  obtain ⟨N₁, hi₁, hf₁⟩ := h₁
  obtain ⟨N₂, hi₂, hf₂⟩ := h₂
  refine ⟨N₁ + N₂, fun i hi => ?_, by rw [DetPushdownQueryMachine.run_add, hf₁, hf₂]⟩
  by_cases hlt : i < N₁
  · exact hi₁ i hlt
  · obtain ⟨j, rfl⟩ : ∃ j, i = N₁ + j := ⟨i - N₁, by omega⟩
    rw [DetPushdownQueryMachine.run_add, hf₁]
    exact hi₂ j (by omega)

private theorem dfsTrace_step {x : List Bool} {T : ℕ}
    {s₁ s₂ : DfsState × List (Option Bool)}
    (hinv : DfsInv tm x T s₁) (hstep : (dfsMachine tm).step x s₁.1 s₁.2 = s₂) :
    DfsTrace tm x T s₁ s₂ := by
  refine ⟨1, fun i hi => ?_, by simp only [DetPushdownQueryMachine.run, hstep]⟩
  have hi0 : i = 0 := by omega
  subst hi0
  exact hinv

private theorem dfsTrace_pushBits {x : List Bool} {T w sw : ℕ} {v : Bool} {o : Option Bool}
    {sv t0 t1 ret : Bool} {op : DetPdaOp} (hop : op ≠ .halt)
    (hw : w < x.length + numGates k State T) (hsw : sw < x.length + numGates k State T)
    (base : List (Option Bool)) :
    DfsTrace tm x T
      (⟨x.length, T, w, v, o, sw, sv, t0, t1, ret, .pushBits, op⟩, base)
      (⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .descend,
          if t1 then .pushTrue else .pushFalse⟩,
        some t1 :: some t0 :: some sv :: wireBits sw ++ base) := by
  obtain ⟨N, hinv, hfin⟩ := dfs_pushBits_gen (tm := tm) (x := x) (T := T) (w := w) (v := v)
    (o := o) (sv := sv) (t0 := t0) (t1 := t1) (ret := ret) sw op hop base
  exact ⟨N, fun i hi => (hinv i hi).toDfsInv hw hsw, hfin⟩

private theorem dfsTrace_popFrame {x : List Bool} {T w w' sw' : ℕ} {v' sv t0 t1 ans : Bool}
    {o' : Option Bool} {sv' t0' t1' : Bool}
    (hw : w < x.length + numGates k State T) (hw' : w' < x.length + numGates k State T)
    (hsw' : sw' < x.length + numGates k State T) (st : List (Option Bool)) :
    DfsTrace tm x T
      (⟨x.length, T, w', v', o', sw', sv', t0', t1', ans, .retMode, .stay⟩,
        some t1 :: some t0 :: some sv :: wireBits w ++ none :: st)
      (⟨x.length, T, w, sv, none, 0, sv, t0, t1, ans, .afterPop, .pop⟩, st) := by
  -- Pop `t1`, `t0`, `sv`, reconstruct `w` from `wireBits w`, and pop the delimiter `none`.
  have h1 : DfsTrace tm x T
      (⟨x.length, T, w', v', o', sw', sv', t0', t1', ans, .retMode, .stay⟩,
        some t1 :: some t0 :: some sv :: wireBits w ++ none :: st)
      (⟨x.length, T, w', v', o', sw', sv', t0', t1, ans, .popTag0, .pop⟩,
        some t0 :: some sv :: wireBits w ++ none :: st) :=
    dfsTrace_step tm ⟨⟨rfl, fun _ => List.cons_ne_nil _ _⟩, rfl, rfl, hw', hsw'⟩
      (by simp [DetPushdownQueryMachine.step, DetPushdownQueryMachine.halted, dfsMachine,
        dfsNext, detPdaApply])
  have h2 : DfsTrace tm x T
      (⟨x.length, T, w', v', o', sw', sv', t0', t1, ans, .popTag0, .pop⟩,
        some t0 :: some sv :: wireBits w ++ none :: st)
      (⟨x.length, T, w', v', o', sw', sv', t0, t1, ans, .popV, .pop⟩,
        some sv :: wireBits w ++ none :: st) :=
    dfsTrace_step tm ⟨⟨rfl, fun _ => List.cons_ne_nil _ _⟩, rfl, rfl, hw', hsw'⟩
      (by simp [DetPushdownQueryMachine.step, DetPushdownQueryMachine.halted, dfsMachine,
        dfsNext, detPdaApply])
  have h3 : DfsTrace tm x T
      (⟨x.length, T, w', v', o', sw', sv', t0, t1, ans, .popV, .pop⟩,
        some sv :: wireBits w ++ none :: st)
      (⟨x.length, T, w', v', o', 0, sv, t0, t1, ans, .popBits, .pop⟩,
        wireBits w ++ none :: st) :=
    dfsTrace_step tm ⟨⟨rfl, fun _ => List.cons_ne_nil _ _⟩, rfl, rfl, hw', hsw'⟩
      (by simp [DetPushdownQueryMachine.step, DetPushdownQueryMachine.halted, dfsMachine,
        dfsNext, detPdaApply])
  have h4 : DfsTrace tm x T
      (⟨x.length, T, w', v', o', 0, sv, t0, t1, ans, .popBits, .pop⟩,
        wireBits w ++ none :: st)
      (⟨x.length, T, w', v', o', w, sv, t0, t1, ans, .popBits, .pop⟩,
        none :: st) := by
    obtain ⟨N, hinv, hfin⟩ := dfs_popBits_gen (tm := tm) (x := x) (T := T) (w := w') (v := v')
      (o := o') (sv := sv) (t0 := t0) (t1 := t1) (ret := ans) w 0 .pop (by decide) (none :: st)
    refine ⟨N, fun i hi => ?_, by simpa using hfin⟩
    have hloop := hinv i hi
    exact hloop.toDfsInv hw' (by simpa using hw)
  have h5 : DfsTrace tm x T
      (⟨x.length, T, w', v', o', w, sv, t0, t1, ans, .popBits, .pop⟩, none :: st)
      (⟨x.length, T, w, sv, none, 0, sv, t0, t1, ans, .afterPop, .pop⟩, st) :=
    dfsTrace_step tm ⟨⟨rfl, fun _ => List.cons_ne_nil _ _⟩, rfl, rfl, hw', hw⟩
      (by simp [DetPushdownQueryMachine.step, DetPushdownQueryMachine.halted, dfsMachine,
        dfsNext, detPdaApply])
  exact dfsTrace_trans tm h1 (dfsTrace_trans tm h2
    (dfsTrace_trans tm h3 (dfsTrace_trans tm h4 h5)))

/-- Base-case transition when descending on an already decided outcome `some r`. -/
private theorem dfsTrace_descend_some {x : List Bool} {T w sw : ℕ} {v r sv t0 t1 ret : Bool}
    {op : DetPdaOp} (hop : op ≠ .halt)
    (hw : w < x.length + numGates k State T) (hsw : sw < x.length + numGates k State T)
    (st : List (Option Bool)) :
    DfsTrace tm x T
      (⟨x.length, T, w, v, some r, sw, sv, t0, t1, ret, .descend, op⟩, st)
      (⟨x.length, T, w, v, some r, sw, sv, t0, t1, r, .retMode, .stay⟩, st) := by
  have hlive : (dfsMachine tm).halted
      ⟨x.length, T, w, v, some r, sw, sv, t0, t1, ret, .descend, op⟩ = false := by
    simp [dfsMachine_halted, hop]
  exact dfsTrace_step tm
    ⟨⟨hlive, fun hp => by simp [dfsMachine_pdaOp, dfsMachine_next, dfsNext] at hp⟩,
      rfl, rfl, hw, hsw⟩
    (by
      rw [DetPushdownQueryMachine.step, hlive]
      simp [dfsMachine_next, dfsMachine_pdaOp, dfsNext, detPdaApply])

/-- Stack-frame calling convention: pushing caller frame `(w, v, t0, t1)`, running a stack-balanced
child DFS evaluation, and popping the caller frame lands in `.afterPop` with stack `st`. -/
private theorem dfsTrace_call_child {x : List Bool} {T w w_c w' sw' : ℕ}
    {v v_c v' t0 t1 ret ans sv' t0' t1' : Bool} {o_c o' : Option Bool}
    (hw : w < x.length + numGates k State T) (hwc : w_c < x.length + numGates k State T)
    (hw' : w' < x.length + numGates k State T) (hsw' : sw' < x.length + numGates k State T)
    (st : List (Option Bool))
    (hchild : DfsTrace tm x T
      (⟨x.length, T, w_c, v_c, o_c, 0, v, t0, t1, ret, .descend,
          if t1 then .pushTrue else .pushFalse⟩,
        some t1 :: some t0 :: some v :: wireBits w ++ none :: st)
      (⟨x.length, T, w', v', o', sw', sv', t0', t1', ans, .retMode, .stay⟩,
        some t1 :: some t0 :: some v :: wireBits w ++ none :: st)) :
    DfsTrace tm x T
      (⟨x.length, T, w_c, v_c, o_c, w, v, t0, t1, ret, .pushBits, .pushDelim⟩, none :: st)
      (⟨x.length, T, w, v, none, 0, v, t0, t1, ans, .afterPop, .pop⟩, st) :=
  dfsTrace_trans tm
    (dfsTrace_pushBits tm (by decide) hwc hw (none :: st))
    (dfsTrace_trans tm hchild (dfsTrace_popFrame tm hw hw' hsw' st))

/-- Core deterministic DFS correctness invariant on the tableau value game:
evaluating any reachable claim `(⟨x.length, T, w, v⟩, o)` with `w < x.length + numGates`
returns to `retMode` with the **exact same stack** `st`, exact Boolean answer `ans ↔ DfsWin`,
never pops an empty stack, and keeps both `w` and `savedW` strictly below `x.length + numGates`. -/
private theorem dfs_eval_correct {x : List Bool} {T : ℕ} :
    ∀ (rk : ℕ) (w : ℕ) (v : Bool) (o : Option Bool)
      (_ : (if o.isSome then 0 else w + 1) ≤ rk)
      (_ : w < x.length + numGates k State T)
      (sw : ℕ) (_ : sw < x.length + numGates k State T)
      (sv t0 t1 ret : Bool) (op : DetPdaOp) (_ : op ≠ .halt)
      (st : List (Option Bool)),
      ∃ (ans : Bool) (w' : ℕ) (v' : Bool) (o' : Option Bool)
        (sw' : ℕ) (sv' t0' t1' : Bool),
        w' < x.length + numGates k State T ∧
        sw' < x.length + numGates k State T ∧
        DfsTrace tm x T
          (⟨x.length, T, w, v, o, sw, sv, t0, t1, ret, .descend, op⟩, st)
          (⟨x.length, T, w', v', o', sw', sv', t0', t1', ans, .retMode, .stay⟩, st) ∧
        (ans = true ↔ DfsWin tm x T w v o) := by
  intro rk
  induction rk with
  | zero =>
    intro w v o hrk hw sw hsw sv t0 t1 ret op hop st
    cases o with
    | none => simp at hrk
    | some r => exact ⟨r, w, v, some r, sw, sv, t0, t1, hw, hsw,
        dfsTrace_descend_some tm hop hw hsw st, Iff.rfl⟩
  | succ m ih =>
    intro w v o hrk hw sw hsw sv t0 t1 ret op hop st
    cases o with
    | some r => exact ⟨r, w, v, some r, sw, sv, t0, t1, hw, hsw,
        dfsTrace_descend_some tm hop hw hsw st, Iff.rfl⟩
    | none =>
      have hlive : (dfsMachine tm).halted
          ⟨x.length, T, w, v, none, sw, sv, t0, t1, ret, .descend, op⟩ = false := by
        simp [dfsMachine_halted, hop]
      have hwm : w ≤ m := by
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrk
        omega
      -- Evaluate child `false`: push caller frame, recurse, and restore caller frame.
      obtain ⟨w0, v0, o0, hw0, hnxt0, hdec0, hwin0⟩ :=
        dfsLocalNext_spec (tm := tm) (x := x) (T := T) (v := v) hw false
      have hrk0 : (if o0.isSome then 0 else w0 + 1) ≤ m := by
        cases o0 with
        | some _ => simp
        | none =>
          have hlt := hdec0 rfl
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          omega
      have htr_d0 : DfsTrace tm x T
          (⟨x.length, T, w, v, none, sw, sv, t0, t1, ret, .descend, op⟩, st)
          (⟨x.length, T, w0, v0, o0, w, v, false, false, ret, .pushBits, .pushDelim⟩, none :: st) :=
        dfsTrace_step tm
          ⟨⟨hlive, fun hp => by simp [dfsMachine_pdaOp, dfsMachine_next, dfsNext] at hp⟩,
            rfl, rfl, hw, hsw⟩
          (by
            rw [DetPushdownQueryMachine.step, hlive]
            simp [dfsMachine_next, dfsMachine_query, dfsMachine_pdaOp, dfsQuery, dfsNext,
              hnxt0, detPdaApply])
      obtain ⟨ans0, w0', v0', o0', sw0', sv0', t00', t10', hw0', hsw0', htr_c0, hans0⟩ :=
        ih w0 v0 o0 hrk0 hw0 0 (Nat.zero_lt_of_lt hw) v false false ret .pushFalse (by decide)
          (some false :: some false :: some v :: wireBits w ++ none :: st)
      have htr_0 := dfsTrace_trans tm htr_d0 (dfsTrace_call_child tm hw hw0 hw0' hsw0' st htr_c0)
      -- Evaluate child `true`: save `ans0` in `tag0`, push frame with `tag1 = true`, and restore.
      obtain ⟨w1, v1, o1, hw1, hnxt1, hdec1, hwin1⟩ :=
        dfsLocalNext_spec (tm := tm) (x := x) (T := T) (v := v) hw true
      have hrk1 : (if o1.isSome then 0 else w1 + 1) ≤ m := by
        cases o1 with
        | some _ => simp
        | none =>
          have hlt := hdec1 rfl
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          omega
      have htr_d1 : DfsTrace tm x T
          (⟨x.length, T, w, v, none, 0, v, false, false, ans0, .afterPop, .pop⟩, st)
          (⟨x.length, T, w1, v1, o1, w, v, ans0, true, ans0, .pushBits, .pushDelim⟩, none :: st) :=
        dfsTrace_step tm
          ⟨⟨rfl, fun hp => by simp [dfsMachine_pdaOp, dfsMachine_next, dfsNext] at hp⟩,
            rfl, rfl, hw, Nat.zero_lt_of_lt hw⟩
          (by simp [DetPushdownQueryMachine.step, dfsMachine_halted, dfsMachine_next,
            dfsMachine_query, dfsMachine_pdaOp, dfsQuery, dfsNext, hnxt1, detPdaApply])
      obtain ⟨ans1, w1', v1', o1', sw1', sv1', t01', t11', hw1', hsw1', htr_c1, hans1⟩ :=
        ih w1 v1 o1 hrk1 hw1 0 (Nat.zero_lt_of_lt hw) v ans0 true ans0 .pushTrue (by decide)
          (some true :: some ans0 :: some v :: wireBits w ++ none :: st)
      have htr_1 := dfsTrace_trans tm htr_d1 (dfsTrace_call_child tm hw hw1 hw1' hsw1' st htr_c1)
      -- Combine `ans0` and `ans1` according to the alternating player at `(w, v)`.
      set u := (localMachine tm ⟨0, 0, 0, false⟩).universal (⟨x.length, T, w, v⟩, none)
      set ans := if u then (ans0 && ans1) else (ans0 || ans1)
      have htr_comb : DfsTrace tm x T
          (⟨x.length, T, w, v, none, 0, v, ans0, true, ans1, .afterPop, .pop⟩, st)
          (⟨x.length, T, w, v, none, 0, v, ans0, true, ans, .retMode, .stay⟩, st) :=
        dfsTrace_step tm
          ⟨⟨rfl, fun hp => by simp [dfsMachine, dfsNext] at hp⟩,
            rfl, rfl, hw, Nat.zero_lt_of_lt hw⟩
          (by simp [DetPushdownQueryMachine.step, DetPushdownQueryMachine.halted, dfsMachine,
            dfsNext, detPdaApply, u, ans])
      refine ⟨ans, w, v, none, 0, v, ans0, true, hw, Nat.zero_lt_of_lt hw,
        dfsTrace_trans tm htr_0 (dfsTrace_trans tm htr_1 htr_comb), ?_⟩
      cases ho : Claim.outcome tm ⟨x, T, w, v⟩ with
      | some r =>
        rw [ho] at hwin0 hwin1
        simp only [DfsWin, wins_position_terminal ho, ans]
        cases u <;> simp [hans0, hans1, hwin0, hwin1]
      | none =>
        rw [ho] at hwin0 hwin1
        have hu : u = Claim.player tm ⟨x, T, w, v⟩ := by
          simpa only [Claim.toLocal_mk] using
            localMachine_universal_toLocal (tm := tm) ⟨0, 0, 0, false⟩ ⟨x, T, w, v⟩ none
        simp only [DfsWin, wins_position_nonterminal ho, ← hu, Bool.forall_bool, Bool.exists_bool,
          ans]
        cases u <;> simp [hans0, hans1, hwin0, hwin1]

/-! ### 4. Logspace computability of `dfsMachine` components -/

private theorem dfsQuery_inSpace :
    ComputableInSpaceWithOutput (dfsMachine tm).query encDfsState encNat
      fun st => (encDfsState st).length := by
  refine (ComputableInSpaceWithOutput.finite_cases (input := encDfsState)
    (tag := fun st : DfsState => st.mode) (by space)
    (branch := fun m st => dfsQuery { st with mode := m }) fun m => ?_).of_enc_eq fun _ => rfl
  cases m <;> dsimp only [dfsQuery] <;> space

private theorem dfsOp_inSpace :
    ComputableInSpaceWithOutput (dfsMachine tm).pdaOp encDfsState (encFinite DetPdaOp)
      fun st => (encDfsState st).length :=
  (encDfsState_op_budget (budget_id (enc := encDfsState) (.refl _))).of_enc_eq fun _ => rfl

private theorem dfsAccept_inSpace :
    ComputableInSpaceWithOutput (dfsMachine tm).accept encDfsState encBool
      fun st => (encDfsState st).length :=
  encDfsState_ret_budget (budget_id (enc := encDfsState) (.refl _))

omit [DecidableEq State] in
private theorem dfsStart_inSpace {α : Type} (enc : α ↪ List Bool) (D : ℕ) :
    ComputableInSpaceWithOutput (fun a => dfsStart (k := k) (State := State) D (enc a).length)
      enc encDfsState (fun a => Nat.log2 (enc a).length + 1) := by
  have hn := inputLength_inSpace enc
  have hT : ComputableInSpaceWithOutput (fun a => dfsHorizon D (enc a).length) enc encNat
      (fun a => Nat.log2 (enc a).length + 1) := by space [dfsHorizon]
  have := outWire_inSpace (k := k) (State := State) hT hn
  space [dfsStart, dfsHorizon]

private theorem dfsNext_inSpace (top : Option (Option Bool)) :
    ComputableInSpaceWithOutput
      (fun p : DfsState × Option Bool => (dfsMachine tm).next (p.1, p.2, top))
      (encProd encDfsState (encSilentOption encBool)) encDfsState
      fun p => (encProd encDfsState (encSilentOption encBool) p).length := by
  let E := encProd encDfsState (encSilentOption encBool)
  have := budget_comp_linear (localNext_inSpace (tm := tm) (lc₀ := ⟨0, 0, 0, false⟩))
    (by space : ComputableInSpaceWithOutput (fun p : DfsState × Option Bool =>
      ((⟨p.1.n, p.1.T, p.1.w, p.1.v⟩, none), p.2, false))
      E (encProd encLocalState (encProd (encSilentOption encBool) encBool)) fun p => (E p).length)
  have := budget_comp_linear (localNext_inSpace (tm := tm) (lc₀ := ⟨0, 0, 0, false⟩))
    (by space : ComputableInSpaceWithOutput (fun p : DfsState × Option Bool =>
      ((⟨p.1.n, p.1.T, p.1.w, p.1.v⟩, none), p.2, true))
      E (encProd encLocalState (encProd (encSilentOption encBool) encBool)) fun p => (E p).length)
  have := budget_comp_linear (localUniversal_inSpace (tm := tm) (lc₀ := ⟨0, 0, 0, false⟩))
    (by space : ComputableInSpaceWithOutput (fun p : DfsState × Option Bool =>
      (⟨p.1.n, p.1.T, p.1.w, p.1.v⟩, none)) E encLocalState fun p => (E p).length)
  refine (ComputableInSpaceWithOutput.finite_cases (input := E)
    (tag := fun p : DfsState × Option Bool => p.1.mode) (by space)
    (branch := fun m p => dfsNext tm ({ p.1 with mode := m }, p.2, top))
    fun m => ?_).of_enc_eq fun _ => rfl
  cases m with
  | descend =>
    dsimp only [dfsNext]
    refine (by space : ComputableInSpaceWithOutput (fun p : DfsState × Option Bool =>
      if p.1.o.isSome then { p.1 with ret := p.1.o.getD false, mode := .retMode, op := .stay }
      else
        let nxt := (localMachine tm ⟨0, 0, 0, false⟩).next
          ((⟨p.1.n, p.1.T, p.1.w, p.1.v⟩, none), p.2, false)
        { p.1 with
          w := nxt.1.wire, v := nxt.1.value, o := nxt.2, savedW := p.1.w, savedV := p.1.v,
          tag0 := false, tag1 := false, mode := .pushBits, op := .pushDelim })
      E encDfsState fun p => (E p).length).of_enc_eq fun ⟨st, _⟩ => by cases ho : st.o <;> simp [ho]
  | retMode | popTag0 | popV | popBits =>
    rcases top with _ | _ | b <;> dsimp only [dfsNext] <;> space
  | pushBits | pushTag0 | pushTag1 | afterPop =>
    dsimp only [dfsNext]
    space

end TableauDFS

/-! ### 5. Halting tableau run, state size bound, and `P ⊆ DetAuxPDASpace(log₂ n)` -/

/-- Complete halting DFS run deciding the `dfsHorizon D x.length`-step tableau of `tm` on `x`. -/
private theorem dfsRun_decides_tableau {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) {D : ℕ} (hD : D ≠ 0) (x : List Bool) :
    ∃ (N : ℕ) (sf : DfsState) (stf : List (Option Bool)),
      (dfsMachine tm).run x N (dfsStart (k := k) (State := State) D x.length) [] = (sf, stf) ∧
      (∀ i < N, DfsInv tm x (dfsHorizon D x.length)
        ((dfsMachine tm).run x i (dfsStart (k := k) (State := State) D x.length) [])) ∧
      (dfsMachine tm).halted sf = true ∧
      sf.n = x.length ∧ sf.T = dfsHorizon D x.length ∧
      sf.w < x.length + numGates k State (dfsHorizon D x.length) ∧
      sf.savedW < x.length + numGates k State (dfsHorizon D x.length) ∧
      (OutView.ofList (tm.runFrom (tm.initCfg x) (dfsHorizon D x.length)).output = .one true ↔
        (dfsMachine tm).accept sf = true) := by
  set T := dfsHorizon D x.length
  have hout_lt : outWire k State x.length T < x.length + numGates k State T := outWire_lt _ _
  obtain ⟨ans, w', v', o', sw', sv', t0', t1', hw', hsw', htr, hans⟩ :=
    dfs_eval_correct tm (outWire k State x.length T + 1) (outWire k State x.length T) true none
      (by simp) hout_lt 0 (Nat.zero_lt_of_lt hout_lt) false false false false .stay (by decide) []
  have htr_halt : DfsTrace tm x T
      (⟨x.length, T, w', v', o', sw', sv', t0', t1', ans, .retMode, .stay⟩, [])
      (⟨x.length, T, w', v', o', sw', sv', t0', t1', ans, .retMode, .halt⟩, []) :=
    dfsTrace_step tm
      ⟨⟨rfl, fun hp => by simp [dfsMachine, dfsNext] at hp⟩, rfl, rfl, hw', hsw'⟩
      (by simp [DetPushdownQueryMachine.step, DetPushdownQueryMachine.halted, dfsMachine,
        dfsNext, detPdaApply])
  obtain ⟨N, hinv, hfin⟩ := dfsTrace_trans tm htr htr_halt
  refine ⟨N, ⟨x.length, T, w', v', o', sw', sv', t0', t1', ans, .retMode, .halt⟩, [],
    hfin, hinv, rfl, rfl, rfl, hw', hsw', ?_⟩
  change OutView.ofList (tm.runFrom (tm.initCfg x) T).output = .one true ↔ ans = true
  rw [hans]
  have h2T : x.length < 2 * T := by
    have hleT : x.length + 2 ≤ T := Nat.le_self_pow hD (x.length + 2)
    omega
  exact (wins_position_outWire_iff (encLocal x) h2T).symm

/-- Logarithmic bit-length bound for any `DfsState` reachable during `dfsMachine tm`'s run. -/
private theorem exists_encDfsState_length_le {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) {D : ℕ} (hD : D ≠ 0) :
    ∃ C, ∀ (x : List Bool) (s : DfsState) (st : List (Option Bool)),
      (dfsMachine tm).Reachable x (dfsStart (k := k) (State := State) D x.length) s st →
        (encDfsState s).length ≤ C * (Nat.log2 x.length + 1) := by
  obtain ⟨cL, hcL⟩ := exists_length_le_of_replay_localMachine (tm := tm)
  have hwire_sz (x : List Bool) (T w : ℕ) (hw : w < x.length + numGates k State T) :
      Nat.size w ≤ 8 * Nat.size x.length + 12 * Nat.size T + cL := by
    have h1 := hcL ⟨0, 0, 0, true⟩ x T w true [] hw
    rw [NondeterministicQueryMachine.replay_nil] at h1
    have hlen_w : (encNat w).length = Nat.size w := by simp [encNat_apply, Nat.size_eq_bits_len]
    have hle_w : (encNat w).length ≤ (encLocalState (⟨x.length, T, w, true⟩, none)).length := by
      enc_len [encLocalClaim_apply, encSilentOption_none, encBool_apply, List.length_singleton]
    omega
  let cMode := Finset.univ.sup fun m : DfsMode => (encFinite DfsMode m).length
  let cOp := Finset.univ.sup fun o : DetPdaOp => (encFinite DetPdaOp o).length
  refine ⟨200 * (D + cL + cMode + cOp + 8), fun x s st ⟨n, hn⟩ => ?_⟩
  obtain ⟨N, sf, stf, hrunN, hinv, hhalt, hfn, hfT, hfw, hfsw, -⟩ := dfsRun_decides_tableau tm hD x
  -- Extract field bounds whether step `n` occurs before or after halting at step `N`.
  have hbounds : s.n = x.length ∧ s.T = dfsHorizon D x.length ∧
      s.w < x.length + numGates k State (dfsHorizon D x.length) ∧
      s.savedW < x.length + numGates k State (dfsHorizon D x.length) := by
    by_cases hlt : n < N
    · have h := hinv n hlt
      rw [hn] at h
      exact ⟨h.n_eq, h.T_eq, h.w_lt, h.savedW_lt⟩
    · obtain ⟨d, rfl⟩ : ∃ d, n = N + d := ⟨n - N, by omega⟩
      rw [DetPushdownQueryMachine.run_add, hrunN, dfsRun_of_halted tm hhalt d] at hn
      obtain ⟨rfl, -⟩ := Prod.mk.inj hn
      exact ⟨hfn, hfT, hfw, hfsw⟩
  obtain ⟨hsn, hsT, hsw_lt, hssw_lt⟩ := hbounds
  -- Bound the encoded bit length of every `DfsState` field in terms of `L = Nat.log2 x.length + 1`.
  set L := Nat.log2 x.length + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hT_sz : Nat.size (dfsHorizon D x.length) ≤ 3 * D * L := by
    have hbase : Nat.size (x.length + 2) ≤ L + 1 := Nat.size_le.mpr (by
      have hlt : x.length < 2 ^ L := Nat.lt_log2_self
      have h2 : 2 ≤ 2 ^ L := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2) hL
      rw [pow_succ]
      omega)
    have hpow := Nat.size_pow_le (x.length + 2) D
    have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD
    nlinarith
  have hsz_n : (encNat s.n).length ≤ L := by
    rw [hsn, encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    exact Nat.lt_log2_self
  have hsz_T : (encNat s.T).length ≤ 3 * D * L := by
    rw [hsT, encNat_apply, Nat.size_eq_bits_len]
    exact hT_sz
  have hx_sz : Nat.size x.length ≤ L := Nat.size_le.mpr Nat.lt_log2_self
  have hcL_L : cL ≤ cL * L := Nat.le_mul_of_pos_right cL hL
  have hcoeff : (8 + 36 * D + cL) * L = 8 * L + 12 * (3 * D * L) + cL * L := by ring
  have hsz_w : (encNat s.w).length ≤ (8 + 36 * D + cL) * L := by
    rw [encNat_apply, Nat.size_eq_bits_len, hcoeff]
    linarith only [hwire_sz x _ s.w hsw_lt, hx_sz, hT_sz, hcL_L]
  have hsz_sw : (encNat s.savedW).length ≤ (8 + 36 * D + cL) * L := by
    rw [encNat_apply, Nat.size_eq_bits_len, hcoeff]
    linarith only [hwire_sz x _ s.savedW hssw_lt, hx_sz, hT_sz, hcL_L]
  have ho_len : (encSilentOption encBool s.o).length ≤ 2 := by
    cases s.o <;> simp [encSilentOption_none, encSilentOption_some, encBool_apply]
  have hmode_len : (encFinite DfsMode s.mode).length ≤ cMode :=
    Finset.le_sup (f := fun m : DfsMode => (encFinite DfsMode m).length) (Finset.mem_univ s.mode)
  have hop_len : (encFinite DetPdaOp s.op).length ≤ cOp :=
    Finset.le_sup (f := fun o : DetPdaOp => (encFinite DetPdaOp o).length) (Finset.mem_univ s.op)
  have hlin : 2 * L + 2 * (3 * D * L) + 4 * ((8 + 36 * D + cL) * L) +
      2 * cMode + 2 * cOp + 32 ≤ 200 * (D + cL + cMode + cOp + 8) * L := by
    have hcM : cMode ≤ cMode * L := Nat.le_mul_of_pos_right _ hL
    have hcO : cOp ≤ cOp * L := Nat.le_mul_of_pos_right _ hL
    have h32 : 32 ≤ 32 * L := Nat.le_mul_of_pos_right _ hL
    have heq : 2 * L + 2 * (3 * D * L) + 4 * ((8 + 36 * D + cL) * L) +
        2 * (cMode * L) + 2 * (cOp * L) + 32 * L =
        (150 * D + 4 * cL + 2 * cMode + 2 * cOp + 66) * L := by ring
    have hconst : 150 * D + 4 * cL + 2 * cMode + 2 * cOp + 66 ≤
        200 * (D + cL + cMode + cOp + 8) := by omega
    have hmul := Nat.mul_le_mul_right L hconst
    omega
  enc_len [encDfsState_apply, encBool_apply, List.length_singleton]

variable {α : Type} {enc : α ↪ List Bool}

/-- **`AuxPDASpace(log₂ n) ⊆ P`** [Cook1971]: unbounded-time logarithmic-space auxiliary pushdown
automata accept only languages in deterministic polynomial time. -/
private theorem AuxPDASpace_log_subset_P : AuxPDASpace enc Nat.log2 ⊆ P enc := by
  rintro A ⟨k, StackSym, State, hst, hfin, M, c₁, c₂, hrec, -⟩
  have hrec' : M.RecognizesInSpace enc A fun a => (c₁ + c₂) * (Nat.log2 (enc a).length + 1) :=
    fun a => ⟨(hrec a).1.mono (by nlinarith), (hrec a).2⟩
  exact AL_subset_P (mem_AL_of_auxPDA_recognizesInSpace hrec')

/-- **`P ⊆ DetAuxPDASpace(log₂ n)`** [Cook1971]: every polynomial-time language is decided by a
halting deterministic auxiliary pushdown automaton in `O(log n)` work space. -/
private theorem P_subset_DetAuxPDASpace_log : P enc ⊆ DetAuxPDASpace enc Nat.log2 := by
  intro A hA
  obtain ⟨e, c₁, c₂, k, State, hfin, tm, htm⟩ := mem_P_iff_exists_mem_DTIME.mp hA
  classical
  let := Fintype.ofFinite State
  set D := e + (c₁ + c₂) + 1
  have hD : D ≠ 0 := by omega
  have hle (n : ℕ) : c₁ * n ^ e + c₂ ≤ dfsHorizon D n := by
    have hne : n ^ e ≤ (n + 2) ^ e := Nat.pow_le_pow_left (by omega) e
    have hpos : 1 ≤ (n + 2) ^ e := Nat.one_le_pow _ _ (by omega)
    have hpow : c₁ + c₂ ≤ (n + 2) ^ (c₁ + c₂) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
    calc c₁ * n ^ e + c₂ ≤ (c₁ + c₂) * (n + 2) ^ e := by nlinarith
      _ ≤ (n + 2) ^ (c₁ + c₂) * (n + 2) ^ e := Nat.mul_le_mul_right _ hpow
      _ = (n + 2) ^ (e + (c₁ + c₂)) := by rw [← pow_add, add_comm (c₁ + c₂) e]
      _ ≤ (n + 2) ^ D := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨C₀, hC₀⟩ := exists_encDfsState_length_le tm hD
  obtain ⟨k', StackSym', State', hst', hfin', P, C, hdet, hdec⟩ :=
    exists_detAuxPDA_decidesInSpace (dfsMachine tm)
      (dfsQuery_inSpace tm) (dfsNext_inSpace tm) (dfsOp_inSpace tm) (dfsAccept_inSpace tm)
      (fun a => dfsStart (k := k) (State := State) D (enc a).length)
      (fun a => Nat.log2 (enc a).length + 1) (fun _ => le_rfl)
      (dfsStart_inSpace (k := k) (State := State) enc D) (fun _ => rfl)
      ⟨C₀, fun a s st hr => hC₀ (enc a) s st hr⟩
      (fun a => by
        obtain ⟨N, sf, stf, hrunN, hinv, hhalt, -, -, -, -, hacc⟩ :=
          dfsRun_decides_tableau tm hD (enc a)
        refine ⟨N, fun i hi => (hinv i hi).validStep, ?_, ?_⟩
        · rw [hrunN]
          exact hhalt
        · rw [hrunN]
          obtain ⟨-, hout⟩ := (htm a).runFrom_of_le (hle (enc a).length)
          have hA_iff : a ∈ A ↔
              OutView.ofList
                (tm.runFrom (tm.initCfg (enc a)) (dfsHorizon D (enc a).length)).output =
                .one true := by
            rw [hout]
            by_cases h : a ∈ A <;> simp [h, indicator, OutView.ofList]
          exact hA_iff.trans hacc)
  refine ⟨k', StackSym', State', hst', hfin', P, C, C, hdet, fun a => ?_, hdec.2⟩
  have hmul : C * (Nat.log2 (enc a).length + 1) ≤ C * Nat.log2 (enc a).length + C := by
    rw [Nat.mul_add, Nat.mul_one]
  exact ⟨(hdec.1 a).1.mono hmul, (hdec.1 a).2⟩

/-! ### 6. Cook's theorem (1971) headlines -/

/-- **Cook's theorem (1971), deterministic form:**
`DetAuxPDASpace(log₂ n) = P` [Cook1971]. -/
theorem DetAuxPDASpace_log_eq_P : DetAuxPDASpace enc Nat.log2 = P enc :=
  Set.Subset.antisymm ((DetAuxPDASpace_subset_AuxPDASpace Nat.log2).trans AuxPDASpace_log_subset_P)
    P_subset_DetAuxPDASpace_log

/-- **Cook's theorem (1971), nondeterministic form:**
`AuxPDASpace(log₂ n) = P` [Cook1971]. -/
theorem AuxPDASpace_log_eq_P : AuxPDASpace enc Nat.log2 = P enc :=
  Set.Subset.antisymm AuxPDASpace_log_subset_P
    (P_subset_DetAuxPDASpace_log.trans (DetAuxPDASpace_subset_AuxPDASpace Nat.log2))

/-- **Cook's theorem (1971), determinization of logspace auxiliary pushdown automata:**
`DetAuxPDASpace(log₂ n) = AuxPDASpace(log₂ n)` [Cook1971]. -/
theorem DetAuxPDASpace_log_eq_AuxPDASpace_log :
    DetAuxPDASpace enc Nat.log2 = AuxPDASpace enc Nat.log2 :=
  DetAuxPDASpace_log_eq_P.trans AuxPDASpace_log_eq_P.symm

/-- **`LogCFL ⊆ P`**, as a corollary of Cook's theorem (`AuxPDASpace(log₂ n) = P`) [Cook1971]:
every language decided by a logarithmic-space, polynomial-time auxiliary pushdown automaton lies in
deterministic polynomial time, over any injective binary encoding. -/
theorem LogCFL_subset_P : LogCFL enc ⊆ P enc :=
  LogCFL_subset_AuxPDASpace_log.trans AuxPDASpace_log_eq_P.subset

end Cslib.Complexity
