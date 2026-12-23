/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Computability.WordRAM.NondetTuring.Prefilter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Tactic.PolyTime

/-!
# Domain records, trace checking, memory events, and verifier definitions

Defines the query and trace records (`AdditiveExecQuery`, `AdditiveExecListQuery`, `TraceSnap`,
`MemEvent`), polynomial-time decoders and per-instruction transition/event checkers (`checkInstr`,
`stepMemEvents`, `checkTraceAndHalt`), memory-event streams and radix-sort keys (`memBlockEvents`,
`traceMemEvents`, `memEventKey`, `sortMemEvents`, `checkMemSorted`), and the unified additive
Word-RAM trace verifier (`verifyAdditiveCore`, `verifyAdditiveExec`, `verifyAdditiveExecList`).

## Main definitions

* `Cslib.WordRAM.AdditiveExecQuery`, `Cslib.WordRAM.AdditiveExecListQuery`: word-output and
  list-output verification query records and their `enc_structure` encodings.
* `Cslib.WordRAM.MemEvent`, `Cslib.WordRAM.memEventKey`, `Cslib.WordRAM.sortMemEvents`:
  memory access events and stable LSB radix sort on `(addr, time)`.
* `Cslib.WordRAM.additiveTraceSnapBound`, `Cslib.WordRAM.additiveCertLen`: snapshot and total
  certificate bit-length bounds.
* `Cslib.WordRAM.verifyAdditiveExec`, `Cslib.WordRAM.verifyAdditiveExecList`: total deterministic
  trace-sort verifiers for `WordRAM.Executes` and `WordRAM.ExecutesList` over `Basis.additive`.
-/

namespace Cslib.WordRAM

open Turing
open Turing.MultiTapeTM (encBits encBool encNat encProd encList encOption encFinFn
  encFinFn_apply length_encFinFn_le undelimit dropDelimited frames ofBits evalBits radixSortLSB
  ComputableInDegree length_encProd length_encNat_eq_size length_encNat_ofBits_le
  length_encNat_le_of_lt_two_pow length_undelimit_le length_dropDelimited_le
  undelimit_delimit_append dropDelimited_delimit_append frames_encList frames_of_ne_nil
  computableInPolyTime_frames evalBits_append evalBits_bits padBits length_padBits
  evalBits_padBits_bits encProd_apply)

/-! ### 1. Fixed-width register-vector polynomial-time helpers -/

section Helpers

private abbrev TMPoly {α β : Type*} (f : α → β) (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    Prop := MultiTapeTM.ComputableInPolyTime f encA encB

private theorem finVec_update_polyTime {α : Type} {encIn : α ↪ List Bool} {r : ℕ}
    {vals : α → Fin r → ℕ} {val : α → ℕ} (hvals : TMPoly vals encIn (encFinFn r encNat))
    (hval : TMPoly val encIn encNat) (d : Fin r) :
    TMPoly (fun a => Function.update (vals a) d (val a)) encIn (encFinFn r encNat) :=
  MultiTapeTM.ComputableInPolyTime.finFn fun j =>
    if hjd : j = d then hjd ▸ hval.of_enc_eq fun _ => by simp
    else ((MultiTapeTM.ComputableInPolyTime.finFn_apply encNat j).comp hvals).of_enc_eq fun _ => by
      simp [Function.update_of_ne hjd]

private theorem length_getD_frames_le (w : List Bool) (i : ℕ) :
    ((frames w).getD i []).length ≤ w.length := by
  induction hn : w.length using Nat.strong_induction_on generalizing w i with
  | ind n ih =>
    subst hn
    by_cases hne : w = []
    · subst hne; simp
    · rw [frames_of_ne_nil hne]
      cases i with
      | zero => exact length_undelimit_le w
      | succ i =>
        exact (ih (dropDelimited w).length
          (Turing.MultiTapeTM.length_dropDelimited_lt hne) _ i rfl).trans
          (length_dropDelimited_le w)

end Helpers

/-! ### 2. Domain structures and `enc_structure` declarations -/

/-- Query record for verifying a word-output (`WordRAM.Executes`) execution of a fixed additive
word-RAM program: word width `w`, input word list `input`, claimed output word `outVal`, and
instruction budget `stepBound`. -/
public structure AdditiveExecQuery where
  /-- Word width `w` (machine words are below `2 ^ w`). -/
  w : ℕ
  /-- Initial input words (`mem[0] = input.length`, `mem[j + 1] = input[j]`). -/
  input : List ℕ
  /-- Claimed halting output word. -/
  outVal : ℕ
  /-- Instruction count upper bound (including the final `halt`). -/
  stepBound : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `AdditiveExecQuery`: binary width, framed binary input list, binary
output word, and binary step budget. -/
public enc_structure encAdditiveExecQuery : AdditiveExecQuery where
  w : encNat, input : (encList encNat), outVal : encNat, stepBound : encNat

/-- Query record for verifying a list-output (`WordRAM.ExecutesList`) execution of a fixed additive
word-RAM program: word width `w`, input word list `input`, claimed output word list `outList`, and
instruction budget `stepBound`. -/
public structure AdditiveExecListQuery where
  /-- Word width `w` (machine words and output array addresses lie below `2 ^ w`). -/
  w : ℕ
  /-- Initial input words. -/
  input : List ℕ
  /-- Claimed halting output list `outputList mem v`. -/
  outList : List ℕ
  /-- Instruction count upper bound (including the final `halt`). -/
  stepBound : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `AdditiveExecListQuery`: binary width, framed binary input list,
framed binary output list, and binary step budget. -/
public enc_structure encAdditiveExecListQuery : AdditiveExecListQuery where
  w : encNat, input : (encList encNat), outList : (encList encNat), stepBound : encNat

/-- Paired encoding of an `AdditiveExecQuery` with a raw bitstring certificate `List Bool`. -/
public abbrev encAdditiveExecQueryCert : (AdditiveExecQuery × List Bool) ↪ List Bool :=
  encProd encAdditiveExecQuery encBits

/-- Paired encoding of an `AdditiveExecListQuery` with a raw bitstring certificate `List Bool`. -/
public abbrev encAdditiveExecListQueryCert : (AdditiveExecListQuery × List Bool) ↪ List Bool :=
  encProd encAdditiveExecListQuery encBits

/-- Register-and-PC snapshot of a word-RAM execution state (omitting memory). -/
public structure TraceSnap (r : ℕ) where
  /-- Control label `pc`. -/
  pc : ℕ
  /-- Register file values. -/
  regs : Fin r → ℕ

/-- Framed tuple encoding of `TraceSnap r`. -/
public enc_structure encTraceSnap (r : ℕ) : TraceSnap r where
  pc : encNat, regs : (encFinFn r encNat)

/-- A single memory access event at address `addr` and timestamp `time`. -/
public structure MemEvent where
  /-- Accessed memory address. -/
  addr : ℕ
  /-- Chronological timestamp of the access. -/
  time : ℕ
  /-- `true` for a write event, `false` for a read event. -/
  isWrite : Bool
  /-- Value written or read. -/
  val : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `MemEvent`. -/
public enc_structure encMemEvent : MemEvent where
  addr : encNat, time : encNat, isWrite : encBool, val : encNat

/-- Bit-length upper bound on a single encoded `TraceSnap r` with `pc ≤ pLen` and `w`-bit words. -/
@[expose] public def additiveTraceSnapBound (pLen r w : ℕ) : ℕ :=
  2 * Nat.size pLen + r * (2 * w + 1) + 4

/-- Exact padded bit-length bound for a valid trace certificate of at most `stepBound` snapshots
at word width `w` for a program of length `pLen` with `r` registers. -/
@[expose] public def additiveCertLen (pLen r w stepBound : ℕ) : ℕ :=
  2 * stepBound * (2 * additiveTraceSnapBound pLen r w + 1) + 1

/-- Binary polynomial-time computability of `additiveCertLen pLen r` in `(w, stepBound)`. -/
public theorem additiveCertLen_polyTime (pLen r : ℕ) :
    MultiTapeTM.ComputableInPolyTime (fun q : ℕ × ℕ => additiveCertLen pLen r q.1 q.2)
      (encProd encNat encNat) encNat := by
  open MultiTapeTM.ComputableInPolyTime in
  unfold additiveCertLen additiveTraceSnapBound
  have hsnap := binary_add' (binary_add' (const (2 * Nat.size pLen))
    (binary_mul' (const r) (binary_add' (binary_mul' (const 2) (fst encNat encNat)) (const 1))))
    (const 4)
  exact binary_add' (binary_mul' (binary_mul' (const 2) (snd encNat encNat))
    (binary_add' (binary_mul' (const 2) hsnap) (const 1))) (const 1)

/-- Encoded bit-length bound on a valid `TraceSnap r`. -/
public theorem length_encTraceSnap_le {pLen r w : ℕ} (snap : TraceSnap r)
    (hpc : snap.pc ≤ pLen) (hregs : ∀ i, snap.regs i < 2 ^ w) :
    (encTraceSnap r snap).length ≤ additiveTraceSnapBound pLen r w := by
  have hpc_len : (encNat snap.pc).length ≤ Nat.size pLen := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_size hpc
  have hregs_len : (encFinFn r encNat snap.regs).length ≤ r * (2 * w + 1) :=
    length_encFinFn_le r encNat snap.regs fun i => length_encNat_le_of_lt_two_pow (hregs i)
  rw [encTraceSnap_apply, encTraceSnapFields, length_encProd]
  dsimp only [additiveTraceSnapBound]
  omega

/-! ### 3. Snapshot decoding, additive transitions, and trace validation -/

section TraceSteps

/-- Total polynomial-time decoder for a single `TraceSnap r`. -/
@[expose] public def decodeTraceSnap (r : ℕ) (bs : List Bool) : TraceSnap r :=
  ⟨ofBits (undelimit bs), fun i => ofBits ((frames (dropDelimited bs)).getD i.val [])⟩

/-- Decoding an encoded `TraceSnap r` recovers it exactly. -/
public theorem decodeTraceSnap_encTraceSnap (r : ℕ) (snap : TraceSnap r) :
    decodeTraceSnap r (encTraceSnap r snap) = snap := by
  rcases snap with ⟨pc, regs⟩
  unfold decodeTraceSnap
  rw [encTraceSnap_apply, encTraceSnapFields, encProd_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, encFinFn_apply, frames_encList]
  have hpc : ofBits (encNat pc) = pc := Nat.foldr_bit_bits pc
  congr 1
  funext i
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn]
  simp only [i.isLt, ↓reduceDIte, Option.map_some, Option.getD_some]
  exact Nat.foldr_bit_bits (regs i)

/-- Re-encoding a decoded `TraceSnap r` is linear in the raw frame length. -/
public theorem length_encTraceSnap_decode_le (r : ℕ) (bs : List Bool) :
    (encTraceSnap r (decodeTraceSnap r bs)).length ≤ (2 * r + 2) * bs.length + r + 1 := by
  rw [encTraceSnap_apply, encTraceSnapFields, length_encProd]
  have hpc : (encNat (ofBits (undelimit bs))).length ≤ bs.length :=
    (length_encNat_ofBits_le _).trans (length_undelimit_le bs)
  have hregs : (encFinFn r encNat (decodeTraceSnap r bs).regs).length ≤ r * (2 * bs.length + 1) :=
    length_encFinFn_le r encNat _ fun i => (length_encNat_ofBits_le _).trans
      ((length_getD_frames_le (dropDelimited bs) i.val).trans (length_dropDelimited_le bs))
  dsimp only [decodeTraceSnap] at hregs ⊢
  nlinarith

/-- `decodeTraceSnap r` is computable in polynomial time. -/
public theorem decodeTraceSnap_polyTime (r : ℕ) :
    MultiTapeTM.ComputableInPolyTime (decodeTraceSnap r) encBits (encTraceSnap r) := by
  open MultiTapeTM.ComputableInPolyTime in
  have hfr := computableInPolyTime_frames.comp
    (ComputableInDegree.of_dropDelimited (encIn := encBits) (encMid := encBits)
      fun _ => rfl).computableInPolyTime
  exact encTraceSnap_mk_polyTime r
    (bitsToNat.comp (ComputableInDegree.of_undelimit (encIn := encBits) (encMid := encBits)
      fun _ => rfl).computableInPolyTime)
    (finFn fun i => bitsToNat.comp (listGetDWithInput hfr (const i.val) []))

/-- Every primitive operation in `Basis.additive` has arity `2`. -/
public theorem additiveOp_arity (f : Basis.additive.Op) : Basis.additive.Arity f = 2 := by
  rcases f with ⟨op, hop⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl <;> rfl

/-- Evaluate an additive ALU instruction on register values. -/
@[expose] public def additiveOpEval {r : ℕ} (f : Basis.additive.Op)
    (args : Fin (Basis.additive.Arity f) → Fin r) (regs : Fin r → ℕ) : ℕ :=
  let i0 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 0
  let i1 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 1
  if f.val = .bin .add then regs (args i0) + regs (args i1) else regs (args i0) - regs (args i1)

/-- Canonical `Basis.additive.interp` agrees with `additiveOpEval`. -/
public theorem additiveOp_interp_eq {r : ℕ} (w : ℕ) (f : Basis.additive.Op)
    (args : Fin (Basis.additive.Arity f) → Fin r) (regs : Fin r → ℕ) :
    Basis.additive.interp w f (regs ∘ args) = some (additiveOpEval f args regs) := by
  rcases f with ⟨op, hop⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl <;> rfl

/-- Check local register-and-PC consistency of one instruction between `prev` and `cur`. -/
@[expose] public def checkInstr {r : ℕ} (w : ℕ) (ins : Instr .additive r)
    (prev cur : TraceSnap r) : Bool :=
  match ins with
  | .op (.const d v) =>
    decide (Fits w v) && decide (cur.pc = prev.pc + 1) &&
      decide (cur.regs = Function.update prev.regs d v)
  | .op (.copy d s) =>
    decide (cur.pc = prev.pc + 1) && decide (cur.regs = Function.update prev.regs d (prev.regs s))
  | .op (.alu f d args) =>
    let val := additiveOpEval f args prev.regs
    decide (Fits w val) && decide (cur.pc = prev.pc + 1) &&
      decide (cur.regs = Function.update prev.regs d val)
  | .op (.load d a) =>
    decide (Fits w (prev.regs a)) && decide (cur.pc = prev.pc + 1) &&
      decide (cur.regs = Function.update prev.regs d (cur.regs d))
  | .op (.store a _) =>
    decide (Fits w (prev.regs a)) && decide (cur.pc = prev.pc + 1) && decide (cur.regs = prev.regs)
  | .jump t => decide (cur.pc = t) && decide (cur.regs = prev.regs)
  | .branch (.eq i j) t =>
    decide (cur.pc = if prev.regs i = prev.regs j then t else prev.pc + 1) &&
      decide (cur.regs = prev.regs)
  | .branch (.lt i j) t =>
    decide (cur.pc = if prev.regs i < prev.regs j then t else prev.pc + 1) &&
      decide (cur.regs = prev.regs)
  | .halt _ | .rand _ _ => false

/-- Memory event emitted by a single `load` or `store` instruction at timestamp `time`. -/
@[expose] public def stepMemEvents {r : ℕ} (time : ℕ) (ins : Instr .additive r)
    (prev cur : TraceSnap r) : List MemEvent :=
  match ins with
  | .op (.load d a) => [⟨prev.regs a, time, false, cur.regs d⟩]
  | .op (.store a s) => [⟨prev.regs a, time, true, prev.regs s⟩]
  | _ => []

/-- Dispatch `f` on the instruction of `p` at index `pc - idx`, or return `dflt`. -/
@[expose] public def dispatchInstrAt {r : ℕ} {β : Type} (pc : ℕ) (dflt : β)
    (f : Instr .additive r → β) : ℕ → List (Instr .additive r) → β
  | _, [] => dflt
  | idx, ins :: rest => if pc = idx then f ins else dispatchInstrAt pc dflt f (idx + 1) rest

private theorem dispatchInstrAt_eq {r : ℕ} {β : Type} (pc : ℕ) (dflt : β)
    (f : Instr .additive r → β) : ∀ (idx : ℕ) (p : List (Instr .additive r)),
    dispatchInstrAt pc dflt f idx p =
      if idx ≤ pc then match p[pc - idx]? with | none => dflt | some ins => f ins else dflt
  | _, [] => by simp [dispatchInstrAt]
  | idx, ins :: rest => by
    unfold dispatchInstrAt
    by_cases hpc : pc = idx
    · subst hpc
      simp
    · simp only [hpc, ↓reduceIte, dispatchInstrAt_eq pc dflt f (idx + 1) rest]
      by_cases hle : idx ≤ pc
      · have : idx + 1 ≤ pc := by omega
        have hsub : pc - idx = (pc - (idx + 1)) + 1 := by omega
        simp [hle, this, hsub]
      · simp [hle, show ¬ (idx + 1 ≤ pc) by omega]

private theorem dispatchInstrAt_polyTime {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {r : ℕ} {pc : α → ℕ}
    (hpc : MultiTapeTM.ComputableInPolyTime pc encIn encNat) (dflt : β)
    {f : Instr .additive r → α → β}
    (hf : ∀ ins, MultiTapeTM.ComputableInPolyTime (f ins) encIn encOut) (idx : ℕ)
    (p : List (Instr .additive r)) :
    MultiTapeTM.ComputableInPolyTime
      (fun a => dispatchInstrAt (pc a) dflt (fun ins => f ins a) idx p) encIn encOut := by
  induction p generalizing idx with
  | nil => exact MultiTapeTM.ComputableInPolyTime.const dflt
  | cons ins rest ih =>
    exact ((MultiTapeTM.ComputableInPolyTime.decide_eq' hpc
      (MultiTapeTM.ComputableInPolyTime.const idx)).ite' (hf ins) (ih (idx + 1))).of_enc_eq
      fun a => congrArg encOut
        (by rw [dispatchInstrAt.eq_def]; by_cases h : pc a = idx <;> simp [h])

/-- Dispatch `checkInstr` at `prev.pc`. -/
public abbrev checkInstrAt {r : ℕ} (w : ℕ) (prev cur : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : Bool :=
  dispatchInstrAt prev.pc false (fun ins => checkInstr w ins prev cur) idx p

/-- Dispatch `stepMemEvents` at `prev.pc`. -/
public abbrev stepMemEventsAt {r : ℕ} (time : ℕ) (prev cur : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : List MemEvent :=
  dispatchInstrAt prev.pc [] (fun ins => stepMemEvents time ins prev cur) idx p

/-- Extract the halted output register value if `last.pc` points to a `.halt i` instruction. -/
public abbrev haltOutputRegAt {r : ℕ} (last : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : Option ℕ :=
  dispatchInstrAt last.pc none
    (fun ins => match ins with | .halt i => some (last.regs i) | _ => none) idx p

public theorem checkInstrAt_eq {r : ℕ} (w : ℕ) (prev cur : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : checkInstrAt w prev cur idx p =
      if idx ≤ prev.pc then match p[prev.pc - idx]? with
        | none => false | some ins => checkInstr w ins prev cur else false :=
  dispatchInstrAt_eq prev.pc false _ idx p

public theorem stepMemEventsAt_eq {r : ℕ} (time : ℕ) (prev cur : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : stepMemEventsAt time prev cur idx p =
      if idx ≤ prev.pc then match p[prev.pc - idx]? with
        | none => [] | some ins => stepMemEvents time ins prev cur else [] :=
  dispatchInstrAt_eq prev.pc [] _ idx p

public theorem haltOutputRegAt_eq {r : ℕ} (last : TraceSnap r) (idx : ℕ)
    (p : List (Instr .additive r)) : haltOutputRegAt last idx p =
      if idx ≤ last.pc then match p[last.pc - idx]? with
        | some (.halt i) => some (last.regs i) | _ => none else none := by
  rw [haltOutputRegAt, dispatchInstrAt_eq]
  split_ifs with h
  · cases p[last.pc - idx]? with
    | none => rfl
    | some ins => cases ins <;> rfl
  · rfl

private theorem checkInstr_polyTime {r : ℕ} (ins : Instr .additive r) : TMPoly
      (fun q : ℕ × (TraceSnap r × TraceSnap r) => checkInstr q.1 ins q.2.1 q.2.2)
      (encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))) encBool := by
  open MultiTapeTM.ComputableInPolyTime in
  let encQ := encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))
  have hw := fst encNat (encProd (encTraceSnap r) (encTraceSnap r))
  have hps := snd encNat (encProd (encTraceSnap r) (encTraceSnap r))
  have hprev := (fst (encTraceSnap r) (encTraceSnap r)).comp hps
  have hcur := (snd (encTraceSnap r) (encTraceSnap r)).comp hps
  have hppc := encTraceSnap_pc_polyTime r hprev
  have hpregs := encTraceSnap_regs_polyTime r hprev
  have hcpc := encTraceSnap_pc_polyTime r hcur
  have hcregs := encTraceSnap_regs_polyTime r hcur
  have hpc_succ := decide_eq' hcpc (binary_add' hppc (const 1))
  have hreg_eq := decide_eq' hcregs hpregs
  have getP : ∀ i : Fin r, TMPoly (fun q => q.2.1.regs i) encQ encNat :=
    fun i => (finFn_apply encNat i).comp hpregs
  cases ins with
  | op o =>
    cases o with
    | const d v =>
      exact bool_and' (bool_and' (nat_fits_polyTime hw (const v)) hpc_succ)
        (decide_eq' hcregs (finVec_update_polyTime hpregs (const v) d))
    | copy d s =>
      exact bool_and' hpc_succ (decide_eq' hcregs (finVec_update_polyTime hpregs (getP s) d))
    | alu f d args =>
      let i0 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 0
      let i1 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 1
      have hval : TMPoly (fun q => additiveOpEval f args q.2.1.regs) encQ encNat := by
        unfold additiveOpEval
        by_cases hadd : f.val = .bin .add
        · simp only [hadd, ↓reduceIte]
          exact binary_add' (getP (args i0)) (getP (args i1))
        · simp only [hadd, ↓reduceIte]
          exact binary_sub' (getP (args i0)) (getP (args i1))
      exact bool_and' (bool_and' (nat_fits_polyTime hw hval) hpc_succ)
        (decide_eq' hcregs (finVec_update_polyTime hpregs hval d))
    | load d a =>
      exact bool_and' (bool_and' (nat_fits_polyTime hw (getP a)) hpc_succ)
        (decide_eq' hcregs
          (finVec_update_polyTime hpregs ((finFn_apply encNat d).comp hcregs) d))
    | store a _ => exact bool_and' (bool_and' (nat_fits_polyTime hw (getP a)) hpc_succ) hreg_eq
  | jump t => exact bool_and' (decide_eq' hcpc (const t)) hreg_eq
  | branch c t =>
    cases c with
    | eq i j =>
      exact bool_and' (decide_eq' hcpc (((decide_eq' (getP i) (getP j)).ite' (const t)
        (binary_add' hppc (const 1))).of_enc_eq fun _ => congrArg encNat (by simp))) hreg_eq
    | lt i j =>
      exact bool_and' (decide_eq' hcpc (((binary_lt' (getP i) (getP j)).ite' (const t)
        (binary_add' hppc (const 1))).of_enc_eq fun _ => congrArg encNat (by simp))) hreg_eq
  | halt _ | rand _ _ => exact const false

public theorem checkInstrAt_polyTime {r : ℕ} (idx : ℕ) (p : List (Instr .additive r)) :
    MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × (TraceSnap r × TraceSnap r) => checkInstrAt q.1 q.2.1 q.2.2 idx p)
      (encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))) encBool :=
  dispatchInstrAt_polyTime (encTraceSnap_pc_polyTime r (by fun_prop)) false checkInstr_polyTime
    idx p

private theorem stepMemEvents_polyTime {r : ℕ} (ins : Instr .additive r) : TMPoly
      (fun q : ℕ × (TraceSnap r × TraceSnap r) => stepMemEvents q.1 ins q.2.1 q.2.2)
      (encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))) (encList encMemEvent) := by
  open MultiTapeTM.ComputableInPolyTime in
  have ht := fst encNat (encProd (encTraceSnap r) (encTraceSnap r))
  have hpregs := encTraceSnap_regs_polyTime r ((fst (encTraceSnap r) (encTraceSnap r)).comp
    (snd encNat (encProd (encTraceSnap r) (encTraceSnap r))))
  have hcregs := encTraceSnap_regs_polyTime r ((snd (encTraceSnap r) (encTraceSnap r)).comp
    (snd encNat (encProd (encTraceSnap r) (encTraceSnap r))))
  cases ins with
  | op o =>
    cases o with
    | load d a => exact (encMemEvent_mk_polyTime ((finFn_apply encNat a).comp hpregs) ht
        (const false) ((finFn_apply encNat d).comp hcregs)).cons' (const [])
    | store a s => exact (encMemEvent_mk_polyTime ((finFn_apply encNat a).comp hpregs) ht
        (const true) ((finFn_apply encNat s).comp hpregs)).cons' (const [])
    | _ => exact const []
  | _ => exact const []

public theorem stepMemEventsAt_polyTime {r : ℕ} (idx : ℕ) (p : List (Instr .additive r)) :
    MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × (TraceSnap r × TraceSnap r) => stepMemEventsAt q.1 q.2.1 q.2.2 idx p)
      (encProd encNat (encProd (encTraceSnap r) (encTraceSnap r))) (encList encMemEvent) :=
  dispatchInstrAt_polyTime (encTraceSnap_pc_polyTime r (by fun_prop)) [] stepMemEvents_polyTime
    idx p

public theorem haltOutputRegAt_polyTime {r : ℕ} (idx : ℕ) (p : List (Instr .additive r)) :
    MultiTapeTM.ComputableInPolyTime (fun s : TraceSnap r => haltOutputRegAt s idx p)
      (encTraceSnap r) (encOption encNat) :=
  dispatchInstrAt_polyTime (encTraceSnap_pc_polyTime r MultiTapeTM.ComputableInPolyTime.id') none
    (fun ins => by
      cases ins with
      | halt i =>
        open MultiTapeTM.ComputableInPolyTime in
        exact ((optionSome encNat).comp ((finFn_apply encNat i).comp
          (encTraceSnap_regs_polyTime r id'))).of_enc_eq fun _ => rfl
      | _ => exact MultiTapeTM.ComputableInPolyTime.const none) idx p

/-- All-zero snapshot `⟨0, fun _ => 0⟩`. -/
@[expose] public def zeroSnap (r : ℕ) : TraceSnap r := ⟨0, fun _ => 0⟩

/-- Streaming fold state for `checkTraceAndHalt`. -/
public structure StepCheckState (r : ℕ) where
  /-- Word bit-width `w` of the simulated Word-RAM. -/
  w : ℕ
  /-- Upper bound on the number of trace steps. -/
  stepBound : ℕ
  /-- Whether all transitions checked so far are valid. -/
  ok : Bool
  /-- Whether at least one snapshot has been consumed. -/
  started : Bool
  /-- Number of transitions checked so far. -/
  stepIdx : ℕ
  /-- Most recently consumed trace snapshot. -/
  prev : TraceSnap r

/-- Framed tuple encoding of `StepCheckState r`. -/
public enc_structure encStepCheckState (r : ℕ) : StepCheckState r where
  w : encNat, stepBound : encNat, ok : encBool, started : encBool, stepIdx : encNat,
  prev : (encTraceSnap r)

/-- Single-snapshot transition of the trace checker fold. -/
@[expose] public def stepCheckStep {r : ℕ} (p : Program .additive r)
    (st : StepCheckState r) (cur : TraceSnap r) : StepCheckState r :=
  if !st.started then
    let isInit := decide (cur.pc = 0) && decide (cur.regs = fun _ => 0) &&
      decide (0 < st.stepBound)
    { st with ok := st.ok && isInit, started := true, stepIdx := 0, prev := cur }
  else if st.stepIdx + 1 < st.stepBound then
    let stepOk := checkInstrAt st.w st.prev cur 0 p
    { st with ok := st.ok && stepOk, stepIdx := st.stepIdx + 1, prev := cur }
  else { st with ok := false, prev := cur }

/-- Single-pass check of initial state, local step transitions, length bound, and halting register.
-/
@[expose] public def checkTraceAndHalt {r : ℕ} (p : Program .additive r) (w stepBound : ℕ)
    (snaps : List (TraceSnap r)) : Option ℕ :=
  let fin := snaps.foldl (stepCheckStep p) ⟨w, stepBound, true, false, 0, zeroSnap r⟩
  if fin.started && fin.ok then haltOutputRegAt fin.prev 0 p else none

private theorem stepCheck_foldl_tail {r : ℕ} (p : Program .additive r) (w stepBound : ℕ) :
    ∀ (rest : List (TraceSnap r)) (ok : Bool) (idx : ℕ) (prev : TraceSnap r), idx < stepBound →
      let fin := rest.foldl (stepCheckStep p) ⟨w, stepBound, ok, true, idx, prev⟩
      fin.started = true ∧ (fin.ok = true ↔ ok = true ∧ idx + rest.length < stepBound ∧
        (∀ k (hk : k < rest.length),
          checkInstrAt w ((prev :: rest)[k]'(by simp; omega)) rest[k] 0 p = true)) ∧
      fin.prev = (prev :: rest).getLast (List.cons_ne_nil prev rest)
  | [], ok, idx, prev, hidx =>
    ⟨rfl, ⟨fun h => ⟨h, by simpa using hidx, fun _ hk => by simp at hk⟩, fun ⟨h, _, _⟩ => h⟩, rfl⟩
  | a :: t, ok, idx, prev, hidx => by
    rw [List.foldl_cons]
    by_cases hlt : idx + 1 < stepBound
    · simp only [stepCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt]
      obtain ⟨hstart, hok_iff, hprev⟩ :=
        stepCheck_foldl_tail p w stepBound t (ok && checkInstrAt w prev a 0 p) (idx + 1) a hlt
      refine ⟨hstart, ?_, by rw [hprev]; simp [List.getLast_cons (List.cons_ne_nil a t)]⟩
      rw [hok_iff]
      simp only [Bool.and_eq_true, List.length_cons]
      refine ⟨fun ⟨⟨hok, ha⟩, _, htail⟩ => ⟨hok, by omega, fun k hk => ?_⟩,
        fun ⟨hok, _, hall⟩ => ⟨⟨hok, hall 0 (by omega)⟩, by omega,
          fun k hk => hall (k + 1) (by omega)⟩⟩
      cases k with
      | zero => exact ha
      | succ k => exact htail k (by omega)
    · simp only [stepCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt]
      obtain ⟨hstart, hok_iff, hprev⟩ := stepCheck_foldl_tail p w stepBound t false idx a hidx
      refine ⟨hstart, ?_, by rw [hprev]; simp [List.getLast_cons (List.cons_ne_nil a t)]⟩
      rw [hok_iff]
      simp only [Bool.false_eq_true, false_and, false_iff, not_and, List.length_cons]
      intro _ _
      omega

/-- Characterization of when `checkTraceAndHalt` accepts a snapshot list with output `v`. -/
public theorem checkTraceAndHalt_eq_some_iff {r : ℕ} (p : Program .additive r)
    (w stepBound : ℕ) (snaps : List (TraceSnap r)) (v : ℕ) :
    checkTraceAndHalt p w stepBound snaps = some v ↔
      ∃ (hne : snaps ≠ []), snaps.length ≤ stepBound ∧
        (snaps[0]'(List.length_pos_of_ne_nil hne)).pc = 0 ∧
        (snaps[0]'(List.length_pos_of_ne_nil hne)).regs = (fun _ => 0) ∧
        (∀ k (hk : k + 1 < snaps.length),
          checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true) ∧
        haltOutputRegAt (snaps.getLast hne) 0 p = some v := by
  unfold checkTraceAndHalt
  cases snaps with
  | nil => simp
  | cons s0 rest =>
    rw [List.foldl_cons]
    let ok0 := decide (s0.pc = 0) && decide (s0.regs = fun _ => 0) && decide (0 < stepBound)
    rw [show stepCheckStep p ⟨w, stepBound, true, false, 0, zeroSnap r⟩ s0 =
      ⟨w, stepBound, ok0, true, 0, s0⟩ by simp [stepCheckStep, ok0]]
    by_cases hpos : 0 < stepBound
    · obtain ⟨hstart, hok_iff, hprev⟩ := stepCheck_foldl_tail p w stepBound rest ok0 0 s0 hpos
      simp only [hstart, Bool.true_and, hprev]
      by_cases hok : (rest.foldl (stepCheckStep p) ⟨w, stepBound, ok0, true, 0, s0⟩).ok = true
      · simp only [hok, ↓reduceIte]
        rw [hok_iff] at hok
        simp only [ok0, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add] at hok
        exact ⟨fun h => ⟨List.cons_ne_nil s0 rest, by simp only [List.length_cons]; omega,
          hok.1.1.1, hok.1.1.2, fun k hk =>
            hok.2.2 k (by simp only [List.length_cons] at hk; omega),
          h⟩, fun ⟨_, _, _, _, _, hh⟩ => hh⟩
      · simp only [hok, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨_, hlen, hpc0, hregs0, hsteps, _⟩
        simp only [List.getElem_cons_zero] at hpc0 hregs0
        exact hok (hok_iff.mpr ⟨by simp [ok0, hpc0, hregs0, hpos],
          by simp only [List.length_cons] at hlen; omega,
          fun k hk => hsteps k (by simp only [List.length_cons]; omega)⟩)
    · have hok_false : ∀ (xs : List (TraceSnap r)) (st : StepCheckState r),
          st.ok = false → (xs.foldl (stepCheckStep p) st).ok = false := by
        intro xs
        induction xs with
        | nil => exact fun _ h => h
        | cons _ _ ih =>
          intro st h
          rw [List.foldl_cons]
          exact ih _ (by simp only [stepCheckStep]; split_ifs <;> simp [h])
      have hf := hok_false rest ⟨w, stepBound, ok0, true, 0, s0⟩ (by simp [ok0, hpos])
      simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
        not_exists, not_and]
      intro _ hlen
      simp at hlen
      omega

end TraceSteps

/-! ### 4. Memory event streams, radix-sort keys, and unified verifier -/

section MemEvents

/-- Emit memory events for an array stored at `base` (length at `base`, element `j` at `base+1+j`).
-/
@[expose] public def memBlockEvents (base time : ℕ) (isWrite : Bool) (xs : List ℕ) :
    List MemEvent :=
  (xs.zipIdx 0).map (fun p => ⟨base + 1 + p.2, time, isWrite, p.1⟩) ++
    [⟨base, time, isWrite, xs.length⟩]

/-- Initial input memory write events at timestamp `0`. -/
public abbrev initMemEvents (input : List ℕ) : List MemEvent :=
  memBlockEvents 0 0 true input

/-- Final output-array read events at timestamp `time`. -/
public abbrev listOutEvents (v time : ℕ) (outList : List ℕ) : List MemEvent :=
  memBlockEvents v time false outList

/-- Auxiliary streaming accumulator for memory events emitted across consecutive trace snapshots. -/
@[expose] public def traceMemEventsAux {r : ℕ} (p : Program .additive r) :
    Bool → ℕ → TraceSnap r → List (TraceSnap r) → List MemEvent
  | _, _, _, [] => []
  | false, _, _, cur :: rest => traceMemEventsAux p true 0 cur rest
  | true, idx, prev, cur :: rest =>
    stepMemEventsAt (idx + 1) prev cur 0 p ++ traceMemEventsAux p true (idx + 1) cur rest

/-- Memory access events emitted across a list of execution trace snapshots. -/
@[expose] public def traceMemEvents {r : ℕ} (p : Program .additive r) (snaps : List (TraceSnap r)) :
    List MemEvent :=
  traceMemEventsAux p false 0 (zeroSnap r) snaps

/-- LSB radix-sort key `(time, addr)` for a memory event with `bt`-bit padded timestamp. -/
@[expose] public def memEventKey (bt : ℕ) (e : MemEvent) : List Bool :=
  padBits bt (Nat.bits e.time) ++ Nat.bits e.addr

/-- Value of `memEventKey bt e` under `evalBits (bt + w)` is `e.time + 2 ^ bt * e.addr`. -/
public theorem evalBits_memEventKey {bt w : ℕ} {e : MemEvent}
    (ht : e.time < 2 ^ bt) (ha : e.addr < 2 ^ w) :
    evalBits (bt + w) (memEventKey bt e) = e.time + 2 ^ bt * e.addr := by
  rw [memEventKey, evalBits_append w (length_padBits bt _), evalBits_padBits_bits bt e.time ht,
    evalBits_bits w e.addr ha]

/-- Sort memory events stably by `(addr, time)` via LSB radix sort on `bt + w` bits. -/
@[expose] public def sortMemEvents (bt w : ℕ) (events : List MemEvent) : List MemEvent :=
  (radixSortLSB (bt + w) (events.map fun e => (memEventKey bt e, e))).map Prod.snd

/-- Streaming state for verifying memory read/write consistency over `(addr, time)`-sorted
events. -/
public structure MemScanState where
  /-- Whether all memory events scanned so far are read/write consistent. -/
  ok : Bool
  /-- Whether at least one memory event has been scanned. -/
  hasPrev : Bool
  /-- Address of the most recently scanned memory event. -/
  prevAddr : ℕ
  /-- Active memory value at `prevAddr` after the most recent event. -/
  prevVal : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `MemScanState`. -/
public enc_structure encMemScanState : MemScanState where
  ok : encBool, hasPrev : encBool, prevAddr : encNat, prevVal : encNat

/-- Single-event transition of the sorted memory-consistency scan. -/
@[expose] public def memScanNext (st : MemScanState) (e : MemEvent) : MemScanState :=
  let curVal := if st.hasPrev && decide (st.prevAddr = e.addr) then st.prevVal else 0
  if e.isWrite then ⟨st.ok, true, e.addr, e.val⟩
  else ⟨st.ok && decide (e.val = curVal), true, e.addr, curVal⟩

/-- Check read-after-write memory consistency across an `(addr, time)`-sorted event stream. -/
@[expose] public def checkMemSorted (events : List MemEvent) : Bool :=
  (events.foldl memScanNext ⟨true, false, 0, 0⟩).ok

/-- Core unified trace-sort verifier for both `Executes` (`Sum.inl outVal`) and `ExecutesList`
(`Sum.inr outList`). -/
@[expose] public def verifyAdditiveCore {r : ℕ} (p : Program .additive r)
    (w : ℕ) (input : List ℕ) (stepBound : ℕ) (outSpec : ℕ ⊕ List ℕ) (cert : List Bool) : Bool :=
  let raw := undelimit cert
  let maxSnapBits := additiveTraceSnapBound p.length r w
  if prefilterFrames maxSnapBits stepBound raw then
    if decide (Fits w input.length) then
      let snaps := (frames raw).map (decodeTraceSnap r)
      match checkTraceAndHalt p w stepBound snaps with
      | none => false
      | some v =>
        let bt := Nat.size (stepBound + 1)
        match outSpec with
        | .inl outVal =>
          if decide (v = outVal) then
            let events := initMemEvents input ++ traceMemEvents p snaps
            checkMemSorted (sortMemEvents bt w events)
          else false
        | .inr outList =>
          if decide (Fits w (v + outList.length)) then
            let events := initMemEvents input ++ traceMemEvents p snaps ++
              listOutEvents v snaps.length outList
            checkMemSorted (sortMemEvents bt w events)
          else false
    else false
  else false

/-- Total deterministic trace-sort verifier for `WordRAM.Executes` over `Basis.additive`. -/
public def verifyAdditiveExec {r : ℕ} (p : Program .additive r)
    (q : AdditiveExecQuery) (cert : List Bool) : Bool :=
  verifyAdditiveCore p q.w q.input q.stepBound (.inl q.outVal) cert

/-- Total deterministic trace-sort verifier for `WordRAM.ExecutesList` over `Basis.additive`. -/
public def verifyAdditiveExecList {r : ℕ} (p : Program .additive r)
    (q : AdditiveExecListQuery) (cert : List Bool) : Bool :=
  verifyAdditiveCore p q.w q.input q.stepBound (.inr q.outList) cert

public theorem verifyAdditiveExec_eq {r : ℕ} (p : Program .additive r)
    (q : AdditiveExecQuery) (cert : List Bool) :
    verifyAdditiveExec p q cert =
      verifyAdditiveCore p q.w q.input q.stepBound (.inl q.outVal) cert := by
  simp only [verifyAdditiveExec]

public theorem verifyAdditiveExecList_eq {r : ℕ} (p : Program .additive r)
    (q : AdditiveExecListQuery) (cert : List Bool) :
    verifyAdditiveExecList p q cert =
      verifyAdditiveCore p q.w q.input q.stepBound (.inr q.outList) cert := by
  simp only [verifyAdditiveExecList]

end MemEvents

end Cslib.WordRAM
