/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormula
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormulaEquiv
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormulaPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StepMachine
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Streaming quasilinear-time, polylog-space Cook–Levin reduction to `ThreeSAT`

Constructs a streaming `StepMachine` reduction from any `A ∈ NTIME encBits id` to `ThreeSAT`
(`encCNF`) in quasilinear time `O((n + 2) * (log₂ (n + 2) + 1)^d)` and polylogarithmic workspace
`O((log₂ (n + 2) + 1)^d)` (`ComputableInO`, with uncharged write-only output tape), outputting
constant-width Bitonic-trace 3-CNF formulas (every clause of exact length `3`) of encoded length
`O((n + 2) * (log₂ (n + 2) + 1)^4)`.

Like `CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.GenerationTime`, this is a
sequential multi-tape step after [van Melkebeek, Lemma 2.2][VanMelkebeek2007] for `k = 1`, not
the random-access / `O(log n)`-space bit-accessible reduction used in random-access time–space
tradeoffs: here the machine model is sequential `MultiTapeNTM` (`NTIME encBits id`), the reduction
is a streaming `MultiTapeTM` transducer with polylogarithmic workspace
`O((log₂ (n + 2) + 1)^d)` and uncharged write-only output tape (which does not by itself compose
to preserve subquadratic-time, sublinear-space `TISP` on sequential multi-tape machines), and the
random-access and `O(log n)`-space bit-level access versions remain open under #4225 and #2896.

This strengthens the quasilinear-workspace bound of
`Cslib.Complexity.CookLevin.Quasilinear.exists_cnf_quasilinear_of_mem_NTIME_id` to polylogarithmic
workspace by streaming the `LinTable` clauses directly onto the write-only output tape in four
phases:
(0) scanning `x` right to count `|x|`,
(1) rewinding the input head back to cell `1`,
(2) emitting input-independent framed clauses, and
(3) re-scanning `x` to emit input-dependent framed clauses (halting in phase `4` with `[]`).
For `MultiTapeTM` `SAT` time–space lower bounds, see
`CslibFrontier.Computability.Complexity.Classes.TimeSpace.Satisfiability` and
`CslibFrontier.Computability.Complexity.Classes.TimeSpace.SATCrossingSequence`.

## Main results

* `Cslib.Complexity.TimeSpace.LinTable.computableInO_formula`: streaming `ComputableInO`
  implementation of `LinTable.formula` in quasilinear time `O((n + 2) * (log₂ (n + 2) + 1)^d)`
  and polylogarithmic workspace `O((log₂ (n + 2) + 1)^d)` (with uncharged write-only output tape).
* `Cslib.Complexity.exists_quasilinear_polylogSpace_reduce_ThreeSAT`: every
  `A ∈ NTIME encBits id` reduces to `ThreeSAT` (`encCNF`, with every clause of exact length `3`)
  via a streaming transducer in quasilinear time and polylogarithmic workspace with encoded
  formula length `O((n + 2) * (log₂ (n + 2) + 1)^4)`.

## References

* [D. van Melkebeek, *A Survey of Lower Bounds for Satisfiability and Related Problems*]
  [VanMelkebeek2007], Lemma 2.2.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM
open scoped _root_.Turing.StepMachine
open Cslib.Logic.PL Cslib.Complexity.TimeSpace Cslib.Complexity.TimeSpace.LinTable

/-! ### Streaming quasilinear `StepMachine` reduction to `ThreeSAT` -/

/-- State of the 4-phase streaming formula emitter. -/
private structure EmitState where
  /-- Phase index (`0`: count `|x|`, `1`: rewind, `2`: indep clauses, `3`: input clauses,
  `4`: halt). -/
  phase : ℕ
  /-- Input length `|x|` counted in phase `0`. -/
  len : ℕ
  /-- Phase-local counter (rewind offset, independent-clause index, or input position). -/
  idx : ℕ

private enc_structure encEmitState : EmitState where
  phase : encNat, len : encNat, idx : encNat

/-- Step transition of the 4-phase streaming emitter for `encCNF (tbl.formula x)`. -/
private def emitStep (tbl : LinTable) (q : EmitState) (a : Option Bool) :
    StepMachine.Action EmitState Bool :=
  if q.phase == 0 then
    if a.isSome then ⟨⟨0, q.len + 1, 0⟩, 1, []⟩
    else ⟨⟨1, q.len, q.len⟩, 0, []⟩
  else if q.phase == 1 then
    if q.idx == 0 then ⟨⟨2, q.len, 0⟩, 0, []⟩
    else ⟨⟨1, q.len, q.idx - 1⟩, -1, []⟩
  else if q.phase == 2 then
    if decide (q.idx < tbl.numIndepClauses q.len) then
      ⟨⟨2, q.len, q.idx + 1⟩, 0, frameClause (tbl.indepClauseAt q.len q.idx)⟩
    else ⟨⟨3, q.len, 0⟩, 0, []⟩
  else if q.phase == 3 then
    if a.isSome then
      let b := a.getD false
      ⟨⟨3, q.len, q.idx + 1⟩, 1,
        frameClause (tbl.inputClauseAt q.len q.idx b 0) ++
        frameClause (tbl.inputClauseAt q.len q.idx b 1)⟩
    else ⟨⟨4, q.len, q.idx⟩, 0, []⟩
  else ⟨⟨4, q.len, q.idx⟩, 0, []⟩

/-- Four-phase streaming `StepMachine` emitting `encCNF (tbl.formula x)` directly to the
write-only output tape using only `O(log n)`-bit binary counters in its state. -/
private def emitterMachine (tbl : LinTable) : StepMachine EmitState Bool Bool where
  init := ⟨0, 0, 0⟩
  halt q := decide (4 ≤ q.phase)
  step := emitStep tbl

section PolyTimeCerts

-- Keep `fun_prop` and `polytime` from unfolding primitive, structure, and clause definitions.
attribute [local irreducible] encNat encSign encEmitState StepMachine.encAction
  encIndepClauseQuery encInputClauseQuery
  LinTable.frameClause LinTable.indepClauseAt LinTable.inputClauseAt LinTable.numIndepClauses

private theorem polyTime_emitterHalt (tbl : LinTable) :
    ComputableInPolyTime (emitterMachine tbl).halt encEmitState encBool := by
  polytime [emitterMachine]

private theorem polyTime_emitterStep (tbl : LinTable) :
    ComputableInPolyTime (fun p : EmitState × Option Bool => (emitterMachine tbl).step p.1 p.2)
      (encProd encEmitState (encSilentOption encBool))
      (StepMachine.encAction encEmitState) := by
  have hNum := tbl.polyTime_numIndepClauses
  have hInd {α : Type} {e : α ↪ List Bool} {f g : α → ℕ}
      (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat) :
      ComputableInPolyTime (fun a => frameClause (tbl.indepClauseAt (f a) (g a))) e encBits :=
    tbl.polyTime_frameIndepClause.comp (encIndepClauseQuery_mk_polyTime hf hg)
  have hInp {α : Type} {e : α ↪ List Bool} {f g : α → ℕ} {b : α → Bool} {s : α → ℕ}
      (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat)
      (hb : ComputableInPolyTime b e encBool) (hs : ComputableInPolyTime s e encNat) :
      ComputableInPolyTime (fun a => frameClause (tbl.inputClauseAt (f a) (g a) (b a) (s a)))
        e encBits :=
    tbl.polyTime_frameInputClause.comp (encInputClauseQuery_mk_polyTime hf hg hb hs)
  change ComputableInPolyTime (fun p : EmitState × Option Bool => emitStep tbl p.1 p.2) _ _
  polytime [emitStep]

end PolyTimeCerts

private theorem emitterMachine_resourceCertificate (tbl : LinTable) :
    ∃ d : ℕ, (emitterMachine tbl).ResourceCertificate encEmitState
      (fun q => ((encEmitState q).length + 1) ^ d)
      (fun q => ((encEmitState q).length + 1) ^ d) := by
  obtain ⟨d₁, h₁⟩ := (polyTime_emitterHalt tbl).exists_computableInO_pow
  obtain ⟨d₂, h₂⟩ := (polyTime_emitterStep tbl).exists_computableInO_pow
  have hle₁ (q : EmitState) : ((encEmitState q).length + 1) ^ d₁ ≤
      1 * (((encEmitState q).length + 1) ^ max d₁ d₂ + 1) :=
    (Nat.pow_le_pow_right (by omega) (le_max_left d₁ d₂)).trans (by omega)
  have hle₂ (p : EmitState × Option Bool) :
      ((encProd encEmitState (encSilentOption encBool) p).length + 1) ^ d₂ ≤
        6 ^ max d₁ d₂ * (((encEmitState p.1).length + 1) ^ max d₁ d₂ + 1) := by
    have hlen : (encProd encEmitState (encSilentOption encBool) p).length + 1 ≤
        6 * ((encEmitState p.1).length + 1) := by rcases p with ⟨_, _ | _ | _⟩ <;> enc_len
    exact ((Nat.pow_le_pow_right (by omega) (le_max_right d₁ d₂)).trans
      ((Nat.pow_le_pow_left hlen _).trans_eq (mul_pow _ _ _))).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact ⟨max d₁ d₂, h₁.mono 1 hle₁ hle₁, h₂.mono (6 ^ max d₁ d₂) hle₂ hle₂⟩

/-! #### Exact 4-phase trace verification of `emitterMachine` -/

private def emitterRounds (tbl : LinTable) (x : List Bool) : ℕ :=
  3 * x.length + tbl.numIndepClauses x.length + 4

private structure EmitView where
  state : EmitState
  pos : ℕ
  out : List Bool

private def emitterSpec (tbl : LinTable) (x : List Bool) (i : ℕ) : EmitView :=
  let n := x.length
  let m := tbl.numIndepClauses n
  let indep := (List.range m).map (tbl.indepClauseAt n)
  if i ≤ n then ⟨⟨0, i, 0⟩, i + 1, []⟩
  else if i ≤ 2 * n + 1 then ⟨⟨1, n, 2 * n + 1 - i⟩, 2 * n + 2 - i, []⟩
  else if i ≤ 2 * n + 2 + m then
    ⟨⟨2, n, i - (2 * n + 2)⟩, 1,
      encCNF ((List.range (i - (2 * n + 2))).map (tbl.indepClauseAt n))⟩
  else if i ≤ 3 * n + 3 + m then
    let j := i - (2 * n + 3 + m)
    ⟨⟨3, n, j⟩, j + 1, encCNF (indep ++ (List.range (2 * j)).map fun idx =>
      tbl.inputClauseAt n (idx / 2) (x.getD (idx / 2) false) (idx % 2))⟩
  else ⟨⟨4, n, n⟩, n + 1, encCNF (tbl.formula x)⟩

private theorem emitter_run (tbl : LinTable) (x : List Bool) {i : ℕ}
    (hi : i ≤ emitterRounds tbl x) :
    ((emitterMachine tbl).run x i).state = (emitterSpec tbl x i).state ∧
    ((emitterMachine tbl).run x i).pos.val = (emitterSpec tbl x i).pos ∧
    ((emitterMachine tbl).run x i).out = (emitterSpec tbl x i).out := by
  induction i with
  | zero => simp [StepMachine.run, StepMachine.initCfg, emitterMachine, emitterSpec]
  | succ i ih =>
    obtain ⟨hs, hp, ho⟩ := ih (Nat.le_of_succ_le hi)
    dsimp only [emitterRounds] at hi
    have hnh : (emitterMachine tbl).halt ((emitterMachine tbl).run x i).state = false := by
      rw [hs]
      simp only [emitterMachine, emitterSpec, decide_eq_false_iff_not]
      split_ifs <;> dsimp only <;> omega
    rw [(emitterMachine tbl).run_succ_of_not_halt hnh]
    dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
    rw [show (emitterMachine tbl).step = emitStep tbl from rfl, hs, ho]
    dsimp only [emitterSpec] at hp ⊢
    split_ifs at hp ⊢ <;> dsimp only at hp ⊢ <;> try omega
    · simp [emitStep, inputSymbolAt, hp, val_moveInputPos_pos, show i < x.length by omega]
    · obtain rfl : i = x.length := by omega
      simp [emitStep, inputSymbolAt, moveInputPos_zero, hp,
        show 2 * x.length + 1 - (x.length + 1) = x.length by omega,
        show 2 * x.length + 2 - (x.length + 1) = x.length + 1 by omega]
    · simp [emitStep, show 2 * x.length + 1 - i ≠ 0 by omega, val_moveInputPos_neg, hp,
        show 2 * x.length + 1 - i - 1 = 2 * x.length + 1 - (i + 1) by omega,
        show 2 * x.length + 2 - i - 1 = 2 * x.length + 2 - (i + 1) by omega]
    · obtain rfl : i = 2 * x.length + 1 := by omega
      simp [emitStep, moveInputPos_zero, hp, encCNF]
    · simp [emitStep, show i - (2 * x.length + 2) < tbl.numIndepClauses x.length by omega,
        moveInputPos_zero, hp,
        show i + 1 - (2 * x.length + 2) = i - (2 * x.length + 2) + 1 by omega,
        List.range_succ, encCNF, frameClause]
    · simp [emitStep, moveInputPos_zero, hp,
        show i - (2 * x.length + 2) = tbl.numIndepClauses x.length by omega,
        show i + 1 - (2 * x.length + 3 + tbl.numIndepClauses x.length) = 0 by omega]
    · set j := i - (2 * x.length + 3 + tbl.numIndepClauses x.length)
      simp [emitStep, inputSymbolAt, hp, val_moveInputPos_pos, show j < x.length by omega,
        show i + 1 - (2 * x.length + 3 + tbl.numIndepClauses x.length) = j + 1 by omega,
        Nat.mul_add, List.range_succ, encCNF, frameClause, List.append_assoc,
        Nat.mul_div_right _ two_pos, Nat.mul_mod_right, show (2 * j + 1) / 2 = j by omega,
        show (2 * j + 1) % 2 = 1 by omega, List.getD_eq_getElem?_getD, j]
    · simp [emitStep, inputSymbolAt, hp,
        show i - (2 * x.length + 3 + tbl.numIndepClauses x.length) = x.length by omega,
        moveInputPos_zero, LinTable.formula]

private theorem emitter_state_len_le (tbl : LinTable) :
    ∃ K : ℕ, ∀ (x : List Bool) (i : ℕ), i ≤ emitterRounds tbl x →
      (encEmitState ((emitterMachine tbl).run x i).state).length + 1 ≤
        K * (Nat.log2 (x.length + 2) + 1) := by
  obtain ⟨C, hC⟩ := tbl.exists_numIndepClauses_le
  refine ⟨8 * ((C + 1).size + 9) + 20, fun x i hi => ?_⟩
  rw [(emitter_run tbl x hi).1]
  set L := Nat.log2 (x.length + 2) + 1
  obtain ⟨hph, hn', hi'⟩ : (emitterSpec tbl x i).state.phase < 2 ^ 3 ∧
      (emitterSpec tbl x i).state.len ≤ x.length + 2 ∧
      (emitterSpec tbl x i).state.idx ≤ max x.length (tbl.numIndepClauses x.length) := by
    simp only [emitterSpec]
    split_ifs <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩
  have h2 : (encNat (emitterSpec tbl x i).state.len).length ≤ L := length_encNat_le_log2 hn'
  have h3 : (encNat (emitterSpec tbl x i).state.idx).length ≤ ((C + 1).size + 9) * L :=
    length_encNat_le_of_le_mul_pow (D := 4) (L := x.length + 2) (hi'.trans (max_le
      (((by omega : x.length ≤ x.length + 2 + 1).trans (Nat.le_self_pow (by decide) _)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos C)))
      ((hC x.length).trans ((mul_assoc C _ _).symm ▸ Nat.mul_le_mul (Nat.le_succ C)
        ((Nat.mul_le_mul (Nat.le_add_right _ 1) (Nat.pow_le_pow_left
          (Nat.add_le_add_right (Nat.log2_le_self _) 1) 3)).trans_eq (by ring))))))
  simp only [encEmitState_apply, encEmitStateFields, length_encProd]
  nlinarith [length_encNat_le_of_lt_two_pow hph, show 1 ≤ L by omega]

/-- Any `tbl : LinTable` has its `formula` map computable in quasilinear time and polylogarithmic
workspace (`ComputableInO`, with uncharged write-only output tape). -/
theorem TimeSpace.LinTable.computableInO_formula (tbl : LinTable) :
    ∃ d : ℕ, ComputableInO tbl.formula encBits encCNF
      (fun x => (x.length + 2) * (Nat.log2 (x.length + 2) + 1) ^ d)
      (fun x => (Nat.log2 (x.length + 2) + 1) ^ d) := by
  obtain ⟨d₀, hcert⟩ := emitterMachine_resourceCertificate tbl
  obtain ⟨K, hK⟩ := emitter_state_len_le tbl
  obtain ⟨Cr, hCr⟩ := tbl.exists_numIndepClauses_le
  have hfin (x : List Bool) :
      emitterSpec tbl x (emitterRounds tbl x) =
        ⟨⟨4, x.length, x.length⟩, x.length + 1, encCNF (tbl.formula x)⟩ := by
    dsimp only [emitterSpec, emitterRounds]
    repeat rw [ite_eq_right (by omega)]
  have hcomp := hcert.computableInO (encIn := encBits) (encOut := encCNF) tbl.formula
    (emitterRounds tbl)
    (fun x => ⟨by
      rw [encBits_apply, (emitter_run tbl x le_rfl).1, hfin]
      rfl, fun i hi => by
      rw [encBits_apply, (emitter_run tbl x hi.le).1]
      simp only [emitterMachine, emitterSpec, emitterRounds, decide_eq_true_eq] at hi ⊢
      split_ifs <;> dsimp only <;> omega⟩)
    (fun x => by
      obtain ⟨-, -, ho⟩ := emitter_run tbl x le_rfl
      rw [encBits_apply, ho, hfin])
    (tMax := fun x => (K * (Nat.log2 (x.length + 2) + 1)) ^ d₀)
    (sMax := fun x => (K * (Nat.log2 (x.length + 2) + 1)) ^ d₀)
    (fun x i hi => ⟨Nat.pow_le_pow_left (hK x i hi) d₀, Nat.pow_le_pow_left (hK x i hi) d₀⟩)
  refine ⟨d₀ + 3, hcomp.weaken ⟨(Cr + 4) * (2 * K ^ d₀ + 1) + 1, fun x => ?_⟩
    ⟨K ^ d₀ + 1, fun x => ?_⟩⟩
  · dsimp only [emitterRounds, encBits_apply]
    set L := Nat.log2 (x.length + 2) + 1
    have h1 : 3 * x.length + tbl.numIndepClauses x.length + 4 + 1 ≤
        (Cr + 4) * (x.length + 2) * L ^ 3 := by
      have hCr' : tbl.numIndepClauses x.length ≤ Cr * (x.length + 2) * L ^ 3 := hCr x.length
      nlinarith [Nat.one_le_pow 3 L (Nat.succ_pos _)]
    have h2 : (K * L) ^ d₀ + (K * L) ^ d₀ + 1 ≤ (2 * K ^ d₀ + 1) * L ^ d₀ := by
      rw [mul_pow]
      nlinarith [Nat.one_le_pow d₀ L (Nat.succ_pos _)]
    have h3 := (Nat.mul_le_mul h1 h2).trans_eq (show _ =
      (Cr + 4) * (2 * K ^ d₀ + 1) * ((x.length + 2) * L ^ (d₀ + 3)) by ring)
    have h4 : x.length ≤ (x.length + 2) * L ^ (d₀ + 3) := by
      nlinarith [Nat.one_le_pow (d₀ + 3) L (Nat.succ_pos _)]
    exact ((Nat.add_le_add h3 h4).trans_eq (Nat.succ_mul _ _).symm).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ _))
  · dsimp only
    rw [mul_pow]
    exact (Nat.mul_le_mul (Nat.le_succ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right d₀ 3))).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- **Streaming quasilinear-time, polylog-space Cook–Levin reduction for `NTIME(n)`:**
every language `A ∈ NTIME encBits id` (sequential `MultiTapeNTM`) reduces to `ThreeSAT` (`encCNF`,
with every clause of exact length `3`) via a function `f : List Bool → CNF ℕ` computable in
quasilinear time `O((n + 2) * (log₂ (n + 2) + 1)^d)` and polylogarithmic workspace
`O((log₂ (n + 2) + 1)^d)` (`ComputableInO`, with uncharged write-only output tape), with
encoded formula length `|encCNF (f x)| ≤ c * (|x| + 2) * (log₂ (|x| + 2) + 1)^4`.

This is a sequential multi-tape streaming step after [van Melkebeek, Lemma 2.2][VanMelkebeek2007]
for `k = 1` (#4225, #2896): unlike random-access / `O(log n)`-space bit-accessible reductions, a
write-only streaming transducer does not compose to preserve sequential `TISP`. -/
theorem exists_quasilinear_polylogSpace_reduce_ThreeSAT {A : Set (List Bool)}
    (hA : A ∈ NTIME encBits id) :
    ∃ (f : List Bool → CNF ℕ) (c d : ℕ),
      (∀ x, x ∈ A ↔ f x ∈ ThreeSAT) ∧
      (∀ x, ∀ cl ∈ f x, cl.length = 3) ∧
      ComputableInO f encBits encCNF
        (fun x => (x.length + 2) * (Nat.log2 (x.length + 2) + 1) ^ d)
        (fun x => (Nat.log2 (x.length + 2) + 1) ^ d) ∧
      (∀ x, (encCNF (f x)).length ≤
        c * (x.length + 2) * (Nat.log2 (x.length + 2) + 1) ^ 4) := by
  obtain ⟨tbl, hiff⟩ := exists_linTable_of_mem_NTIME_id hA
  obtain ⟨d, hcomp⟩ := tbl.computableInO_formula
  obtain ⟨c, hlen⟩ := tbl.exists_length_encCNF_formula_le
  exact ⟨tbl.formula, c, d, hiff,
    fun x _ hc => tbl.length_eq_three_of_mem_formula x hc, hcomp, hlen⟩

end Cslib.Complexity
