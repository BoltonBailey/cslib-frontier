/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Garbling.WRK17
import Mathlib.FieldTheory.Finite.GaloisField

/-! # WRK '17 authenticated garbling: checked instances and tightness witness

Module-encapsulated regression checks, computable `ZMod 2` instances, and a concrete
`GaloisField 2 4` (`|F| = 16`) non-vacuity and tightness witness for
`Cslib.Crypto.Garbling.WRK17`.

The two-gate circuit `andXorC` computes `(x₀ ∧ x₁) ⊕ x₂` over `HalfGates.signature`. Over
`ZMod 2`, honest evaluation matches plaintext evaluation on every input by computation, while
flipping the encrypted share bit of gate `0` (`witnessForged`) aborts when `ΔB = 1` and forges the
output when `ΔB = 0`. Additional boundary witnesses check that `AndGate` excludes XOR gate `1` of
`andXorC` (`4` garbled-table rows total), that pure-XOR circuit `xorOnlyC` has `0` garbled-table
rows independent of `ΔA` while still evaluating honestly and rejecting forged output openings, and
that corrupting `andProd` falsifies `Preproc.Valid`. Over `GaloisField 2 4`, `witnessForged`
achieves the malicious-garbler soundness bound `1 / 16` with exact equality (`witness_wrk17_gf16`).
Additional deep-chain witnesses check linear-time kernel computation for `Preproc.mkHonest`,
`trace`, and `eval` on 14-gate fanout-2 and linear XOR chains, a 12-output XOR chain, and a
10-gate fanout-2 AND chain (including abort and forgery at the final gate). -/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.GarblingWRK17

open Cslib.Circuits Cslib.Crypto.Garbling.WRK17 Cslib.Probability
open Cslib.Crypto.Garbling (HalfGates.Op HalfGates.signature HalfGates.interpretation
  HalfGates.left HalfGates.right)
open scoped ENNReal

/-- Concrete 1-AND + 1-XOR circuit computing `(x₀ ∧ x₁) ⊕ x₂` on `3` inputs. -/
def andXorC : Circuit HalfGates.signature 3 1 :=
  ⟨(Program.empty.gate ⟨HalfGates.Op.and, ![Wire.input 0, Wire.input 1]⟩).gate
    ⟨HalfGates.Op.xor, ![Wire.gate 0, Wire.input 2]⟩, fun _ => Wire.gate 1⟩

/-- Concrete non-degenerate hash oracle over any ring `F` for `andXorC`. -/
def witnessHash {F : Type*} [Ring F] : Hash andXorC.size F :=
  fun _ α β lu lv => ⟨α, lu + lv + (if β then 1 else 0), lu * lv + 1⟩

/-- Concrete honest preprocessing over any ring `F` for `andXorC`. -/
def witnessPreproc {F : Type*} [Ring F] (ΔB : F) : Preproc andXorC F :=
  Preproc.mkHonest andXorC 1 ΔB
    (fun w => if w.toNat % 2 = 0 then 1 else 0)
    (fun w => ⟨decide (w.toNat % 2 = 1), decide (w.toNat < 2),
      if w.toNat = 0 then 1 else 0, 1⟩)
    (fun _ => ⟨true, 1, 0⟩)

/-- Explicit malicious garbled circuit flipping the encrypted bit `sA` in AND gate `0`. -/
def witnessForged {F : Type*} [Ring F] (P : Preproc andXorC F) : Garbled andXorC F :=
  let G := garble andXorC witnessHash P
  { G with
    table := fun g α β =>
      let row := G.table g α β
      if g.val.val = 0 then { row with bit := !row.bit } else row }

/-- Pure-XOR circuit computing `x₀ ⊕ x₁` with zero AND gates. -/
def xorOnlyC : Circuit HalfGates.signature 2 1 :=
  ⟨Program.empty.gate ⟨HalfGates.Op.xor, ![Wire.input 0, Wire.input 1]⟩, fun _ => Wire.gate 0⟩

/-- Concrete honest preprocessing over any ring `F` for `xorOnlyC` with configurable `ΔA`. -/
def xorOnlyPreproc {F : Type*} [Ring F] (ΔA ΔB : F) : Preproc xorOnlyC F :=
  Preproc.mkHonest xorOnlyC ΔA ΔB
    (fun w => if w.toNat = 0 then 1 else 0)
    (fun w => ⟨decide (w.toNat = 0), decide (w.toNat = 1), 1, 0⟩)
    (fun _ => ⟨false, 0, 0⟩)

/-! ### Computable checks on `andXorC` and `ZMod 2` -/

example : ∀ x : Fin 3 → Bool,
    andXorC.eval HalfGates.interpretation x = ![((x 0 && x 1) ^^ x 2)] := by
  decide

example : ∀ x : Fin 3 → Bool,
    eval andXorC witnessHash (witnessPreproc (F := ZMod 2) 1)
      (garble andXorC witnessHash (witnessPreproc (F := ZMod 2) 1))
      (inputLabels (witnessPreproc (F := ZMod 2) 1) x) x =
    some ![((x 0 && x 1) ^^ x 2)] := by
  decide

example : ∀ x : Fin 3 → Bool,
    eval andXorC witnessHash (witnessPreproc (F := ZMod 2) 1)
      (witnessForged (witnessPreproc (F := ZMod 2) 1))
      (inputLabels (witnessPreproc (F := ZMod 2) 1) x) x = none := by
  decide

example : ∀ x : Fin 3 → Bool,
    eval andXorC witnessHash ((witnessPreproc (F := ZMod 2) 1).rekeyB 0)
      (witnessForged (witnessPreproc (F := ZMod 2) 1))
      (inputLabels (witnessPreproc (F := ZMod 2) 1) x) x =
    some ![!((x 0 && x 1) ^^ x 2)] := by
  decide

/-! ### Free-XOR Table-Domain Positive and Boundary Witnesses -/

/-- `andXorC` has `4` garbled-table rows (from AND gate `0`) and none for XOR gate `1`. -/
example :
    Fintype.card (AndGate andXorC × Bool × Bool) = 4 ∧
    (¬ ∃ g : AndGate andXorC, g.val = ⟨1, by decide⟩) := by
  refine ⟨?_, ?_⟩
  · rw [card_andGate_rows]
    decide
  · rintro ⟨⟨g, hg⟩, rfl⟩
    cases hg

/-- Pure-XOR circuit `xorOnlyC` has `0` garbled-table rows, so `garbleTable` is identical across
distinct global keys `ΔA` (zero Free-XOR key leakage), while honest evaluation computes `x₀ ⊕ x₁`
and a forged output opening aborts when `ΔB = 1` and forges when `ΔB = 0`. -/
example :
    Fintype.card (AndGate xorOnlyC × Bool × Bool) = 0 ∧
    (∀ H : Hash xorOnlyC.size (ZMod 2),
      (garble xorOnlyC H (xorOnlyPreproc (F := ZMod 2) 0 1)).table =
        (garble xorOnlyC H (xorOnlyPreproc (F := ZMod 2) 1 1)).table) ∧
    (∀ x : Fin 2 → Bool,
      eval xorOnlyC (fun _ _ _ _ _ => ⟨false, 0, 0⟩) (xorOnlyPreproc (F := ZMod 2) 1 1)
        (garble xorOnlyC (fun _ _ _ _ _ => ⟨false, 0, 0⟩) (xorOnlyPreproc (F := ZMod 2) 1 1))
        (inputLabels (xorOnlyPreproc (F := ZMod 2) 1 1) x) x =
      some ![x 0 ^^ x 1]) ∧
    (∀ x : Fin 2 → Bool,
      let H0 : Hash xorOnlyC.size (ZMod 2) := fun _ _ _ _ _ => ⟨false, 0, 0⟩
      let P := xorOnlyPreproc (F := ZMod 2) 1 1
      let G := garble xorOnlyC H0 P
      let Gbad : Garbled xorOnlyC (ZMod 2) :=
        { G with outOpen := fun o => { G.outOpen o with bit := !(G.outOpen o).bit } }
      eval xorOnlyC H0 P Gbad (inputLabels P x) x = none ∧
      eval xorOnlyC H0 (P.rekeyB 0) Gbad (inputLabels P x) x = some ![!(x 0 ^^ x 1)]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_andGate_rows]
    decide
  · intro H
    funext ⟨g, hg⟩ α β
    fin_cases g
    cases hg
  · decide
  · decide

/-- Boundary witness: violating `andProd_secret` on `andXorC` falsifies `Preproc.Valid`. -/
example :
    let P := witnessPreproc (F := ZMod 2) 1
    let Pbad : Preproc andXorC (ZMod 2) :=
      { P with andProd := fun g => (P.andProd g).xorConst P.ΔB true }
    ¬ Pbad.Valid := by
  intro P Pbad hV
  have hP : P.Valid := Preproc.mkHonest_valid andXorC 1 1 _ _ _
  have hGood := hP.andProd_secret ⟨⟨0, by decide⟩, rfl⟩
  have hBad := hV.andProd_secret ⟨⟨0, by decide⟩, rfl⟩
  simp only [Pbad, AuthBit.secret_xorConst, hGood, Bool.xor_true, Bool.not_eq_self] at hBad

/-! ### Exact Tightness Analysis over Any Characteristic-2 Ring -/

private theorem andXorC_eval (x : Fin 3 → Bool) :
    andXorC.eval HalfGates.interpretation x 0 = ((x 0 && x 1) ^^ x 2) := by
  revert x
  decide

private theorem witnessTrace_input {F : Type*} [Ring F]
    (P : Preproc andXorC F) (x : Fin 3 → Bool) (i : Fin 3) :
    trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x (.input i) =
      honestWireState andXorC P x (.input i) := by
  simp [trace_input, initWire, witnessForged, garble, AuthBit.openA, inputLabels,
    honestWireState, AuthBit.secret, Program.trace_input]

private theorem witnessTrace_gate0_dec {F : Type*} [Ring F] [CharP F 2]
    (P : Preproc andXorC F) (x : Fin 3 → Bool) :
    let g0 : AndGate andXorC := ⟨⟨0, by decide⟩, rfl⟩
    let z0 := x 0 ^^ (P.wireMask (.input 0)).secret
    let z1 := x 1 ^^ (P.wireMask (.input 1)).secret
    let rowBit0 := P.andRowAuthBit g0 z0 z1
    traceGateDec andXorC witnessHash P (witnessForged P) (inputLabels P x) x g0 =
      ⟨!rowBit0.rA, rowBit0.macA, label (P.L0 (.gate g0.val)) P.ΔA rowBit0.rA + rowBit0.keyA⟩ := by
  dsimp only
  set g0 : AndGate andXorC := ⟨⟨0, by decide⟩, rfl⟩
  set z0 := x 0 ^^ (P.wireMask (.input 0)).secret
  set z1 := x 1 ^^ (P.wireMask (.input 1)).secret
  set rowBit0 := P.andRowAuthBit g0 z0 z1
  have hL : HalfGates.left andXorC g0.val = .input 0 := rfl
  have hR : HalfGates.right andXorC g0.val = .input 1 := rfl
  have h0 : trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x (.input 0) =
      ⟨z0, label (P.L0 (.input 0)) P.ΔA z0⟩ := by
    rw [witnessTrace_input]
    rfl
  have h1 : trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x (.input 1) =
      ⟨z1, label (P.L0 (.input 1)) P.ΔA z1⟩ := by
    rw [witnessTrace_input]
    rfl
  unfold traceGateDec
  dsimp only
  rw [hL, hR, h0, h1]
  ext
  · simp [witnessForged, garble, garbleTable, honestAndPlain, Row.xor, g0, rowBit0, hL, hR]
  · simp [witnessForged, garble, garbleTable, honestAndPlain, Row.xor, add_assoc,
      CharTwo.add_self_eq_zero, g0, rowBit0, hL, hR]
  · simp [witnessForged, garble, garbleTable, honestAndPlain, Row.xor, add_assoc,
      CharTwo.add_self_eq_zero, g0, rowBit0, hL, hR]

private theorem witnessTrace_output_flipped {F : Type*} [Ring F] [CharP F 2]
    (P : Preproc andXorC F) (hP : P.Valid) (x : Fin 3 → Bool) :
    (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
        (andXorC.outputs 0)).maskedBit =
      !((andXorC.eval HalfGates.interpretation x 0) ^^
        (P.wireMask (andXorC.outputs 0)).secret) := by
  set g0 : AndGate andXorC := ⟨⟨0, by decide⟩, rfl⟩
  set g1 : Fin andXorC.size := ⟨1, by decide⟩
  set z0 := x 0 ^^ (P.wireMask (.input 0)).secret
  set z1 := x 1 ^^ (P.wireMask (.input 1)).secret
  set rowBit0 := P.andRowAuthBit g0 z0 z1
  have h0 : (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
      (.input 0)).maskedBit = z0 :=
    congrArg WireState.maskedBit (witnessTrace_input P x 0)
  have h1 : (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
      (.input 1)).maskedBit = z1 :=
    congrArg WireState.maskedBit (witnessTrace_input P x 1)
  have h2 : (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
      (.input 2)).maskedBit = (x 2 ^^ (P.wireMask (.input 2)).secret) :=
    congrArg WireState.maskedBit (witnessTrace_input P x 2)
  have hsec0 : rowBit0.secret = ((x 0 && x 1) ^^ (P.wireMask (.gate g0.val)).secret) := by
    have hs := P.andRowAuthBit_secret hP g0 z0 z1
    have hL : HalfGates.left andXorC g0.val = .input 0 := rfl
    have hR : HalfGates.right andXorC g0.val = .input 1 := rfl
    rw [hL, hR] at hs
    simpa [z0, z1, Bool.xor_assoc] using hs
  have hg0 : (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
      (.gate g0.val)).maskedBit = !((x 0 && x 1) ^^ (P.wireMask (.gate g0.val)).secret) := by
    rw [trace_gate]
    change ((traceGateDec andXorC witnessHash P (witnessForged P) (inputLabels P x) x g0).bit ^^
        (P.andRowAuthBit g0
          (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x (.input 0)).maskedBit
          (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
            (.input 1)).maskedBit).rB) = _
    rw [h0, h1, witnessTrace_gate0_dec]
    simpa [Bool.not_xor, AuthBit.secret, rowBit0, g0, z0, z1] using congrArg (! ·) hsec0
  have hM1 : (P.wireMask (.gate g1)).secret =
      ((P.wireMask (.gate g0.val)).secret ^^ (P.wireMask (.input 2)).secret) := by
    have h := congrArg AuthBit.secret (hP.xor_wireMask g1 rfl)
    have hL1 : HalfGates.left andXorC g1 = .gate g0.val := rfl
    have hR1 : HalfGates.right andXorC g1 = .input 2 := rfl
    rw [hL1, hR1] at h
    simpa [AuthBit.secret_xor] using h
  change (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
      (.gate g1)).maskedBit = _
  rw [trace_gate]
  change ((trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
        (.gate g0.val)).maskedBit ^^
      (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
        (.input 2)).maskedBit) = _
  rw [hg0, h2, andXorC_eval, show andXorC.outputs 0 = .gate g1 from rfl, hM1, Bool.not_xor]
  congr 1
  generalize (x 0 && x 1) = a
  generalize x 2 = b
  generalize (P.wireMask (.gate g0.val)).secret = c
  generalize (P.wireMask (.input 2)).secret = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Exact forging set for `witnessForged`: on every input `x`, it accepts a wrong output iff
`ΔB = 0`. -/
theorem witnessForged_event_eq {F : Type*} [Ring F] [DecidableEq F] [CharP F 2]
    (P : Preproc andXorC F) (hP : P.Valid) (x : Fin 3 → Bool) :
    {ΔB : F | ∃ y,
        eval andXorC witnessHash (P.rekeyB ΔB) (witnessForged P) (inputLabels P x) x = some y ∧
        y ≠ andXorC.eval HalfGates.interpretation x} = {0} := by
  set g0 : AndGate andXorC := ⟨⟨0, by decide⟩, rfl⟩
  set z0 := x 0 ^^ (P.wireMask (.input 0)).secret
  set z1 := x 1 ^^ (P.wireMask (.input 1)).secret
  set rowBit0 := P.andRowAuthBit g0 z0 z1
  have h0 : (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
      (HalfGates.left andXorC g0.val)).maskedBit = z0 := by
    rw [show HalfGates.left andXorC g0.val = .input 0 from rfl, witnessTrace_input]
    rfl
  have h1 : (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
      (HalfGates.right andXorC g0.val)).maskedBit = z1 := by
    rw [show HalfGates.right andXorC g0.val = .input 1 from rfl, witnessTrace_input]
    rfl
  have hflip0 : (!rowBit0.rA) ≠ rowBit0.rA := by cases rowBit0.rA <;> decide
  ext ΔB
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, heval, _⟩
    obtain ⟨_, hgates, _, _⟩ :=
      (eval_rekeyB_eq_some_iff andXorC witnessHash P (witnessForged P) (inputLabels P x) x ΔB y).mp
        heval
    have hchk := hgates g0
    dsimp only at hchk
    rw [h0, h1, witnessTrace_gate0_dec] at hchk
    exact ((Opening.verifies_rekeyB_forge_iff hflip0).mp hchk).trans
      (CharTwo.add_self_eq_zero rowBit0.macA)
  · rintro rfl
    refine ⟨fun o => !(andXorC.eval HalfGates.interpretation x o), ?_, fun h => ?_⟩
    · rw [eval_rekeyB_eq_some_iff]
      refine ⟨fun i => (AuthBit.rekeyB_valid (hP.wireMask_valid (.input i)) 0).macA_eq,
        fun g => ?_,
        fun o => (AuthBit.rekeyB_valid (hP.wireMask_valid (andXorC.outputs o)) 0).macA_eq,
        fun o => ?_⟩
      · have hg : g = g0 := by
          rcases g with ⟨g, hand⟩
          fin_cases g
          · rfl
          · cases hand
        subst hg
        dsimp only
        rw [h0, h1, witnessTrace_gate0_dec]
        simp [Opening.verifies, AuthBit.rekeyB, g0, z0, z1]
      · obtain rfl : o = 0 := Subsingleton.elim o 0
        rw [witnessTrace_output_flipped P hP x]
        simp [witnessForged, garble, AuthBit.openA, AuthBit.secret]
    · have h0' := congrFun h 0
      cases hval : andXorC.eval HalfGates.interpretation x 0 <;> simp [hval] at h0'

/-! ### Non-Vacuity and Tightness Witness over `GaloisField 2 4` (`|F| = 16`) -/

/-- **Non-vacuity and tightness witness over `GaloisField 2 4`** (`|F| = 16`, `CharP F 2`):
verifies `|F| = 16`, `CharP F 2`, `eval_correct` on all inputs of `(x₀ ∧ x₁) ⊕ x₂`, universal
malicious-garbler soundness `≤ 1 / 16`, exact single-bit IT-MAC forgery `= 1 / 16`, and exact
garbled-circuit forgery tightness `= 1 / 16`. -/
theorem witness_wrk17_gf16 :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
    let _ : DecidableEq (GaloisField 2 4) := Classical.decEq (GaloisField 2 4)
    Fintype.card (GaloisField 2 4) = 16 ∧
    CharP (GaloisField 2 4) 2 ∧
    (∀ x : Fin 3 → Bool,
      eval andXorC witnessHash (witnessPreproc (F := GaloisField 2 4) 1)
        (garble andXorC witnessHash (witnessPreproc (F := GaloisField 2 4) 1))
        (inputLabels (witnessPreproc (F := GaloisField 2 4) 1) x) x =
      some ![((x 0 && x 1) ^^ x 2)]) ∧
    (∀ (G : Garbled andXorC (GaloisField 2 4)) (inL : Fin 3 → GaloisField 2 4)
        (x : Fin 3 → Bool),
      (PMF.uniformOfFintype (GaloisField 2 4)).toOuterMeasure
          {ΔB : GaloisField 2 4 |
            ∃ y, eval andXorC witnessHash
                ((witnessPreproc (F := GaloisField 2 4) 1).rekeyB ΔB) G inL x = some y ∧
              y ≠ andXorC.eval HalfGates.interpretation x} ≤
        1 / (16 : ℝ≥0∞)) ∧
    ((PMF.uniformOfFintype (GaloisField 2 4)).toOuterMeasure
        {ΔB : GaloisField 2 4 |
          (0 : GaloisField 2 4) =
            (1 + (if true then ΔB else 0)) + (if false then ΔB else 0)} =
      1 / (16 : ℝ≥0∞)) ∧
    (∀ x : Fin 3 → Bool,
      (PMF.uniformOfFintype (GaloisField 2 4)).toOuterMeasure
          {ΔB : GaloisField 2 4 |
            ∃ y, eval andXorC witnessHash
                ((witnessPreproc (F := GaloisField 2 4) 1).rekeyB ΔB)
                (witnessForged (witnessPreproc (F := GaloisField 2 4) 1))
                (inputLabels (witnessPreproc (F := GaloisField 2 4) 1) x) x = some y ∧
              y ≠ andXorC.eval HalfGates.interpretation x} =
        1 / (16 : ℝ≥0∞)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  let _ : DecidableEq (GaloisField 2 4) := Classical.decEq (GaloisField 2 4)
  have hcard : Fintype.card (GaloisField 2 4) = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by norm_num)]
    norm_num
  set P := witnessPreproc (F := GaloisField 2 4) 1
  have hP : P.Valid := Preproc.mkHonest_valid andXorC 1 1 _ _ _
  refine ⟨hcard, inferInstance, fun x => ?_, fun G inL x => ?_, ?_, fun x => ?_⟩
  · rw [eval_correct andXorC witnessHash P hP x]
    congr 1
    funext o
    fin_cases o
    exact andXorC_eval x
  · simpa only [hcard, Nat.cast_ofNat] using
      eval_rekeyB_maliciousGarbler_sound_le andXorC witnessHash P hP G inL x
  · have hval : ∀ ΔB : GaloisField 2 4, (1 : GaloisField 2 4) =
        (1 + (if true then ΔB else 0)) + (if true then ΔB else 0) :=
      fun ΔB => by simp [add_assoc, CharTwo.add_self_eq_zero]
    simpa only [hcard, Nat.cast_ofNat] using
      open_forge_prob_eq (F := GaloisField 2 4) true 1
        (fun ΔB => 1 + (if true then ΔB else 0)) hval false 0 (by decide)
  · rw [witnessForged_event_eq P hP x, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, hcard, Nat.cast_ofNat, one_div]

/-! ### Deep-Chain Linear-Scaling Regression Witnesses -/

/-- Fanout-2 XOR chain program of `s` gates: gate `0` computes `x₀ ⊕ x₁`, and gate `k + 1` feeds
`gate k` into both inputs (`gate k ⊕ gate k`). -/
private def fanoutXorChainProg : (s : ℕ) → Program HalfGates.signature 2 s
  | 0 => Program.empty
  | 1 => Program.empty.gate ⟨HalfGates.Op.xor, ![Wire.input 0, Wire.input 1]⟩
  | k + 2 => (fanoutXorChainProg (k + 1)).gate
      ⟨HalfGates.Op.xor, ![Wire.gate (Fin.last k), Wire.gate (Fin.last k)]⟩

/-- Fanout-2 XOR chain of `s + 1` gates. -/
private def fanoutXorChain (s : ℕ) : Circuit HalfGates.signature 2 1 :=
  ⟨fanoutXorChainProg (s + 1), fun _ => Wire.gate (Fin.last s)⟩

/-- Linear XOR chain program of `s` gates: gate `0` computes `x₀ ⊕ x₁`, and gate `k + 1` computes
`gate k ⊕ x₁`. -/
private def linearXorChainProg : (s : ℕ) → Program HalfGates.signature 2 s
  | 0 => Program.empty
  | 1 => Program.empty.gate ⟨HalfGates.Op.xor, ![Wire.input 0, Wire.input 1]⟩
  | k + 2 => (linearXorChainProg (k + 1)).gate
      ⟨HalfGates.Op.xor, ![Wire.gate (Fin.last k), Wire.input 1]⟩

/-- Linear XOR chain of `s + 1` gates. -/
private def linearXorChain (s : ℕ) : Circuit HalfGates.signature 2 1 :=
  ⟨linearXorChainProg (s + 1), fun _ => Wire.gate (Fin.last s)⟩

/-- Multi-output fanout-2 XOR chain exposing every gate wire as an output (`m = s + 1`). -/
private def multiOutXorChain (s : ℕ) : Circuit HalfGates.signature 2 (s + 1) :=
  ⟨fanoutXorChainProg (s + 1), fun o => Wire.gate o⟩

/-- Fanout-2 AND chain program of `s` gates computing `x₀ ∧ x₁`. -/
private def fanoutAndChainProg : (s : ℕ) → Program HalfGates.signature 2 s
  | 0 => Program.empty
  | 1 => Program.empty.gate ⟨HalfGates.Op.and, ![Wire.input 0, Wire.input 1]⟩
  | k + 2 => (fanoutAndChainProg (k + 1)).gate
      ⟨HalfGates.Op.and, ![Wire.gate (Fin.last k), Wire.gate (Fin.last k)]⟩

/-- Fanout-2 AND chain of `s + 1` gates computing `x₀ ∧ x₁`. -/
private def fanoutAndChain (s : ℕ) : Circuit HalfGates.signature 2 1 :=
  ⟨fanoutAndChainProg (s + 1), fun _ => Wire.gate (Fin.last s)⟩

/-- Synthetic `O(1)` all-zero preprocessing for isolating `eval` and `trace` from `mkHonest`. -/
private def zeroPreproc {n m : ℕ} (C : Circuit HalfGates.signature n m) : Preproc C (ZMod 2) where
  ΔA := 1
  ΔB := 1
  L0 := fun _ => 0
  wireMask := fun _ => AuthBit.zero
  andProd := fun _ => AuthBit.zero

/-- Concrete zero hash oracle over `ZMod 2` for deep-chain regression tests. -/
private def zeroHash (s : ℕ) : Hash s (ZMod 2) :=
  fun _ _ _ _ _ => ⟨false, 0, 0⟩

/-- Concrete honest preprocessing for any 2-input deep chain over `ZMod 2`. -/
private def deepPreproc {m : ℕ} (C : Circuit HalfGates.signature 2 m) (ΔB : ZMod 2) :
    Preproc C (ZMod 2) :=
  Preproc.mkHonest C 1 ΔB
    (fun w => if w.toNat = 0 then 1 else 0)
    (fun w => ⟨decide (w.toNat = 0), decide (w.toNat % 3 = 2), 1, 0⟩)
    (fun _ => ⟨true, 1, 0⟩)

-- `Preproc.mkHonest` computes wire zero-labels and masks directly on a 14-gate fanout-2 XOR chain
-- and a 14-gate linear XOR chain (formerly exponential in gate count).
example :
    let C := fanoutXorChain 13
    let P := deepPreproc C 1
    P.L0 (.input 0) = 1 ∧
    P.L0 (.gate ⟨0, by decide⟩) = 1 ∧
    P.L0 (C.outputs 0) = 0 ∧
    (P.wireMask (.gate ⟨0, by decide⟩)).secret = true ∧
    (P.wireMask (C.outputs 0)).secret = false := by
  decide

example :
    let C := linearXorChain 13
    let P := deepPreproc C 1
    P.L0 (C.outputs 0) = 1 ∧
    (P.wireMask (C.outputs 0)).secret = true := by
  decide

-- Isolated from `mkHonest` via `zeroPreproc`, `eval` and `trace` compute directly on a 14-gate
-- fanout-2 XOR chain and a 14-gate linear XOR chain (formerly exponential in gate count).
example : ∀ x : Fin 2 → Bool,
    let C := fanoutXorChain 13
    let P := zeroPreproc C
    let H := zeroHash C.size
    let G := garble C H P
    eval C H P G (inputLabels P x) x = some ![false] ∧
    (trace C H P G (inputLabels P x) x (C.outputs 0)).maskedBit = false := by
  decide

example : ∀ x : Fin 2 → Bool,
    let C := linearXorChain 13
    let P := zeroPreproc C
    let H := zeroHash C.size
    let G := garble C H P
    eval C H P G (inputLabels P x) x = some ![x 0] ∧
    (trace C H P G (inputLabels P x) x (C.outputs 0)).maskedBit = x 0 := by
  decide

-- Combined end-to-end checks (`mkHonest` + `garble` + `eval`) on a 14-gate fanout-2 XOR chain, a
-- 14-gate linear XOR chain, a 12-output XOR chain, and a 10-gate fanout-2 AND chain (including
-- abort when `ΔB = 1` and forgery when `ΔB = 0` at the last gate).
example : ∀ x : Fin 2 → Bool,
    let C := fanoutXorChain 13
    let P := deepPreproc C 1
    let H := zeroHash C.size
    eval C H P (garble C H P) (inputLabels P x) x = some ![false] := by
  decide

example : ∀ x : Fin 2 → Bool,
    let C := linearXorChain 13
    let P := deepPreproc C 1
    let H := zeroHash C.size
    eval C H P (garble C H P) (inputLabels P x) x = some ![x 0] := by
  decide

example : ∀ x : Fin 2 → Bool,
    let C := multiOutXorChain 11
    let P := deepPreproc C 1
    let H := zeroHash C.size
    eval C H P (garble C H P) (inputLabels P x) x =
      some (fun o => if o.val = 0 then x 0 ^^ x 1 else false) := by
  decide

example : ∀ x : Fin 2 → Bool,
    let C := fanoutAndChain 9
    let P := deepPreproc C 1
    let H := zeroHash C.size
    let G := garble C H P
    let Gbad : Garbled C (ZMod 2) :=
      { G with
        table := fun g α β =>
          let row := G.table g α β
          if g.val.val = 9 then { row with bit := !row.bit } else row }
    eval C H P G (inputLabels P x) x = some ![x 0 && x 1] ∧
    eval C H P Gbad (inputLabels P x) x = none ∧
    eval C H (P.rekeyB 0) Gbad (inputLabels P x) x = some ![!(x 0 && x 1)] := by
  decide

end CslibFrontierTests.GarblingWRK17
