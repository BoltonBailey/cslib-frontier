/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.WitnessVerifier
import CslibFrontier.Computability.Complexity.Classes.P.Finite

/-!
# Tests for fine `NTIME` hierarchy, pointwise universal simulation, and `ACC⁰` witness verifier

Concrete and non-vacuous checks for:
* `CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime`;
* `CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation`;
* `CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.WitnessVerifier`.

Covers model boundaries including:
* unconditional positive instantiation of `exists_circuit_of_circuitEval_circuits` on `xorCircuit`
  via `P ⊆ P/poly`, conditional per-language instantiation from `P ⊆ ACC⁰`, and a counting
  refutation (`not_uniform_P_circuits_sq`) showing that a language-independent `N ^ 2` size bound
  over all `L ∈ P encBits` is unconditionally false over `AC⁰[2]`;
* valid satisfying `ACC⁰` witness circuit (`Unbounded.decodeExtCircuit = some`, verifier UNSAT);
* valid non-satisfying `ACC⁰` witness circuit (verifier SAT);
* malformed/empty certificate bit string (`Unbounded.decodeExtCircuit = none`, verifier SAT);
* depth-exceeding semantically satisfying `ACC⁰` witness circuit (`depth > d`,
  `Unbounded.decodeExtCircuit = none`, verifier SAT);
* non-vacuous instantiation of `smallACC0WitnessLanguage_mem_NTIME_of_acc0SAT` and a satisfying
  instance of `CheckedACC0Decoders` for `checkedACC0WitnessLanguage_mem_NTIME_of_acc0SAT`;
* the certificate check of `checkedACC0WitnessLanguage`: with a decoder that has a small
  satisfying witness, a word is rejected under the satisfiable constant-`true` check circuit and
  accepted under the unsatisfiable constant-`false` one.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.SymAnd.ACC0.WitnessVerifier

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
  Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Fine nondeterministic exponential time hierarchy -/

example : FineExpLazyDiagonal.certLen 1 4 = 2 := by decide
example : FineExpLazyDiagonal.horizon 2 3 = 32 := by decide

/-! ### 2. Pointwise universal simulation (Lemma 5.1 hardwiring step) -/

/-- Two-input De Morgan XOR circuit. -/
def xorCircuit : Circuit Boolean.signature 2 1 :=
  (Formula.xor (.input 0) (.input 1)).toCircuit

theorem xorCircuit_eval_tf : xorCircuit.eval Boolean.interpretation ![true, false] 0 = true := by
  simp [xorCircuit, Formula.eval_toCircuit, Formula.eval_xor]

theorem xorCircuit_eval_tt : xorCircuit.eval Boolean.interpretation ![true, true] 0 = false := by
  simp [xorCircuit, Formula.eval_toCircuit, Formula.eval_xor]

/-- `circuitEvalLanguage` accepts `evalPrefix xorCircuit ++ [true, false]` and rejects
`evalPrefix xorCircuit ++ [true, true]`. -/
theorem circuitEvalLanguage_xor_boundaries :
    evalPrefix xorCircuit ++ [true, false] ∈ circuitEvalLanguage ∧
    evalPrefix xorCircuit ++ [true, true] ∉ circuitEvalLanguage := by
  constructor
  · have h := (mem_circuitEvalLanguage_evalPrefix xorCircuit ![true, false]).2 xorCircuit_eval_tf
    simpa [List.ofFn_succ, List.ofFn_zero] using h
  · intro h
    have h1 : evalPrefix xorCircuit ++ List.ofFn (![true, true] : BitString 2) ∈
        circuitEvalLanguage := by
      simpa [List.ofFn_succ, List.ofFn_zero] using h
    have h2 := (mem_circuitEvalLanguage_evalPrefix xorCircuit ![true, true]).1 h1
    rw [xorCircuit_eval_tt] at h2
    exact Bool.false_ne_true h2

/-- Positive non-vacuity witness for `exists_circuit_of_circuitEval_circuits`: since
`circuitEvalLanguage ∈ P ⊆ P/poly`, mapping its De Morgan circuits through
`Unbounded.deMorganToUnbounded` unconditionally satisfies the single-language hypothesis over
`Unbounded.interpretation` and simulates the concrete `xorCircuit` with exact evaluation, depth,
size, and `O((C.size + 1) log₂(n + C.size + 2))` prefix-length bounds. -/
theorem universalSimulation_xor_unconditional :
    ∃ (p : ℕ → ℕ) (C' : Circuit Unbounded.signature 2 1),
      PolynomiallyBounded p ∧
      C'.eval Unbounded.interpretation ![true, false] 0 = true ∧
      C'.eval Unbounded.interpretation ![true, true] 0 = false ∧
      C'.depth ≤ p ((evalPrefix xorCircuit).length + 2) + 1 ∧
      C'.size ≤ p ((evalPrefix xorCircuit).length + 2) + 2 ∧
      (evalPrefix xorCircuit).length + 2 ≤
        2 + 124 * (xorCircuit.size + 1) * (Nat.log 2 (2 + xorCircuit.size + 1) + 1) := by
  obtain ⟨D, p, hp, hD⟩ := mem_PPoly_iff_exists_circuits.1
    (mem_PPolyOn_encBits_iff.1 (P_subset_PPolyOn circuitEvalLanguage_mem_P))
  have hU : ∀ N, ∃ U : Circuit Unbounded.signature N 1,
      U.Computes Unbounded.interpretation (single (circuitEvalLanguage.slice N)) ∧
      U.depth ≤ p N ∧ U.size ≤ p N := fun N =>
    let ⟨hsz, hc⟩ := hD N
    ⟨(D N).mapOp Unbounded.deMorganToUnbounded, hc.mapOp,
      by simpa only [Circuit.depth_mapOp] using (D N).depth_le_size.trans hsz,
      by simpa only [Circuit.size_mapOp] using hsz⟩
  obtain ⟨C', hC'c, hC'd, hC's, hNle⟩ :=
    exists_circuit_of_circuitEval_circuits (Signature.Hom.id _) hU xorCircuit
  exact ⟨p, C', hp,
    (congrFun (hC'c ![true, false]) 0).trans xorCircuit_eval_tf,
    (congrFun (hC'c ![true, true]) 0).trans xorCircuit_eval_tt, hC'd, hC's, hNle⟩

/-- Positive instantiation from `P ⊆ ACC⁰`: `circuitEvalLanguage_mem_P` supplies per-language
modulus `m ≥ 2`, constant depth `d`, and polynomial size bound `s` for `circuitEvalLanguage`,
from which `exists_circuit_of_circuitEval_circuits` produces an `AC⁰[m]` circuit simulating
`xorCircuit` at depth `≤ d + 1` and size `≤ s ((evalPrefix xorCircuit).length + 2) + 2`. -/
theorem universalSimulation_xor_of_P_subset_ACC0
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ ACC0) :
    ∃ (m d : ℕ) (s : ℕ → ℕ) (C' : Circuit Unbounded.extSignature 2 1),
      2 ≤ m ∧ PolynomiallyBounded s ∧
      C'.eval (Unbounded.extInterpretation (modGate m)) ![true, false] 0 = true ∧
      C'.eval (Unbounded.extInterpretation (modGate m)) ![true, true] 0 = false ∧
      C'.depth ≤ d + 1 ∧
      C'.size ≤ s ((evalPrefix xorCircuit).length + 2) + 2 ∧
      (evalPrefix xorCircuit).length + 2 ≤
        2 + 124 * (xorCircuit.size + 1) * (Nat.log 2 (2 + xorCircuit.size + 1) + 1) := by
  obtain ⟨m, hm, hEval⟩ := mem_ACC0_iff.1 (hP circuitEvalLanguage circuitEvalLanguage_mem_P)
  obtain ⟨d, s, hs, hU⟩ := ConstDepth.mem_iff.1 hEval
  obtain ⟨C', hC'c, hC'd, hC's, hNle⟩ :=
    exists_circuit_of_circuitEval_circuits (d := fun _ => d) Unbounded.toExt hU xorCircuit
  exact ⟨m, d, s, C', hm, hs,
    (congrFun (hC'c ![true, false]) 0).trans xorCircuit_eval_tf,
    (congrFun (hC'c ![true, true]) 0).trans xorCircuit_eval_tt, hC'd, hC's, hNle⟩

private theorem not_injective_of_card_pow_lt {N B k : ℕ}
    (hB : B + 1 ≤ 2 ^ k) (hk : k + 2 ^ k < 2 ^ N)
    (φ : (BitString N → Bool) → Fin (B + 1) × BitString B) (hφ : Function.Injective φ) :
    False := by
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hcard
  have hmul : (B + 1) * 2 ^ B ≤ 2 ^ (k + 2 ^ k) :=
    (Nat.mul_le_mul hB (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_of_succ_le hB))).trans_eq
      (pow_add 2 k (2 ^ k)).symm
  exact not_lt_of_ge (hcard.trans hmul) (Nat.pow_lt_pow_right Nat.one_lt_two hk)

/-- Negative witness: quantifying over all `L ∈ P encBits` with a single language-independent
polynomial size bound `S N = N ^ 2` is unconditionally false over `AC⁰[2]` for every depth bound
`d : ℕ → ℕ`. Every finite language belongs to `P encBits` (`Set.Finite.mem_P`), so all
`2 ^ (2 ^ 40)` Boolean functions on `40` bits would require `AC⁰[2]` circuits of size at most
`1600`, contradicting the code-length bound `Unbounded.exists_length_encCode_le`. -/
theorem not_uniform_P_circuits_sq (d : ℕ → ℕ) :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits →
      ∀ N, ∃ U : Circuit Unbounded.extSignature N 1,
        U.Computes (Unbounded.extInterpretation (modGate 2)) (single (L.slice N)) ∧
        U.depth ≤ d N ∧ U.size ≤ N ^ 2 := by
  intro hP
  let B : ℕ := 32 * (2 * (40 + 40 ^ 2) + 1) * (40 + 40 ^ 2 + 1) * (40 ^ 2 + 1 + 1)
  have hcode : ∀ g : BitString 40 → Bool,
      ∃ C' : Circuit Unbounded.extSignature 40 1,
        C'.Computes (Unbounded.extInterpretation (modGate 2)) (single g) ∧
        (Circuit.encCode Unbounded.encExtOp C'.code).length ≤ B := by
    intro g
    let L : Language Bool := Set.image (List.ofFn (n := 40)) {x : BitString 40 | g x = true}
    have hLP : (L : Set (List Bool)) ∈ P encBits := ((Set.toFinite _).image _).mem_P
    have hslice : L.slice 40 = g := by
      funext x
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
      exact ⟨fun ⟨y, hy, hEq⟩ => List.ofFn_injective hEq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    obtain ⟨U, hUc, -, hUs⟩ := hP L hLP 40
    obtain ⟨C', hC'e, -, -, hC'l⟩ := Unbounded.exists_length_encCode_le (q := 2) (by decide) U
    refine ⟨C', fun x => (congrFun hC'e x).trans (by simpa only [hslice] using hUc x),
      hC'l.trans ?_⟩
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 32 (by omega)) (by omega)) (by omega)
  choose C' hC'c hC'l using hcode
  let φ : (BitString 40 → Bool) → Fin (B + 1) × BitString B := fun g =>
    let w := Circuit.encCode Unbounded.encExtOp (C' g).code
    (⟨w.length, Nat.lt_succ_of_le (hC'l g)⟩, BitString.ofList B w)
  have hφ : Function.Injective φ := by
    intro g₁ g₂ hEq
    have hlen : (Circuit.encCode Unbounded.encExtOp (C' g₁).code).length =
        (Circuit.encCode Unbounded.encExtOp (C' g₂).code).length :=
      congrArg (fun p => p.1.val) hEq
    have hbits : BitString.ofList B (Circuit.encCode Unbounded.encExtOp (C' g₁).code) =
        BitString.ofList B (Circuit.encCode Unbounded.encExtOp (C' g₂).code) :=
      congrArg Prod.snd hEq
    have hrec (w : List Bool) (hw : w.length ≤ B) :
        (List.ofFn (BitString.ofList B w)).take w.length = w := by
      simpa only [BitString.ofFn_ofList rfl] using
        BitString.take_ofFn_ofList hw (BitString.ofList w.length w)
    have hw : Circuit.encCode Unbounded.encExtOp (C' g₁).code =
        Circuit.encCode Unbounded.encExtOp (C' g₂).code := by
      rw [← hrec _ (hC'l g₁), ← hrec _ (hC'l g₂), hlen, hbits]
    have hCeq : C' g₁ = C' g₂ := Circuit.code_injective ((Circuit.encCode _).injective hw)
    funext x
    have h1 := congrFun (hC'c g₁ x) 0
    have h2 := congrFun (hC'c g₂ x) 0
    rw [hCeq] at h1
    exact h1.symm.trans h2
  exact not_injective_of_card_pow_lt (k := 39) (by omega) (by omega) φ hφ

/-! ### 3. `ACC⁰` witness verifier and model boundaries -/

/-- Concrete depth-1 `ACC⁰[2]` succinct 3-CNF decoder (`q = 1, r = 1`): every clause is
`(var ![false] = true) ∨ (var ![false] = true) ∨ (var ![false] = true)`. -/
def testDecoder : Circuit Unbounded.extSignature 1 (3 * (1 + 1)) :=
  let p1 : Program Unbounded.extSignature 1 1 :=
    Program.gate Program.empty ⟨.ac (.or 0), Fin.elim0⟩
  let p2 : Program Unbounded.extSignature 1 2 :=
    Program.gate p1 ⟨.ac (.and 0), Fin.elim0⟩
  ⟨p2, fun i => if i.val % 2 = 0 then Wire.gate 0 else Wire.gate 1⟩

/-- Valid depth-1 satisfying witness circuit computing constant `true`. -/
def testWitnessTrue : Circuit Unbounded.extSignature 1 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 0)) Fin.elim0

/-- Valid depth-1 non-satisfying witness circuit computing constant `false`. -/
def testWitnessFalse : Circuit Unbounded.extSignature 1 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 0)) Fin.elim0

/-- Valid depth-2 satisfying witness circuit computing `¬false = true`, exceeding depth cap `1`. -/
def testWitnessDeep : Circuit Unbounded.extSignature 1 1 :=
  let p1 : Program Unbounded.extSignature 1 1 :=
    Program.gate Program.empty ⟨.ac (.or 0), Fin.elim0⟩
  let p2 : Program Unbounded.extSignature 1 2 :=
    Program.gate p1 ⟨.ac .not, fun _ => Wire.gate 0⟩
  ⟨p2, fun _ => Wire.gate ⟨1, by decide⟩⟩

theorem depth_testDecoder : testDecoder.depth ≤ 1 := by
  have h : testDecoder.depthWith 1 ≤ 1 := by
    rw [Circuit.depthWith_le_iff]
    intro j
    dsimp only [testDecoder]
    split_ifs with hmod
    · change (Program.gate
          (Program.gate (Program.empty : Program Unbounded.extSignature 1 0)
            ⟨Unbounded.ExtOp.ac (.or 0), Fin.elim0⟩)
          ⟨Unbounded.ExtOp.ac (.and 0), Fin.elim0⟩).depthsWith 1 (Fin.castSucc (Fin.last 0)) ≤ 1
      rw [Program.depthsWith_gate_castSucc, Program.depthsWith_gate_last]
      rfl
    · change (Program.gate
          (Program.gate (Program.empty : Program Unbounded.extSignature 1 0)
            ⟨Unbounded.ExtOp.ac (.or 0), Fin.elim0⟩)
          ⟨Unbounded.ExtOp.ac (.and 0), Fin.elim0⟩).depthsWith 1 (Fin.last 1) ≤ 1
      rw [Program.depthsWith_gate_last]
      rfl
  simpa only [Circuit.depthWith_one] using h

theorem depth_testWitnessTrue : testWitnessTrue.depth ≤ 1 := by
  simp [testWitnessTrue, Circuit.depth_oneGate]

theorem depth_testWitnessDeep : 1 < testWitnessDeep.depth := by
  have h : testWitnessDeep.depthWith 1 = 2 := by
    change (Fin.foldl 1 (fun acc j => max acc _) 0) = 2
    rw [Fin.foldl_succ, Fin.foldl_zero, Nat.zero_max]
    change (Program.gate
      (Program.gate (Program.empty : Program Unbounded.extSignature 1 0)
        ⟨Unbounded.ExtOp.ac (.or 0), Fin.elim0⟩)
      ⟨Unbounded.ExtOp.ac .not, fun _ => Wire.gate 0⟩).depthsWith 1 (Fin.last 1) = 2
    rw [Program.depthsWith_gate_last]
    rfl
  rw [Circuit.depthWith_one] at h
  omega

private theorem eval_testDecoder_sign (x : BitString 1) (j : Fin 3) :
    testDecoder.eval (Unbounded.extInterpretation (modGate 2)) x
      (SuccinctVerifier.signWire 1 j) = true := by
  fin_cases j
  all_goals
    change (Program.gate
      (Program.gate (Program.empty : Program Unbounded.extSignature 1 0)
        ⟨Unbounded.ExtOp.ac (.or 0), Fin.elim0⟩)
      ⟨Unbounded.ExtOp.ac (.and 0), Fin.elim0⟩).trace
      (Unbounded.extInterpretation (modGate 2)) x (Wire.gate (Fin.last 1)) = true
    rw [Program.trace_gate_last]
    rfl

/-- The depth-1 witness `testWitnessTrue` satisfies every clause of `testDecoder`. -/
private theorem testWitnessTrue_satisfies : (toCNFExt 2 testDecoder).eval
    (fun y => testWitnessTrue.eval (Unbounded.extInterpretation (modGate 2)) y 0) = true := by
  rw [eval_toCNFExt_eq_true_iff]
  intro x
  rw [Cslib.Logic.PL.Clause.eval_eq_true_iff]
  refine ⟨_, List.mem_ofFn.mpr ⟨0, rfl⟩, ?_⟩
  rw [eval_testDecoder_sign x 0]
  simp only [testWitnessTrue, Circuit.eval_oneGate]
  exact decide_eq_true fun j => j.elim0

/-- Boundary 1: valid satisfying depth-1 witness passes verification (`badClauseExt` and
`certificateCircuitExt` are both unsatisfiable). -/
theorem valid_satisfying_witness_passes :
    let w := delimit (Circuit.encCode Unbounded.encExtOp testWitnessTrue.code)
    Unbounded.decodeExtCircuit 1 1 1 w = some testWitnessTrue ∧
    ⟨1, badClauseExt testDecoder testWitnessTrue⟩ ∉
      SignatureCircuitSAT (Unbounded.extInterpretation (modGate 2)) ∧
    ⟨1, certificateCircuitExt testDecoder 1 w⟩ ∉
      SignatureCircuitSAT (Unbounded.extInterpretation (modGate 2)) := by
  have hdec : Unbounded.decodeExtCircuit 1 1 1
      (delimit (Circuit.encCode Unbounded.encExtOp testWitnessTrue.code)) =
      some testWitnessTrue := by
    simpa only [List.append_nil] using
      Unbounded.decodeExtCircuit_delimit_append testWitnessTrue depth_testWitnessTrue []
  have hsat := testWitnessTrue_satisfies
  refine ⟨hdec, (not_mem_SignatureCircuitSAT_badClauseExt_iff 2 testDecoder testWitnessTrue).2 hsat,
    (not_mem_SignatureCircuitSAT_certificateCircuitExt_iff 2 testDecoder 1 _).2
      ⟨testWitnessTrue, hdec, hsat⟩⟩

/-- Boundary 2: valid non-satisfying witness fails verification (`badClauseExt` is satisfiable). -/
theorem valid_nonsatisfying_witness_fails :
    ⟨1, badClauseExt testDecoder testWitnessFalse⟩ ∈
      SignatureCircuitSAT (Unbounded.extInterpretation (modGate 2)) := by
  by_contra h
  have hsat := (not_mem_SignatureCircuitSAT_badClauseExt_iff 2 testDecoder testWitnessFalse).1 h
  rw [eval_toCNFExt_eq_true_iff] at hsat
  have hcl := hsat (fun _ => false)
  rw [Cslib.Logic.PL.Clause.eval_eq_true_iff] at hcl
  obtain ⟨l, hl, hev⟩ := hcl
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
  rw [eval_testDecoder_sign _ j] at hev
  simp [testWitnessFalse, Circuit.eval_oneGate, Unbounded.extInterpretation,
    Unbounded.interpretation] at hev

/-- Boundary 3: malformed/empty certificate is rejected (`Unbounded.decodeExtCircuit = none`,
`certificateCircuitExt` is satisfiable). -/
theorem malformed_certificate_rejected :
    Unbounded.decodeExtCircuit 1 1 1 [] = none ∧
    ⟨1, certificateCircuitExt testDecoder 1 []⟩ ∈
      SignatureCircuitSAT (Unbounded.extInterpretation (modGate 2)) := by
  refine ⟨Unbounded.decodeExtCircuit_nil 1 1 1, ?_⟩
  by_contra h
  obtain ⟨W, hdec, _⟩ :=
    (not_mem_SignatureCircuitSAT_certificateCircuitExt_iff 2 testDecoder 1 []).1 h
  rw [Unbounded.decodeExtCircuit_nil] at hdec
  cases hdec

/-- Boundary 4: a depth-2 witness circuit is rejected at depth cap `1` even though it computes
a satisfying assignment (`Unbounded.decodeExtCircuit = none`,
`certificateCircuitExt` is satisfiable). -/
theorem depth_exceeding_witness_rejected :
    let w := delimit (Circuit.encCode Unbounded.encExtOp testWitnessDeep.code)
    Unbounded.decodeExtCircuit 1 1 1 w = none ∧
    ⟨1, certificateCircuitExt testDecoder 1 w⟩ ∈
      SignatureCircuitSAT (Unbounded.extInterpretation (modGate 2)) := by
  have hdec : Unbounded.decodeExtCircuit 1 1 1
      (delimit (Circuit.encCode Unbounded.encExtOp testWitnessDeep.code)) = none := by
    simpa only [List.append_nil] using
      Unbounded.decodeExtCircuit_eq_none_of_depth_gt testWitnessDeep depth_testWitnessDeep []
  refine ⟨hdec, ?_⟩
  by_contra h
  obtain ⟨W, hdec', _⟩ :=
    (not_mem_SignatureCircuitSAT_certificateCircuitExt_iff 2 testDecoder 1 _).1 h
  rw [hdec] at hdec'
  cases hdec'

/-- Non-vacuous instantiation of `smallACC0WitnessLanguage_mem_NTIME_of_acc0SAT` on the concrete
depth-1 `ACC⁰[2]` decoder family `fun _ => testDecoder`. -/
theorem nonvacuous_smallACC0WitnessLanguage_mem_NTIME :
    ∃ (r_w : ℕ) (δ c₀ : ℝ), 0 < r_w ∧ 0 < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      smallACC0WitnessLanguage 2 1 (fun _ : List Bool => testDecoder)
        (fun x => 2 ^ Nat.nthRoot r_w x.length) ∈
        NTIME encBits fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊ := by
  obtain ⟨r_w, δ, c₀, hrw, hδ, hδ1, hc₀, hsim⟩ :=
    smallACC0WitnessLanguage_mem_NTIME_of_acc0SAT 1 1 (m := 2) (by decide)
  exact ⟨r_w, δ, c₀, hrw, hδ, hδ1, hc₀,
    hsim (fun _ => testDecoder) 1 (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const testDecoder.code) (fun _ => depth_testDecoder)
      (fun x => by omega)⟩

/-- A satisfying instance of `CheckedACC0Decoders`: a certificate of length `1`, the constant
`false` check circuit and the decoder `testDecoder`. -/
def testCheckedDecoders :
    CheckedACC0Decoders 1 1 (fun _ => 1) (fun _ => 1) fun _ => 3 * (1 + 1) where
  certLength _ := 1
  slack := 1
  degree := 1
  check _ := Unbounded.constCircuit Unbounded.toExt false
  decoder _ := testDecoder
  certLength_polyTime := ComputableInPolyTime.const 1
  certLength_le _ := Nat.one_le_two_pow
  check_polyTime := ComputableInPolyTime.const _
  decoder_polyTime := ComputableInPolyTime.const _
  depth_check_le _ := Unbounded.depth_constCircuit_le false
  depth_decoder_le _ := depth_testDecoder

/-- Non-vacuous instantiation of `checkedACC0WitnessLanguage_mem_NTIME_of_acc0SAT` on
`testCheckedDecoders`. -/
theorem nonvacuous_checkedACC0WitnessLanguage_mem_NTIME :
    ∃ (r_w : ℕ) (δ c₀ : ℝ), 0 < r_w ∧ 0 < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      checkedACC0WitnessLanguage 2 1 (q₁ := fun _ => 1) (q := fun _ => 1) (r := fun _ => 1)
        testCheckedDecoders.check testCheckedDecoders.decoder testCheckedDecoders.certLength
        (fun x => 2 ^ Nat.nthRoot r_w x.length) ∈
        NTIME encBits fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊ := by
  obtain ⟨r_w, δ, c₀, hrw, hδ, hδ1, hc₀, hsim⟩ :=
    checkedACC0WitnessLanguage_mem_NTIME_of_acc0SAT 1 1 1 (m := 2) (by decide)
  exact ⟨r_w, δ, c₀, hrw, hδ, hδ1, hc₀,
    hsim (r := fun _ => 1) testCheckedDecoders 1 (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1) (fun x => by omega)
      (fun x => by omega)⟩

/-- **The certificate check rejects.** Under the satisfiable constant-`true` check circuit no
certificate passes, so every word is rejected, although the decoder `testDecoder` has the small
satisfying witness `testWitnessTrue`. -/
theorem checked_rejection_of_satisfiable_check (L : List Bool → ℕ) (x : List Bool) :
    x ∉ checkedACC0WitnessLanguage 2 1 (q₁ := fun _ => 1) (q := fun _ => 1) (r := fun _ => 1)
      (fun _ => Unbounded.constCircuit Unbounded.toExt true) (fun _ => testDecoder) (fun _ => 1)
      L := by
  rintro ⟨e, -, hC, -⟩
  apply hC
  rw [mem_SignatureCircuitSAT]
  exact ⟨fun _ => false, Unbounded.eval_constCircuit _ _ _⟩

/-- **The certificate check accepts.** Under the unsatisfiable constant-`false` check circuit the
same word is accepted once the budget covers the code of `testWitnessTrue`. -/
theorem checked_acceptance_of_unsatisfiable_check (x : List Bool) :
    x ∈ checkedACC0WitnessLanguage 2 1 (q₁ := fun _ => 1) (q := fun _ => 1) (r := fun _ => 1)
      (fun _ => Unbounded.constCircuit Unbounded.toExt false) (fun _ => testDecoder) (fun _ => 1)
      (fun _ => (Circuit.encCode Unbounded.encExtOp testWitnessTrue.code).length) := by
  refine ⟨[false], rfl, fun h => ?_, testWitnessTrue, depth_testWitnessTrue, le_rfl,
    testWitnessTrue_satisfies⟩
  rw [mem_SignatureCircuitSAT] at h
  obtain ⟨y, hy⟩ := h
  rw [Unbounded.eval_constCircuit] at hy
  exact Bool.false_ne_true hy

end CslibFrontierTests.Computability.Circuit.Boolean.SymAnd.ACC0.WitnessVerifier
