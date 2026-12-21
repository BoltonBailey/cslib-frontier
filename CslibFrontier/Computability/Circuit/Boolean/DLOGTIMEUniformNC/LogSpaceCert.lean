/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DLOGTIMEUniformNC.Compiler
public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.Space

/-!
# Logspace uniformity certificate for the shared power-of-2 `TCⁱ` / `ACⁱ[q]` compiler

Certifies `Cslib.Circuits.Boolean.DLOGTIMEUniformNC.compiledCircuit` directly in deterministic
logarithmic space at block parameter
`r = logSpaceParam C n = max 3 (Nat.size ((Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1))`,
giving a single-compiler proof of the `L`-uniform depth reductions for majority and `MOD_q`
extended circuit families into `LogspaceUniformNC (i + 1)` without duplicating the
`extSignature → De Morgan` circuit compiler.

## Bounds certified

For an `L`-uniform family `C : ∀ n, Circuit Unbounded.extSignature n 1` whose binary encoding has
polynomial length `L(n) = (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length = O((n + 1)^e)`:
* `r = logSpaceParam C n = O(⌊log₂ n⌋ + 1)` satisfies `3 ≤ r`, `n + (C n).size ≤ 2 ^ r`, and
  `(C n).FanInAtMost (2 ^ r)`.
* **Size:** `totalGates mode r = 2 ^ (4 * r + 9 + mode.qPad) = O(L(n)^4)` (polynomial in `n`).
* **Depth:** `(compiledCircuit mode (C n) ...).depth ≤ blockDepth mode r * (C n).depth`,
  where `blockDepth mode r = O(r) = O(⌊log₂ n⌋ + 1)`, hence depth `O((⌊log₂ n⌋ + 1)^(i + 1))`.
* **Uniformity:** `computableInLogSpace_compiledCircuit` composes `ComputableInLogSpace.map_range`,
  `ComputableInLogSpace.getElem?'` (extracting `sourceKind` and `sourceHasEdge` from
  `Unbounded.encExtCircuit 1`), and the shared linear-workspace certificate `blockGatePow_inSpace`
  from `Compiler.lean` using `powR = 2 ^ r`.

## Main definitions

* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC.logSpaceParam`: logspace-computable block parameter
  `r = max 3 (Nat.size ((Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1))`.

## Main results

* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC.computableInLogSpace_compiledCircuit`
* `DLOGTIMEUniformNC.LogspaceUniformDepthClass_ext_subset_LogspaceUniformNC_succ`
-/

public section

namespace Cslib.Circuits.Boolean.DLOGTIMEUniformNC

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Part 1: Block-parameter bounds for `L`-uniform extended circuits -/

/-- Block parameter `r = max 3 (Nat.size ((Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1))`
for compiling an `L`-uniform extended circuit family `C`. -/
@[expose] def logSpaceParam (C : ∀ n, Circuit Unbounded.extSignature n 1) (n : ℕ) : ℕ :=
  max 3 (Nat.size ((Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1))

/-- The logspace block parameter `logSpaceParam C n` is always at least `3`. -/
theorem three_le_logSpaceParam (C : ∀ n, Circuit Unbounded.extSignature n 1) (n : ℕ) :
    3 ≤ logSpaceParam C n :=
  le_max_left 3 _

private theorem rawLen_add_one_lt_two_pow_logSpaceParam
    (C : ∀ n, Circuit Unbounded.extSignature n 1) (n : ℕ) :
    (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 < 2 ^ logSpaceParam C n :=
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right two_pos (le_max_right 3 _))

private theorem inputs_add_size_le_rawLen (C : ∀ n, Circuit Unbounded.extSignature n 1) (n : ℕ) :
    n + (C n).size ≤ (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length := by
  have hsz := Circuit.length_code_fst (C n) ▸
    length_le_length_encList (Circuit.encGate Unbounded.encExtOp) (C n).code.1
  change n + (C n).size ≤
    (encProd encUnary (Circuit.encCode Unbounded.encExtOp) (n, (C n).code)).length
  enc_len [Circuit.encCode]

private theorem inputs_add_size_le_two_pow_logSpaceParam
    (C : ∀ n, Circuit Unbounded.extSignature n 1) (n : ℕ) :
    n + (C n).size ≤ 2 ^ logSpaceParam C n :=
  (inputs_add_size_le_rawLen C n).trans
    (Nat.lt_of_succ_lt (rawLen_add_one_lt_two_pow_logSpaceParam C n)).le

/-- The source circuit size `(C n).size` is bounded by `2 ^ logSpaceParam C n`. -/
theorem size_le_two_pow_logSpaceParam (C : ∀ n, Circuit Unbounded.extSignature n 1) (n : ℕ) :
    (C n).size ≤ 2 ^ logSpaceParam C n :=
  (Nat.le_add_left _ n).trans (inputs_add_size_le_two_pow_logSpaceParam C n)

private theorem fanInAtMost_two_pow_logSpaceParam
    (C : ∀ n, Circuit Unbounded.extSignature n 1) (n : ℕ) :
    (C n).FanInAtMost (2 ^ logSpaceParam C n) := by
  refine Program.fanInAtMost_iff.mpr fun g => ?_
  have h1 := length_le_length_encList encNat ((C n).program.lines g).code.2
  have h2 := length_le_encList_of_mem (Circuit.encGate Unbounded.encExtOp)
    (show ((C n).program.lines g).code ∈ (C n).code.1 by
      rw [Circuit.code, Program.code_eq_ofFn_lines]
      exact List.mem_ofFn.mpr ⟨g, rfl⟩)
  have h3 : ((C n).program.lines g).code.2.length ≤
      (Circuit.encGate Unbounded.encExtOp ((C n).program.lines g).code).length := by
    enc_len [Circuit.encGate]
  have h4 : (encList (Circuit.encGate Unbounded.encExtOp) (C n).code.1).length ≤
      (encProd encUnary (Circuit.encCode Unbounded.encExtOp) (n, (C n).code)).length := by
    enc_len [Circuit.encCode]
  change Unbounded.extSignature.Arity ((C n).program.lines g).op ≤ _
  rw [← Line.length_code_snd]
  exact (h3.trans (h2.trans h4)).trans
    (Nat.lt_of_succ_lt (rawLen_add_one_lt_two_pow_logSpaceParam C n)).le

/-! ### Part 2: Logspace uniformity of `compiledCircuit` via `blockGatePow_inSpace` -/

private theorem length_encNat_le_of_le_raw1 (C : ∀ n, Circuit Unbounded.extSignature n 1)
    {A e n m : ℕ}
    (hraw1 : (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 ≤ (A + 1) * (n + 1) ^ e)
    (hm : m ≤ (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1) :
    (encNat m).length ≤ ((A + 1).size + 2 * e + 1) * (Nat.log2 (encUnary n).length + 1) :=
  (by simpa only [length_encNat_eq_size] using Nat.size_le_size hm :
      (encNat m).length ≤ (encNat ((Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1)).length).trans
    (by
      simpa only [encUnary_apply, List.length_replicate] using length_encNat_le_of_le_mul_pow hraw1)

private theorem exists_rawLen_add_one_poly (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hgen : ComputableInLogSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1)) :
    ∃ A e, ∀ n, (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 ≤ (A + 1) * (n + 1) ^ e := by
  obtain ⟨A, e, hlen⟩ := hgen.polyBounded_length.exists_le
  refine ⟨A, e, fun n => ?_⟩
  have h1 : (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length ≤ A * (n + 1) ^ e := by
    simpa only [encUnary_apply, List.length_replicate] using hlen n
  nlinarith [Nat.one_le_pow e (n + 1) (Nat.succ_pos n)]

private theorem getD_code_fst {n : ℕ} (C : Circuit Unbounded.extSignature n 1) (g : ℕ) :
    C.code.1[g]?.getD (.ac .not, []) =
      if hg : g < C.size then (C.program.lines ⟨g, hg⟩).code else (.ac .not, []) := by
  by_cases hg : g < C.size <;>
    simp [Circuit.code, Program.code_eq_ofFn_lines, hg]

private theorem getElem?_code_wires {n : ℕ} (C : Circuit Unbounded.extSignature n 1) (g j : ℕ) :
    (C.code.1[g]?.getD (.ac .not, [])).2[j]? =
      if hg : g < C.size then
        if hj : j < (C.program.lines ⟨g, hg⟩).op.arity then
          some ((C.program.lines ⟨g, hg⟩).wires ⟨j, hj⟩).toNat
        else none
      else none := by
  rw [getD_code_fst]
  split_ifs <;> simp [Line.code, *]

private theorem sourceKind_eq_code {n : ℕ} (C : Circuit Unbounded.extSignature n 1) (g : ℕ) :
    sourceKind C g =
      let k := (C.code.1[g]?.getD (.ac .not, [])).1.toNat
      if k = 0 then 0 else (k - 1) % 3 + 1 := by
  dsimp only [sourceKind]
  rw [getD_code_fst]
  by_cases hg : g < C.size
  · rw [dite_eq_left hg, dite_eq_left hg, Line.code]
    exact (show ∀ op : Unbounded.ExtOp, (TC0GateKind.ofExtOp op).toNat =
        if op.toNat = 0 then 0 else (op.toNat - 1) % 3 + 1 by
      rintro ((_ | _ | _) | _) <;>
        simp [Unbounded.ExtOp.toNat, TC0GateKind.ofExtOp, TC0GateKind.toNat]) _
  · rw [dite_eq_right hg, dite_eq_right hg]
    rfl

private theorem sourceHasEdge_eq_code {n : ℕ} (C : Circuit Unbounded.extSignature n 1)
    (g j v : ℕ) :
    sourceHasEdge C g j v =
      let wOpt := (C.code.1[g]?.getD (.ac .not, [])).2[j]?
      wOpt.isSome && decide (wOpt.getD 0 = v) := by
  dsimp only [sourceHasEdge]
  rw [getElem?_code_wires]
  split_ifs <;> rfl

private theorem rAndPow_inSpace :
    ComputableInSpaceWithOutput (fun m : ℕ => (max 3 m.size, 2 ^ max 3 m.size))
      encNat (encProd encNat encNat) fun m => (encNat m).length := by
  have hpow := budget_twoPow natSize (.of_le fun _ => by simp only [length_encNat_eq_size, le_rfl])
  refine (show ComputableInSpaceWithOutput
      (fun m : ℕ => (if 3 < m.size then m.size else 3, if 8 < 2 ^ m.size then 2 ^ m.size else 8))
      encNat (encProd encNat encNat) fun m => (encNat m).length by space).of_enc_eq fun m => ?_
  rw [show 2 ^ max 3 m.size = max 8 (2 ^ m.size) from
    Monotone.map_max (f := (2 ^ ·)) (fun _ _ h => Nat.pow_le_pow_right two_pos h)]
  congr 1
  ext <;> simp only [max_def] <;> split_ifs <;> omega

/-- Intermediate binary geometry extracted from `(n, idx, r, powR)` for one compiled gate index. -/
private structure GeomOut where
  n : ℕ
  r : ℕ
  powR : ℕ
  g : ℕ
  loc : ℕ
  j : ℕ
  v : ℕ

private enc_structure encGeomOut : GeomOut where
  n : encNat, r : encNat, powR : encNat, g : encNat, loc : encNat, j : encNat, v : encNat

private def geomOutOf (mode : ExtGateMode) (p : (ℕ × ℕ) × (ℕ × ℕ)) : GeomOut :=
  let n := p.1.1
  let idx := p.1.2
  let r := p.2.1
  let powR := p.2.2
  let p2 := powR * powR
  let stPow := stagePow mode powR
  let stride := 4 * stPow
  let g := idx / stride
  let loc := idx % stride
  let idx0 := loc % stPow % p2
  ⟨n, r, powR, g, loc, idx0 / powR, idx0 % powR⟩

private theorem rPow_logSpace (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hgen : ComputableInLogSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1)) :
    ComputableInLogSpace (fun n => (logSpaceParam C n, 2 ^ logSpaceParam C n))
      encUnary (encProd encNat encNat) ∧
    (∃ K, ∀ n, (encProd encNat encNat (logSpaceParam C n, 2 ^ logSpaceParam C n)).length ≤
      K * (Nat.log2 (encUnary n).length + 1)) ∧
    (∃ A e, ∀ n, (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 ≤ (A + 1) * (n + 1) ^ e ∧
      2 ^ logSpaceParam C n ≤ 16 * (A + 1) * (n + 1) ^ e) := by
  obtain ⟨A, e, hraw1_poly⟩ := exists_rawLen_add_one_poly C hgen
  have hpowR_poly (n : ℕ) : 2 ^ logSpaceParam C n ≤ 16 * (A + 1) * (n + 1) ^ e := by
    set m := (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1
    have hms : 0 < m.size := Nat.size_pos.2 (Nat.succ_pos _)
    have hpred : 2 ^ (m.size - 1) ≤ m :=
      Nat.not_lt.mp (mt Nat.size_le.2 (Nat.not_le.2 (Nat.sub_lt hms Nat.one_pos)))
    have h1 : 2 ^ m.size ≤ 2 * m := by
      rw [show 2 ^ m.size = 2 * 2 ^ (m.size - 1) by rw [← pow_succ', Nat.sub_add_cancel hms]]
      omega
    have h2 : 2 ^ logSpaceParam C n ≤ 8 * m :=
      ((Monotone.map_max (f := (2 ^ ·)) (fun _ _ h => Nat.pow_le_pow_right two_pos h)).trans_le
        (max_le_max_left 8 h1)).trans (max_le (by omega) (by omega))
    have h3 : m ≤ (A + 1) * (n + 1) ^ e := hraw1_poly n
    nlinarith
  have hraw1_log_len : ∃ K, ∀ n,
      (encNat ((Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1)).length ≤
        K * (Nat.log2 (encUnary n).length + 1) :=
    ⟨(A + 1).size + 2 * e + 1, fun n => length_encNat_le_of_le_raw1 C (hraw1_poly n) le_rfl⟩
  have hraw1_bin : ComputableInLogSpace
      (fun n => (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1) encUnary encNat :=
    ((ComputableInLogSpace.unaryAdd (ComputableInLogSpace.bitsLength.comp hgen.encoding_comp)
      (by logspace)).congr_fun fun _ => rfl).unaryToBinary
  obtain ⟨K, hK⟩ := length_log_of_inSpace
    (f := fun n => (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1)
    hraw1_log_len rAndPow_inSpace
  exact ⟨(comp_logSpace_of_length_log hraw1_bin hraw1_log_len rAndPow_inSpace).congr_fun
      fun _ => rfl,
    ⟨K, fun n => by
      dsimp only [logSpaceParam]
      exact hK n⟩,
    ⟨A, e, fun n => ⟨hraw1_poly n, hpowR_poly n⟩⟩⟩

private theorem totalGates_logSpace (mode : ExtGateMode)
    (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hrPow : ComputableInLogSpace (fun n => (logSpaceParam C n, 2 ^ logSpaceParam C n))
      encUnary (encProd encNat encNat))
    (hrPow_len : ∃ K, ∀ n,
      (encProd encNat encNat (logSpaceParam C n, 2 ^ logSpaceParam C n)).length ≤
        K * (Nat.log2 (encUnary n).length + 1))
    {A e : ℕ} (hpowR_poly : ∀ n, 2 ^ logSpaceParam C n ≤ 16 * (A + 1) * (n + 1) ^ e) :
    ComputableInLogSpace (fun n => totalGates mode (logSpaceParam C n)) encUnary encUnary := by
  refine ((comp_logSpace_of_length_log hrPow hrPow_len (by space [stagePow] :
      ComputableInSpaceWithOutput (fun q : ℕ × ℕ => q.2 * (4 * stagePow mode q.2)) _ _ _)).congr_fun
      fun _ => rfl).toUnary_of_polyBounded
    ⟨fun x => (16 * (A + 1)) ^ 4 * (4 * 2 ^ (7 + mode.qPad)) * (x + 1) ^ (4 * e),
      by fun_prop, fun n => ?_⟩
  dsimp only [totalGates, stagePow]
  rw [encUnary_apply, List.length_replicate]
  calc _ = (2 ^ logSpaceParam C n) ^ 4 * (4 * 2 ^ (7 + mode.qPad)) := by ring
    _ ≤ (16 * (A + 1) * (n + 1) ^ e) ^ 4 * (4 * 2 ^ (7 + mode.qPad)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hpowR_poly n) 4)
    _ = _ := by ring

private theorem geomFn_logSpace (mode : ExtGateMode)
    (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hrPow : ComputableInLogSpace (fun n => (logSpaceParam C n, 2 ^ logSpaceParam C n))
      encUnary (encProd encNat encNat))
    (hrPow_len : ∃ K, ∀ n,
      (encProd encNat encNat (logSpaceParam C n, 2 ^ logSpaceParam C n)).length ≤
        K * (Nat.log2 (encUnary n).length + 1)) :
    let geomFn : ℕ × ℕ → GeomOut :=
      fun p => geomOutOf mode ((p.1, p.2), (logSpaceParam C p.1, 2 ^ logSpaceParam C p.1))
    ComputableInLogSpace geomFn (encProd encUnary encUnary) encGeomOut ∧
    (∃ K, ∀ p, (encGeomOut (geomFn p)).length ≤
      K * (Nat.log2 (encProd encUnary encUnary p).length + 1)) := by
  intro geomFn
  let encP := encProd encUnary encUnary
  let encCore := encProd (encProd encNat encNat) (encProd encNat encNat)
  have hp1_bin := (ComputableInLogSpace.fst encUnary encUnary).unaryToBinary
  have hp2_bin := (ComputableInLogSpace.snd encUnary encUnary).unaryToBinary
  have hcore_len : ∃ K, ∀ p : ℕ × ℕ,
      (encCore ((p.1, p.2), (logSpaceParam C p.1, 2 ^ logSpaceParam C p.1))).length ≤
        K * (Nat.log2 (encP p).length + 1) := by
    obtain ⟨Kr, hKr⟩ := hrPow_len
    refine ⟨9 + Kr, fun p => ?_⟩
    have hfst := length_le_encProd_left encUnary encUnary p
    have hlog1 : Nat.log2 (encUnary p.1).length ≤ Nat.log2 (encP p).length := Nat.log2_mono_le hfst
    have hnL : (encNat p.1).length ≤ Nat.log2 (encP p).length + 1 :=
      length_encNat_le_log2 (by simpa only [encUnary_apply, List.length_replicate] using hfst)
    have hiL : (encNat p.2).length ≤ Nat.log2 (encP p).length + 1 :=
      length_encNat_le_log2 (by
        simpa only [encUnary_apply, List.length_replicate] using
          length_le_encProd_right encUnary encUnary p)
    have hrL := (hKr p.1).trans (Nat.mul_le_mul_left Kr (Nat.succ_le_succ hlog1))
    simp only [encCore, length_encProd] at hrL ⊢
    nlinarith
  have hin : ComputableInSpaceWithOutput (geomOutOf mode) encCore encGeomOut
      (fun x => (encCore x).length) := by space [geomOutOf, stagePow]
  exact ⟨comp_logSpace_of_length_log (by logspace) hcore_len hin,
    length_log_of_inSpace
      (f := fun p : ℕ × ℕ => ((p.1, p.2), (logSpaceParam C p.1, 2 ^ logSpaceParam C p.1)))
      hcore_len hin⟩

private theorem wireOpt_length_log (C : ∀ n, Circuit Unbounded.extSignature n 1)
    {A e : ℕ}
    (hraw1_poly : ∀ n, (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 ≤ (A + 1) * (n + 1) ^ e)
    (gFn jFn : ℕ × ℕ → ℕ) :
    ∃ K, ∀ p : ℕ × ℕ,
      (encOption encNat (((C p.1).code.1[gFn p]?.getD (.ac .not, [])).2[jFn p]?)).length ≤
        K * (Nat.log2 (encProd encUnary encUnary p).length + 1) := by
  let Kw := (A + 1).size + 2 * e + 1
  refine ⟨Kw + 2, fun p => ?_⟩
  rw [getElem?_code_wires]
  split_ifs with hg hj
  · have hw_le : (((C p.1).program.lines ⟨gFn p, hg⟩).wires ⟨jFn p, hj⟩).toNat ≤
        (Unbounded.encExtCircuit 1 ⟨p.1, C p.1⟩).length + 1 := by
      have := (((C p.1).program.lines ⟨gFn p, hg⟩).wires ⟨jFn p, hj⟩).toNat_lt
      have := inputs_add_size_le_rawLen C p.1
      omega
    have hsz := (length_encNat_le_of_le_raw1 C (hraw1_poly p.1) hw_le).trans
      (Nat.mul_le_mul_left Kw (Nat.succ_le_succ
        (Nat.log2_mono_le (length_le_encProd_left encUnary encUnary p))))
    simp only [encOption_some, List.length_cons]
    nlinarith
  all_goals simp [encOption_none]

private theorem gateFn_parts_length_log (mode : ExtGateMode)
    (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hgeom_p_len : ∃ K, ∀ p : ℕ × ℕ,
      (encGeomOut (geomOutOf mode
        ((p.1, p.2), (logSpaceParam C p.1, 2 ^ logSpaceParam C p.1)))).length ≤
        K * (Nat.log2 (encProd encUnary encUnary p).length + 1)) :
    let geomFn (p : ℕ × ℕ) : GeomOut :=
      geomOutOf mode ((p.1, p.2), (logSpaceParam C p.1, 2 ^ logSpaceParam C p.1))
    ∃ K, ∀ p : ℕ × ℕ,
      (encProd encGeomOut (encProd encNat encBool)
        (geomFn p, (sourceKind (C p.1) (geomFn p).g,
          sourceHasEdge (C p.1) (geomFn p).g (geomFn p).j (geomFn p).v))).length ≤
        K * (Nat.log2 (encProd encUnary encUnary p).length + 1) := by
  intro geomFn
  obtain ⟨Kg, hKg⟩ := hgeom_p_len
  refine ⟨2 * Kg + 10, fun p => ?_⟩
  have hkl : (encNat (sourceKind (C p.1) (geomFn p).g)).length ≤ 2 := by
    rw [length_encNat_eq_size, Nat.size_le]
    dsimp only [sourceKind]
    split_ifs with hg
    · cases TC0GateKind.ofExtOp ((C p.1).program.lines ⟨(geomFn p).g, hg⟩).op <;> decide
    · omega
  have hkg := hKg p
  simp only [length_encProd, encBool_apply, List.length_singleton] at hkg ⊢
  nlinarith

private theorem extCircuitCode_logSpace
    (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hgen : ComputableInLogSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1)) :
    ComputableInLogSpace (fun n => (C n).code) encUnary
      (encProd (encList (Circuit.encGate Unbounded.encExtOp)) (encList encNat)) :=
  ComputableInLogSpace.snd' ((ComputableInLogSpace.of_eq
    (f := fun c : Σ n, Circuit Unbounded.extSignature n 1 => (c.1, c.2.code))
    (encIn := Unbounded.encExtCircuit 1) fun _ => rfl).comp hgen)

private theorem geomProj_logSpace {geomFn : ℕ × ℕ → GeomOut} {proj : GeomOut → ℕ}
    (hgeom : ComputableInLogSpace geomFn (encProd encUnary encUnary) encGeomOut)
    (hgeom_len : ∃ K, ∀ p,
      (encGeomOut (geomFn p)).length ≤ K * (Nat.log2 (encProd encUnary encUnary p).length + 1))
    (hproj : ComputableInSpaceWithOutput proj encGeomOut encNat fun x => (encGeomOut x).length) :
    ComputableInLogSpace (fun p => proj (geomFn p)) (encProd encUnary encUnary) encNat ∧
    (∃ K, ∀ p, (encNat (proj (geomFn p))).length ≤
      K * (Nat.log2 (encProd encUnary encUnary p).length + 1)) :=
  ⟨comp_logSpace_of_length_log hgeom hgeom_len hproj, length_log_of_inSpace hgeom_len hproj⟩

private theorem gateFn_logSpace (mode : ExtGateMode)
    (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hgen : ComputableInLogSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1))
    (hrPow : ComputableInLogSpace (fun n => (logSpaceParam C n, 2 ^ logSpaceParam C n))
      encUnary (encProd encNat encNat))
    (hrPow_len : ∃ K, ∀ n,
      (encProd encNat encNat (logSpaceParam C n, 2 ^ logSpaceParam C n)).length ≤
        K * (Nat.log2 (encUnary n).length + 1))
    {A e : ℕ}
    (hbounds : ∀ n, (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 ≤ (A + 1) * (n + 1) ^ e ∧
      2 ^ logSpaceParam C n ≤ 16 * (A + 1) * (n + 1) ^ e) :
    ComputableInLogSpace
      (fun p : ℕ × ℕ =>
        let powR := 2 ^ logSpaceParam C p.1
        let p2 := powR * powR
        let stPow := stagePow mode powR
        let stride := 4 * stPow
        let g := p.2 / stride
        let loc := p.2 % stride
        let idx0 := loc % stPow % p2
        blockGatePow mode p.1 (logSpaceParam C p.1) powR g (sourceKind (C p.1) g)
          (sourceHasEdge (C p.1) g (idx0 / powR) (idx0 % powR)) loc)
      (encProd encUnary encUnary) encGate := by
  let encP : ℕ × ℕ ↪ List Bool := encProd encUnary encUnary
  let geomFn (p : ℕ × ℕ) : GeomOut :=
    geomOutOf mode ((p.1, p.2), (logSpaceParam C p.1, 2 ^ logSpaceParam C p.1))
  obtain ⟨hgeom_p, hgeom_p_len⟩ := geomFn_logSpace mode C hrPow hrPow_len
  obtain ⟨hg_bin, _⟩ := geomProj_logSpace hgeom_p hgeom_p_len (by space) (proj := GeomOut.g)
  obtain ⟨hj_bin, _⟩ := geomProj_logSpace hgeom_p hgeom_p_len (by space) (proj := GeomOut.j)
  obtain ⟨hv_bin, hv_len⟩ := geomProj_logSpace hgeom_p hgeom_p_len (by space) (proj := GeomOut.v)
  have hg_un : ComputableInLogSpace (fun p => (geomFn p).g) encP encUnary :=
    hg_bin.toUnary_of_polyBounded ⟨fun x => x + 1, by fun_prop, fun p =>
      (Nat.div_le_self p.2 _).trans (Nat.le_succ_of_le (by
        simpa only [encUnary_apply, List.length_replicate] using
          length_le_encProd_right encUnary encUnary p))⟩
  have hj_un : ComputableInLogSpace (fun p => (geomFn p).j) encP encUnary :=
    hj_bin.toUnary_of_polyBounded ⟨fun x => 16 * (A + 1) * (x + 1) ^ e, by fun_prop, fun p =>
      ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        (Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))).le.trans
        ((hbounds p.1).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.succ_le_succ (by simpa only [encUnary_apply, List.length_replicate] using
            length_le_encProd_left encUnary encUnary p)) e)))⟩
  have hgate_p := (ComputableInLogSpace.optionGetD (encOut := Circuit.encGate Unbounded.encExtOp)
    ((Unbounded.ExtOp.ac .not, []) : Unbounded.ExtOp × List ℕ)).comp
    (ComputableInLogSpace.getElem?'
      ((ComputableInLogSpace.fst' (extCircuitCode_logSpace C hgen)).comp
        (ComputableInLogSpace.fst encUnary encUnary)) hg_un)
  have hopNat_un := (ComputableInLogSpace.of_eq (f := Unbounded.ExtOp.toNat)
    (encIn := Unbounded.encExtOp) (encMid := encUnary) fun _ => rfl).comp
    (ComputableInLogSpace.fst' hgate_p)
  obtain ⟨_, Kk, _, hKk⟩ := hopNat_un.unaryToBinary_inSpace
  have hkind_p : ComputableInLogSpace (fun p => sourceKind (C p.1) (geomFn p).g) encP encNat :=
    (comp_logSpace_of_length_log hopNat_un.unaryToBinary ⟨Kk, hKk⟩ (by space :
      ComputableInSpaceWithOutput
        (fun k : ℕ => if k = 0 then 0 else (k - 1) % 3 + 1) _ _ _)).congr_fun
      fun p => sourceKind_eq_code (C p.1) (geomFn p).g
  have hwireOpt_p := ComputableInLogSpace.getElem?' (ComputableInLogSpace.snd' hgate_p) hj_un
  obtain ⟨K1, hK1⟩ := wireOpt_length_log C (fun n => (hbounds n).1)
    (fun p => (geomFn p).g) (fun p => (geomFn p).j)
  obtain ⟨K2, hK2⟩ := hv_len
  have hedge_p : ComputableInLogSpace
      (fun p => sourceHasEdge (C p.1) (geomFn p).g (geomFn p).j (geomFn p).v) encP encBool :=
    (comp_logSpace_of_length_log (ComputableInLogSpace.pair hwireOpt_p hv_bin)
      ⟨2 * K1 + K2 + 1, fun p => by
        rw [length_encProd]
        dsimp only [Function.comp_apply]
        nlinarith [hK1 p, hK2 p]⟩
      (by space : ComputableInSpaceWithOutput
        (fun p : Option ℕ × ℕ => p.1.isSome && decide (p.1.getD 0 = p.2))
        (encProd (encOption encNat) encNat) _ _)).congr_fun
      fun p => sourceHasEdge_eq_code (C p.1) (geomFn p).g (geomFn p).j (geomFn p).v
  exact (comp_logSpace_of_length_log (by logspace) (gateFn_parts_length_log mode C hgeom_p_len)
    (blockGatePow_inSpace mode (by space) (by space) (by space) (by space) (by space) (by space)
      (by space) : ComputableInSpaceWithOutput (fun p : GeomOut × (ℕ × Bool) =>
        blockGatePow mode p.1.n p.1.r p.1.powR p.1.g p.2.1 p.2.2 p.1.loc) _ _ _)).congr_fun
    fun _ => rfl

private theorem outWire_logSpace (mode : ExtGateMode)
    (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hgen : ComputableInLogSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1))
    (hrPow : ComputableInLogSpace (fun n => (logSpaceParam C n, 2 ^ logSpaceParam C n))
      encUnary (encProd encNat encNat))
    (hrPow_len : ∃ K, ∀ n,
      (encProd encNat encNat (logSpaceParam C n, 2 ^ logSpaceParam C n)).length ≤
        K * (Nat.log2 (encUnary n).length + 1))
    {A e : ℕ}
    (hraw1_poly : ∀ n, (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 ≤ (A + 1) * (n + 1) ^ e) :
    ComputableInLogSpace
      (fun n => [mapWirePow mode n (logSpaceParam C n) (2 ^ logSpaceParam C n)
        ((C n).outputs 0).toNat])
      encUnary (encList encNat) := by
  have hout0 : ComputableInLogSpace (fun n => ((C n).outputs 0).toNat) encUnary encNat :=
    ((ComputableInLogSpace.listHeadD (encOut := encNat) 0).comp
      (ComputableInLogSpace.snd' (extCircuitCode_logSpace C hgen))).congr_fun fun n => by
        simp only [Function.comp_apply, Circuit.code, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
          List.headD_cons]
  have hid_bin := ComputableInLogSpace.id.unaryToBinary
  obtain ⟨Kr, hKr⟩ := hrPow_len
  exact ComputableInLogSpace.listSingleton.comp
    ((comp_logSpace_of_length_log
      (ComputableInLogSpace.pair (ComputableInLogSpace.pair hid_bin hrPow) hout0)
      ⟨7 + 2 * Kr + ((A + 1).size + 2 * e + 1), fun n => by
        have hnL : (encNat n).length ≤ Nat.log2 (encUnary n).length + 1 := by
          simpa only [encUnary_apply, List.length_replicate] using
            length_encNat_le_log2 (j := n) le_rfl
        have hrpL := hKr n
        have hoL := length_encNat_le_of_le_raw1 C (hraw1_poly n)
          (lt_of_lt_of_le ((C n).outputs 0).toNat_lt
            (Nat.le_succ_of_le (inputs_add_size_le_rawLen C n))).le
        simp only [length_encProd] at hrpL ⊢
        nlinarith⟩
      (by space [mapWirePow, stagePow] : ComputableInSpaceWithOutput
        (fun p : (ℕ × (ℕ × ℕ)) × ℕ => mapWirePow mode p.1.1 p.1.2.1 p.1.2.2 p.2)
        (encProd (encProd encNat (encProd encNat encNat)) encNat) _ _)).congr_fun
      fun _ => rfl)

/-- **Logspace uniformity certificate for `DLOGTIMEUniformNC.compiledCircuit`**:
for any `L`-uniform extended-circuit family `C`, compiling `C n` with `r = logSpaceParam C n`
produces a `ComputableInLogSpace` fan-in-2 De Morgan circuit family
(`encUnary → encCircuit 1`). -/
theorem computableInLogSpace_compiledCircuit (mode : ExtGateMode)
    (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hgen : ComputableInLogSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1)) :
    ComputableInLogSpace
      (fun n =>
        (⟨n, compiledCircuit mode (C n) (three_le_logSpaceParam C n)
          (size_le_two_pow_logSpaceParam C n)⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) := by
  obtain ⟨hrPow, hrPow_len, _, _, hbounds⟩ := rPow_logSpace C hgen
  have hcompileGates : ComputableInLogSpace
      (fun n => compileGates mode n (logSpaceParam C n) (C n)) encUnary (encList encGate) :=
    ComputableInLogSpace.map_range
      (totalGates_logSpace mode C hrPow hrPow_len fun n => (hbounds n).2)
      (gateFn_logSpace mode C hgen hrPow hrPow_len hbounds)
  have houtList := outWire_logSpace mode C hgen hrPow hrPow_len fun n => (hbounds n).1
  refine (show ComputableInLogSpace
      (fun n => (n, (compileGates mode n (logSpaceParam C n) (C n),
        [mapWirePow mode n (logSpaceParam C n) (2 ^ logSpaceParam C n)
          ((C n).outputs 0).toNat])))
      encUnary (encProd encUnary encCode) by logspace).congr fun n => ?_
  rw [encCircuit_apply, code_compiledCircuit]

/-! ### Part 3: `L`-uniform depth-reduction headlines via the shared compiler -/

/-- Unified `L`-uniform depth reduction via the shared power-of-2 compiler:
every `L`-uniform `O((log n)^i)`-depth extended circuit family (`ExtGateMode.maj` or `.mod q`)
compiles in logarithmic space to an equivalent `L`-uniform `NC^{i+1}` De Morgan family. -/
theorem LogspaceUniformDepthClass_ext_subset_LogspaceUniformNC_succ (mode : ExtGateMode) (i : ℕ) :
    LogspaceUniformDepthClass mode.interp Unbounded.encExtOp (fun n => (Nat.log 2 n + 1) ^ i) ⊆
      LogspaceUniformNC (i + 1) := by
  rintro L ⟨C, hgen, d, hC⟩
  obtain ⟨A, e, hraw⟩ := exists_rawLen_add_one_poly C hgen
  let K_r : ℕ := (A + 1).size + 2 * e + 4
  have hr_le (n : ℕ) : logSpaceParam C n ≤ K_r * (Nat.log 2 n + 1) := by
    have hsz := length_encNat_le_of_le_raw1 C (hraw n) le_rfl
    rw [length_encNat_eq_size, encUnary_apply, List.length_replicate, Nat.log2_eq_log_two] at hsz
    dsimp only [logSpaceParam, K_r]
    exact max_le (by nlinarith [Nat.succ_pos (Nat.log 2 n)])
      (hsz.trans (Nat.mul_le_mul_right _ (by omega)))
  let D_blk : ℕ :=
    match mode with
    | .mod (q' + 2) => 30 * K_r + (2 * K_r + 1) * (q' + 6) + 14
    | _ => 38 * K_r + 18
  have hD_blk (n : ℕ) : blockDepth mode (logSpaceParam C n) ≤ D_blk * (Nat.log 2 n + 1) := by
    have hL : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
    have hr := hr_le n
    rcases mode with _ | _ | _ | q' <;> dsimp only [blockDepth, D_blk] <;> nlinarith
  refine ⟨fun n => compiledCircuit mode (C n) (three_le_logSpaceParam C n)
      (size_le_two_pow_logSpaceParam C n),
    computableInLogSpace_compiledCircuit mode C hgen, D_blk * d, fun n => ⟨fun x =>
      (eval_compiledCircuit mode (C n) (three_le_logSpaceParam C n)
        (inputs_add_size_le_two_pow_logSpaceParam C n)
        (fanInAtMost_two_pow_logSpaceParam C n) x).trans ((hC n).1 x), ?_⟩⟩
  calc _ ≤ blockDepth mode (logSpaceParam C n) * (C n).depth :=
        depth_compiledCircuit_le mode (C n) (three_le_logSpaceParam C n)
          (size_le_two_pow_logSpaceParam C n)
    _ ≤ (D_blk * (Nat.log 2 n + 1)) * (d * (Nat.log 2 n + 1) ^ i) :=
        Nat.mul_le_mul (hD_blk n) (hC n).2
    _ = D_blk * d * (Nat.log 2 n + 1) ^ (i + 1) := by ring

end Cslib.Circuits.Boolean.DLOGTIMEUniformNC
