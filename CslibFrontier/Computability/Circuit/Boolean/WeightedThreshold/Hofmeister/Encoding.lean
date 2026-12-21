/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.Simulation
import CslibFrontier.Computability.Circuit.SimulationDepth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.PolyTime

/-!
# Faithful threshold circuit encodings and polynomial-time basis bridges

Provides canonical binary encodings for weighted (`IntThreshold.signature`) and unweighted
(`Threshold.signature`) threshold circuits together with native `Turing.MultiTapeTM`
polynomial-time basis bridges:

* `encThresholdOp` encodes `Threshold.Op` as unary arity paired with binary cutoff
  (`encOption (encProd encUnary encNat)`), keeping gate arity polynomial-time in unary without
  unary cutoff blowup.
* `encIntThresholdOp` encodes `IntThreshold.Op` with binary signed integer weights and bias
  (`encProd (encList encIntBin) encIntBin`), with no unary weight-promise assumption.
* `extToIntThresholdCircuit` / `extToIntThresholdSigma` embed `Unbounded.extSignature`
  (`majority`) gate-for-gate into `IntThreshold.signature`, preserving exact depth and semantics in
  polynomial time.
* `thresholdToMajoritySigma` lowers `Threshold.signature` into `Unbounded.extSignature` via
  uniform size-3 majority blocks, preserving `majorityCost`-depth at most `thresholdCost`-depth
  and at most doubling raw depth in polynomial time.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.encThresholdOp`,
  `Cslib.Circuits.Boolean.WeightedThreshold.encThresholdCircuit`: canonical encoding of unweighted
  `Threshold` circuits.
* `Cslib.Circuits.Boolean.WeightedThreshold.encIntThresholdOp`,
  `Cslib.Circuits.Boolean.WeightedThreshold.encIntThresholdCircuit`: canonical binary-weight
  encoding of `IntThreshold` circuits.
* `Cslib.Circuits.Boolean.WeightedThreshold.intThresholdBitWidth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.intThresholdMaxBitWidth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.intThresholdMaxFanIn`: binary weight bit-width and
  fan-in metrics on `IntThreshold` circuits.
* `Cslib.Circuits.Boolean.WeightedThreshold.extToIntThresholdCircuit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.extToIntThresholdSigma`: gate-for-gate embedding of
  `Unbounded.extSignature` (`majority`) into `IntThreshold.signature`.
* `Cslib.Circuits.Boolean.WeightedThreshold.thresholdToMajorityCircuit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thresholdToMajoritySigma`: lowering of
  `Threshold.signature` circuits to `Unbounded.extSignature` via uniform size-3 majority blocks.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.eval_extToIntThresholdCircuit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.depth_extToIntThresholdCircuit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.computableInPolyTime_extToIntThresholdSigma`: exact
  semantics, depth preservation, and polynomial-time computability of the `Unbounded.extSignature`
  to `IntThreshold.signature` bridge.
* `Cslib.Circuits.Boolean.WeightedThreshold.eval_thresholdToMajoritySigma`,
  `Cslib.Circuits.Boolean.WeightedThreshold.majorityDepth_thresholdToMajoritySigma_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.depth_thresholdToMajoritySigma_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.computableInPolyTime_thresholdToMajoritySigma`:
  exact semantics, depth bounds, and polynomial-time computability of `thresholdToMajoritySigma`.

## References

* [A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, G. Turán, *Threshold Circuits of Bounded Depth*,
  JCSS 46(2), 1993, Section 2, pp. 129–154][HMPST1993]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset Turing.MultiTapeTM

/-! ### 1. Canonical threshold and integer-threshold encodings -/

private def thresholdOpToOption : Threshold.Op → Option (ℕ × ℕ)
  | .not => none
  | .threshold m j => some (m, j)

private theorem thresholdOpToOption_injective : Function.Injective thresholdOpToOption := by
  rintro (_ | ⟨m₁, j₁⟩) (_ | ⟨m₂, j₂⟩) h
  · rfl
  · cases h
  · cases h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl

/-- Canonical operation encoding for unweighted `Threshold.Op`: unary arity `m` paired with binary
cutoff `j`, avoiding unary cutoff blowup while keeping `Threshold.Op.arity` polynomial-time in
unary. -/
def encThresholdOp : Threshold.Op ↪ List Bool :=
  (Function.Embedding.mk thresholdOpToOption thresholdOpToOption_injective).trans
    (encOption (encProd encUnary encNat))

@[simp]
theorem encThresholdOp_not :
    encThresholdOp .not = encOption (encProd encUnary encNat) none := by rfl

@[simp]
theorem encThresholdOp_threshold (m j : ℕ) :
    encThresholdOp (.threshold m j) = encOption (encProd encUnary encNat) (some (m, j)) := by rfl

/-- Canonical binary encoding of unweighted `Threshold.signature` circuits. -/
abbrev encThresholdCircuit (m : ℕ) : (Σ n, Circuit Threshold.signature n m) ↪ List Bool :=
  Circuit.encCircuit (σ := Threshold.signature) encThresholdOp m

private def intThresholdOpToWeightsBias (op : IntThreshold.Op) : List ℤ × ℤ :=
  (List.ofFn op.weight, op.bias)

private theorem intThresholdOpToWeightsBias_injective :
    Function.Injective intThresholdOpToWeightsBias := by
  rintro ⟨a₁, w₁, b₁⟩ ⟨a₂, w₂, b₂⟩ h
  simp only [intThresholdOpToWeightsBias, Prod.mk.injEq] at h
  rcases h with ⟨hw, rfl⟩
  have ha : a₁ = a₂ := by simpa only [List.length_ofFn] using congrArg List.length hw
  subst ha
  have hwf : w₁ = w₂ := funext fun i => by
    simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] using
      congrArg (fun l : List ℤ => l[i.val]?) hw
  subst hwf
  rfl

/-- Canonical binary-weight encoding of `IntThreshold.Op`: weights and bias in binary (`encIntBin`),
with zero unary weight-promise assumptions. -/
def encIntThresholdOp : IntThreshold.Op ↪ List Bool :=
  (Function.Embedding.mk intThresholdOpToWeightsBias intThresholdOpToWeightsBias_injective).trans
    (encProd (encList encIntBin) encIntBin)

@[simp]
theorem encIntThresholdOp_apply (op : IntThreshold.Op) :
    encIntThresholdOp op =
      encProd (encList encIntBin) encIntBin (List.ofFn op.weight, op.bias) := by rfl

/-- Canonical binary encoding of integer-weight threshold circuits. -/
abbrev encIntThresholdCircuit (m : ℕ) : (Σ n, Circuit IntThreshold.signature n m) ↪ List Bool :=
  Circuit.encCircuit (σ := IntThreshold.signature) encIntThresholdOp m

/-! ### 2. Bit-width and fan-in metrics on `IntThreshold` circuits -/

/-- Maximum binary bit-width across `op.bias` and all `op.weight i`. -/
@[expose] def intThresholdBitWidth (op : IntThreshold.Op) : ℕ :=
  max op.bias.natAbs.size ((List.ofFn fun i => (op.weight i).natAbs.size).foldl max 0)

/-- Maximum gate bit-width across an entire `IntThreshold` circuit. -/
@[expose] def intThresholdMaxBitWidth {n m : ℕ} (C : Circuit IntThreshold.signature n m) : ℕ :=
  (List.ofFn fun g : Fin C.size => intThresholdBitWidth (C.program.lines g).op).foldl max 0

/-- Every gate bias bit-width is bounded by `intThresholdMaxBitWidth C`. -/
theorem bias_size_le_intThresholdMaxBitWidth {n m : ℕ} (C : Circuit IntThreshold.signature n m)
    (g : Fin C.size) :
    (C.program.lines g).op.bias.natAbs.size ≤ intThresholdMaxBitWidth C :=
  (le_max_left _ _).trans <| List.mem_le_foldl_max <| List.mem_ofFn.mpr ⟨g, rfl⟩

/-- Every gate weight bit-width is bounded by `intThresholdMaxBitWidth C`. -/
theorem weight_size_le_intThresholdMaxBitWidth {n m : ℕ} (C : Circuit IntThreshold.signature n m)
    (g : Fin C.size) (i : Fin (C.program.lines g).op.arity) :
    ((C.program.lines g).op.weight i).natAbs.size ≤ intThresholdMaxBitWidth C := by
  have h1 : ((C.program.lines g).op.weight i).natAbs.size ≤
      intThresholdBitWidth (C.program.lines g).op := by
    unfold intThresholdBitWidth
    refine le_trans ?_ (le_max_right _ _)
    exact List.mem_le_foldl_max (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact h1.trans (List.mem_le_foldl_max (List.mem_ofFn.mpr ⟨g, rfl⟩))

/-- `intThresholdMaxBitWidth C ≤ B` whenever every gate bias and weight has bit-width `≤ B`. -/
theorem intThresholdMaxBitWidth_le {n m : ℕ} (C : Circuit IntThreshold.signature n m) {B : ℕ}
    (hb : ∀ g : Fin C.size, (C.program.lines g).op.bias.natAbs.size ≤ B)
    (hw : ∀ (g : Fin C.size) (i : Fin (C.program.lines g).op.arity),
      ((C.program.lines g).op.weight i).natAbs.size ≤ B) :
    intThresholdMaxBitWidth C ≤ B := by
  refine List.foldl_max_le (Nat.zero_le B) fun x hx => ?_
  obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hx
  refine max_le (hb g) (List.foldl_max_le (Nat.zero_le B) fun y hy => ?_)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  exact hw g i

/-- Maximum gate fan-in across an entire `IntThreshold` circuit. -/
@[expose] def intThresholdMaxFanIn {n m : ℕ} (C : Circuit IntThreshold.signature n m) : ℕ :=
  (List.ofFn fun g : Fin C.size => (C.program.lines g).op.arity).foldl max 0

/-- Every gate arity is bounded by `intThresholdMaxFanIn C`. -/
theorem arity_le_intThresholdMaxFanIn {n m : ℕ} (C : Circuit IntThreshold.signature n m)
    (g : Fin C.size) :
    (C.program.lines g).op.arity ≤ intThresholdMaxFanIn C :=
  List.mem_le_foldl_max (List.mem_ofFn.mpr ⟨g, rfl⟩)

/-- `intThresholdMaxFanIn C ≤ K` whenever every gate has arity `≤ K`. -/
theorem intThresholdMaxFanIn_le {n m : ℕ} (C : Circuit IntThreshold.signature n m) {K : ℕ}
    (h : ∀ g : Fin C.size, (C.program.lines g).op.arity ≤ K) :
    intThresholdMaxFanIn C ≤ K := by
  refine List.foldl_max_le (Nat.zero_le K) fun x hx => ?_
  obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hx
  exact h g

/-! ### 3. Basis bridge: `Unbounded.extSignature` (`majority`) into `IntThreshold.signature` -/

private def extToIntThresholdOp : Unbounded.ExtOp → IntThreshold.Op
  | .ac .not => ⟨1, fun _ => -1, -1⟩
  | .ac (.and m) => ⟨m, fun _ => 1, (m : ℤ) - 1⟩
  | .ac (.or m) => ⟨m, fun _ => 1, 0⟩
  | .gate m => ⟨m, fun _ => 1, (((m + 1) / 2 : ℕ) : ℤ) - 1⟩

private def extToIntThreshold : Unbounded.extSignature.Hom IntThreshold.signature :=
  ⟨extToIntThresholdOp, fun op => by rcases op with (_ | _ | _) | _ <;> rfl⟩

private instance preserves_extToIntThreshold :
    extToIntThreshold.Preserves
      (Unbounded.extInterpretation majority) IntThreshold.interpretation := by
  refine ⟨fun op x => ?_⟩
  rcases op with (_ | m | m) | m
  · change decide ((-1 : ℤ) < ∑ i : Fin 1, (-1 : ℤ) * ((x i).toNat : ℤ)) = !x 0
    simp only [Fin.sum_univ_one]
    cases x 0 <;> decide
  · change decide (((m : ℤ) - 1) < ∑ i : Fin m, (1 : ℤ) * ((x i).toNat : ℤ)) =
      Unbounded.interpretation (.and m) x
    rw [show Unbounded.interpretation (.and m) x = Cslib.threshold m m x from
      (Cslib.threshold_self x).symm]
    simp only [threshold_apply, one_mul, ← Nat.cast_sum, ← BitString.weight_eq_sum_toNat]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega
  · change decide ((0 : ℤ) < ∑ i : Fin m, (1 : ℤ) * ((x i).toNat : ℤ)) =
      Unbounded.interpretation (.or m) x
    rw [show Unbounded.interpretation (.or m) x = Cslib.threshold m 1 x from
      (Cslib.threshold_one_right x).symm]
    simp only [threshold_apply, one_mul, ← Nat.cast_sum, ← BitString.weight_eq_sum_toNat]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega
  · change decide (((((m + 1) / 2 : ℕ) : ℤ) - 1) < ∑ i : Fin m, (1 : ℤ) * ((x i).toNat : ℤ)) =
      majority m x
    simp only [majority, threshold_apply, one_mul, ← Nat.cast_sum,
      ← BitString.weight_eq_sum_toNat]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega

/-- Map a single-output `Unbounded.extSignature` circuit into `IntThreshold.signature`, preserving
exact circuit depth and semantics. -/
def extToIntThresholdCircuit {n : ℕ} (C : Circuit Unbounded.extSignature n 1) :
    Circuit IntThreshold.signature n 1 :=
  C.mapOp extToIntThreshold

/-- `extToIntThresholdCircuit` preserves Boolean evaluation (`Unbounded.extInterpretation majority`
to `IntThreshold.interpretation`). -/
theorem eval_extToIntThresholdCircuit {n : ℕ} (C : Circuit Unbounded.extSignature n 1) :
    (extToIntThresholdCircuit C).eval IntThreshold.interpretation =
      C.eval (Unbounded.extInterpretation majority) :=
  funext fun x => Circuit.eval_mapOp (φ := extToIntThreshold)
    (I := Unbounded.extInterpretation majority) (J := IntThreshold.interpretation) C x

/-- `extToIntThresholdCircuit` preserves exact circuit depth. -/
theorem depth_extToIntThresholdCircuit {n : ℕ} (C : Circuit Unbounded.extSignature n 1) :
    (extToIntThresholdCircuit C).depth = C.depth :=
  Circuit.depth_mapOp (φ := extToIntThreshold) C

/-- Sigma-level packaging of `extToIntThresholdCircuit` for polynomial-time encoding bounds. -/
@[expose] def extToIntThresholdSigma (c : Σ n, Circuit Unbounded.extSignature n 1) :
    Σ n, Circuit IntThreshold.signature n 1 :=
  ⟨c.fst, extToIntThresholdCircuit c.snd⟩

private def extCodeToWeightsBias (code : ℕ) : List ℤ × ℤ :=
  if code = 0 then ([-1], -1)
  else if code % 3 = 1 then (List.replicate ((code - 1) / 3) 1, (((code - 1) / 3 : ℕ) : ℤ) - 1)
  else if code % 3 = 2 then (List.replicate ((code - 2) / 3) 1, 0)
  else (List.replicate ((code - 3) / 3) 1, (((((code - 3) / 3 + 1) / 2 : ℕ)) : ℤ) - 1)

/-- `extToIntThresholdSigma` is polynomial-time on `Unbounded.encExtCircuit 1`. -/
theorem computableInPolyTime_extToIntThresholdSigma :
    ComputableInPolyTime extToIntThresholdSigma
      (Unbounded.encExtCircuit 1) (encIntThresholdCircuit 1) := by
  open ComputableInPolyTime in
  have hcodeOp : ComputableInPolyTime extCodeToWeightsBias encUnary
      (encProd (encList encIntBin) encIntBin) := by
    have hcast : ComputableInPolyTime (fun m : ℕ => (m : ℤ) - 1) encUnary encIntBin :=
      intBin_sub' intBin_natCast_unary (const 1)
    have h1 : ComputableInPolyTime
        (fun c : ℕ => (List.replicate ((c - 1) / 3) (1 : ℤ), (((c - 1) / 3 : ℕ) : ℤ) - 1))
        encUnary (encProd (encList encIntBin) encIntBin) := by polytime
    have h2 : ComputableInPolyTime
        (fun c : ℕ => (List.replicate ((c - 2) / 3) (1 : ℤ), (0 : ℤ)))
        encUnary (encProd (encList encIntBin) encIntBin) := by polytime
    have h3 : ComputableInPolyTime
        (fun c : ℕ =>
          (List.replicate ((c - 3) / 3) (1 : ℤ), ((((c - 3) / 3 + 1) / 2 : ℕ) : ℤ) - 1))
        encUnary (encProd (encList encIntBin) encIntBin) := by polytime
    have h0 : ComputableInPolyTime (fun _ : ℕ => ([-1], (-1 : ℤ)))
        encUnary (encProd (encList encIntBin) encIntBin) := by polytime
    have hall : ComputableInPolyTime (fun c : ℕ =>
        if c = 0 then ([-1], (-1 : ℤ))
        else if c % 3 = 1 then (List.replicate ((c - 1) / 3) 1, (((c - 1) / 3 : ℕ) : ℤ) - 1)
        else if c % 3 = 2 then (List.replicate ((c - 2) / 3) 1, 0)
        else (List.replicate ((c - 3) / 3) 1, ((((c - 3) / 3 + 1) / 2 : ℕ) : ℤ) - 1))
        encUnary (encProd (encList encIntBin) encIntBin) := by polytime
    exact hall
  have hOp : ComputableInPolyTime extToIntThresholdOp Unbounded.encExtOp encIntThresholdOp :=
    (hcodeOp.comp Unbounded.computableInPolyTime_extOp_toNat).of_enc_eq fun op => by
      simp only [Function.comp_apply, encIntThresholdOp_apply]
      congr 1
      rcases op with (_ | m | m) | m
      · rfl
      · simp only [Unbounded.ExtOp.toNat, extCodeToWeightsBias, extToIntThresholdOp,
          show 3 * m + 1 ≠ 0 by omega, show (3 * m + 1) % 3 = 1 by omega,
          show (3 * m + 1 - 1) / 3 = m by omega, ↓reduceIte, List.ofFn_const]
      · simp only [Unbounded.ExtOp.toNat, extCodeToWeightsBias, extToIntThresholdOp,
          show 3 * m + 2 ≠ 0 by omega, show (3 * m + 2) % 3 = 2 by omega,
          show (3 * m + 2 - 2) / 3 = m by omega, ↓reduceIte, List.ofFn_const]; rfl
      · simp only [Unbounded.ExtOp.toNat, extCodeToWeightsBias, extToIntThresholdOp,
          show 3 * m + 3 ≠ 0 by omega, show (3 * m + 3) % 3 ≠ 1 by omega,
          show (3 * m + 3) % 3 ≠ 2 by omega, show (3 * m + 3 - 3) / 3 = m by omega, ↓reduceIte,
          List.ofFn_const]
  have hac := Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature)
    Unbounded.encExtOp 1
  have hcode := hac.fst'.prod
    (((map ((hOp.comp (fst _ _)).prod (snd _ _))).comp hac.snd'.fst').prod hac.snd'.snd')
  exact hcode.of_enc_eq fun c => by
    rw [encIntThresholdCircuit, Circuit.encCircuit_apply]
    simp only [extToIntThresholdSigma, extToIntThresholdCircuit, Circuit.code_mapOp,
      extToIntThreshold]
    rfl

/-! ### 4. Basis bridge: `Threshold.signature` to `Unbounded.extSignature` (`majority`) -/

/-- Uniform size-3 negation block matching the 3-gate size of
`Threshold.majorityCircuit (.threshold m j)` so `Circuit.code_simulate_uniform` applies directly. -/
private def thrMajNot : Circuit Unbounded.extSignature 1 1 :=
  { size := 3
    program :=
      (((Program.empty (σ := Unbounded.extSignature) (inputCount := 1)).gate
        ⟨Unbounded.ExtOp.ac (.and 0), Fin.elim0⟩).gate
        ⟨Unbounded.ExtOp.ac (.or 0), Fin.elim0⟩).gate
        ⟨Unbounded.ExtOp.ac .not, fun _ => Wire.input 0⟩
    outputs := fun _ => Wire.gate 2 }

private def thrMajImpl :
    ∀ op : Threshold.Op, Circuit Unbounded.extSignature (Threshold.signature.Arity op) 1
  | .not => thrMajNot
  | .threshold m j => Threshold.majorityCircuit (.threshold m j)

private theorem computes_thrMajImpl (op : Threshold.Op) :
    (thrMajImpl op).Computes (Unbounded.extInterpretation majority)
      (single (Threshold.interpretation op)) := by
  cases op with
  | not =>
    intro x
    funext y
    fin_cases y
    rfl
  | threshold m j => exact Threshold.computes_majorityCircuit (.threshold m j)

private theorem depthWith_thrMajImpl_le (op : Threshold.Op) :
    (thrMajImpl op).depthWith majorityCost ≤ Threshold.thresholdCost op := by
  cases op with
  | not =>
    change thrMajNot.depthWith majorityCost ≤ 0
    decide
  | threshold m j => exact Threshold.depthWith_majorityCircuit_le (.threshold m j)

private theorem depth_thrMajImpl_le (op : Threshold.Op) : (thrMajImpl op).depth ≤ 2 := by
  cases op with
  | not =>
    change thrMajNot.depth ≤ 2
    decide
  | threshold m j => exact Threshold.depth_majorityCircuit_le (.threshold m j)

private theorem uniform_thrMajImpl (op : Threshold.Op) :
    (thrMajImpl op).size = 3 ∧
      ((thrMajImpl op).outputs 0).toNat = Threshold.signature.Arity op + 3 - 1 := by
  cases op with
  | not => exact ⟨rfl, rfl⟩
  | threshold m j =>
    refine ⟨size_thresholdCircuitOfMajority .., ?_⟩
    unfold thrMajImpl Threshold.majorityCircuit thresholdCircuitOfMajority
    simp only [Threshold.signature, Threshold.Op.arity, Circuit.comp, Circuit.oneGate,
      Function.comp_apply, Program.appendedWire_toNat, Wire.toNat_gate, Fin.val_zero,
      Program.appendWireCode, size_padCircuit, lt_self_iff_false, ↓reduceDIte, Nat.sub_self,
      add_zero]
    omega

/-- Lower a single-output `Threshold.signature` circuit to `Unbounded.extSignature` via uniform
size-3 majority blocks. -/
def thresholdToMajorityCircuit {n : ℕ} (C : Circuit Threshold.signature n 1) :
    Circuit Unbounded.extSignature n 1 :=
  C.simulate thrMajImpl

/-- Sigma-level packaging of `thresholdToMajorityCircuit` for polynomial-time encoding bounds. -/
@[expose] def thresholdToMajoritySigma (c : Σ n, Circuit Threshold.signature n 1) :
    Σ n, Circuit Unbounded.extSignature n 1 :=
  ⟨c.fst, thresholdToMajorityCircuit c.snd⟩

/-- `thresholdToMajoritySigma` preserves Boolean evaluation. -/
theorem eval_thresholdToMajoritySigma (c : Σ n, Circuit Threshold.signature n 1) :
    (thresholdToMajoritySigma c).snd.eval (Unbounded.extInterpretation majority) =
      c.snd.eval Threshold.interpretation := by
  exact c.snd.eval_simulate thrMajImpl computes_thrMajImpl

/-- `thresholdToMajoritySigma` preserves `majorityCost`-depth `≤ thresholdCost`-depth. -/
theorem majorityDepth_thresholdToMajoritySigma_le (c : Σ n, Circuit Threshold.signature n 1) :
    (thresholdToMajoritySigma c).snd.depthWith majorityCost ≤
      c.snd.depthWith Threshold.thresholdCost := by
  have h1 := c.snd.depthWith_simulate_le majorityCost thrMajImpl
  have h2 := c.snd.depthWith_mono depthWith_thrMajImpl_le
  exact h1.trans h2

/-- `thresholdToMajoritySigma` at most doubles raw circuit depth. -/
theorem depth_thresholdToMajoritySigma_le (c : Σ n, Circuit Threshold.signature n 1) :
    (thresholdToMajoritySigma c).snd.depth ≤ 2 * c.snd.depth := by
  exact (c.snd.depth_simulate_le thrMajImpl).trans
    (c.snd.depthWith_le_mul_depth fun _ => depth_thrMajImpl_le _)

private theorem code_majorityCircuit_threshold (m j : ℕ) :
    (Threshold.majorityCircuit (.threshold m j)).program.code =
      [(.ac (.and 0), []), (.ac (.or 0), []),
       (.gate (m + (m + 2)),
         List.range m ++
           (List.range (m + 2)).map fun r => if r < m + 1 - min j (m + 1) then m else m + 1)] := by
  have hSel : (Circuit.wiring Unbounded.extSignature
      fun r : Fin (m + 2) => if r.val < m + 1 - min j (m + 1) then (0 : Fin 2) else 1).code =
      ([], (List.range (m + 2)).map fun r => if r < m + 1 - min j (m + 1) then 0 else 1) :=
    Circuit.code_wiring_eq_map fun _ => by split_ifs <;> rfl
  have hpad : (padCircuit Unbounded.toExt m (m + 1 - min j (m + 1))).code =
      ([(.ac (.and 0), []), (.ac (.or 0), [])],
        List.range m ++
          (List.range (m + 2)).map fun r => if r < m + 1 - min j (m + 1) then m else m + 1) := by
    have hc1 : (Unbounded.constCircuit (n := m) Unbounded.toExt true).code =
        ([(.ac (.and 0), [])], [m]) := by rw [Unbounded.constCircuit, Circuit.code_mapOp]; rfl
    have hc2 : (Unbounded.constCircuit (n := m) Unbounded.toExt false).code =
        ([(.ac (.or 0), [])], [m]) := by rw [Unbounded.constCircuit, Circuit.code_mapOp]; rfl
    rw [padCircuit, Circuit.code_append, Circuit.code_comp, Circuit.code_append, hc1, hc2,
      Circuit.code_wiring_id, hSel]
    simp only [Circuit.appendCode, Circuit.compCode, Circuit.shiftCodeWire, lt_self_iff_false,
      ↓reduceIte, List.length_nil, List.length_cons, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.append_nil, List.map_map]
    refine Prod.ext rfl (congrArg (List.range m ++ ·) (List.map_congr_left fun r _ => ?_))
    by_cases hlt : r < m + 1 - min j (m + 1) <;>
      simp [hlt, Circuit.compCodeWire, Circuit.shiftCodeWire]
  change (Threshold.majorityCircuit (.threshold m j)).code.1 = _
  rw [Threshold.majorityCircuit, thresholdCircuitOfMajority, Circuit.code_comp, hpad,
    Circuit.code_oneGate]
  simp only [Circuit.compCode, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.cons.injEq, Prod.mk.injEq, true_and, and_true, List.map_ofFn]
  refine List.ext_getElem (by simp; omega) fun i hi₁ _ => ?_
  rw [List.getElem_ofFn]
  have hi : i < m + (m + 2) := by rw [List.length_ofFn] at hi₁; exact hi₁
  simp [Circuit.compCodeWire, hi, List.getD_eq_getElem?_getD]

private def thrMajBlockCode (n i : ℕ) (g : Threshold.Op × List ℕ) :
    List (Unbounded.ExtOp × List ℕ) :=
  [(.ac (.and 0), []), (.ac (.or 0), []),
   match g.fst with
   | .not => (.ac .not, [Circuit.simulateWireNumber n 3 (g.snd.getD 0 0)])
   | .threshold m j =>
     (.gate (m + (m + 2)),
       g.snd.map (Circuit.simulateWireNumber n 3) ++
         (List.range (m + 2)).map fun r =>
           if r < m + 1 - min j (m + 1) then n + i * 3 else n + i * 3 + 1)]

private theorem code_thresholdToMajoritySigma (c : Σ n, Circuit Threshold.signature n 1) :
    (thresholdToMajoritySigma c).snd.code =
      ((c.snd.code.1.zip (List.range c.snd.code.1.length)).flatMap
          (fun p => thrMajBlockCode c.fst p.2 p.1),
        c.snd.code.2.map (Circuit.simulateWireNumber c.fst 3)) := by
  change (c.snd.simulate thrMajImpl).code = _
  rw [Circuit.code_simulate_uniform c.snd thrMajImpl (by omega) (fun _ => uniform_thrMajImpl _)]
  refine Prod.ext ?_ rfl
  rw [show c.snd.code.1.zip (List.range c.snd.code.1.length) =
      (List.finRange c.snd.size).map fun i => ((c.snd.program.lines i).code, i.val) from
    List.ext_getElem (by simp [Circuit.code, c.snd.program.length_code]) fun _ _ _ => by
      simp [Circuit.code, Program.code_eq_ofFn_lines], List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  rcases c.snd.program.lines i with ⟨_ | ⟨m, j⟩, wires⟩
  · rfl
  · simp only [thrMajImpl, code_majorityCircuit_threshold, thrMajBlockCode, Line.code_fst,
      List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, true_and, and_true,
      List.map_append, List.map_map]
    refine congrArg₂ List.append
      (List.ext_getElem (by simp [Line.length_code_snd]) fun k hk₁ _ => by
        have hk : k < m := by simpa using hk₁
        simp [Threshold.signature, Threshold.Op.arity, hk, List.getD_eq_getElem?_getD])
      (List.map_congr_left fun _ _ => by
        simp only [Function.comp_apply, Threshold.signature, Threshold.Op.arity]
        split_ifs <;> omega)

private structure ThrMajBlockIn where
  /-- Input arity of the source circuit. -/
  n : ℕ
  /-- Source `Threshold` gate `(op, wires)`. -/
  gate : Threshold.Op × List ℕ
  /-- Zero-based index of this gate in the source program. -/
  idx : ℕ

private enc_structure encThrMajBlockIn : ThrMajBlockIn where
  n : encUnary,
  gate : (Circuit.encGate encThresholdOp),
  idx : encUnary

/-- `thresholdToMajoritySigma` is polynomial-time from `encThresholdCircuit 1` to
`Unbounded.encExtCircuit 1`. -/
theorem computableInPolyTime_thresholdToMajoritySigma :
    ComputableInPolyTime thresholdToMajoritySigma
      (encThresholdCircuit 1) (Unbounded.encExtCircuit 1) := by
  open ComputableInPolyTime in
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => Circuit.simulateWireNumber p.1 3 p.2)
      (encProd encNat encNat) encNat := by unfold Circuit.simulateWireNumber; polytime
  have _ : ComputableInPolyTime (fun m : ℕ => (Unbounded.ExtOp.gate m : Unbounded.ExtOp))
      encUnary Unbounded.encExtOp :=
    (show ComputableInPolyTime (fun m : ℕ => 3 * m + 3) encUnary encUnary by polytime).of_enc_eq
      fun _ => rfl
  have _ : ComputableInPolyTime thresholdOpToOption encThresholdOp
      (encOption (encProd encUnary encNat)) :=
    (id' (encIn := encThresholdOp)).of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
      (encProd encUnary encNat) encUnary := binary_min_unary
  have hblock : ComputableInPolyTime
      (fun inp : ThrMajBlockIn => thrMajBlockCode inp.n inp.idx inp.gate)
      encThrMajBlockIn (encList (Circuit.encGate Unbounded.encExtOp)) := by
    refine (show ComputableInPolyTime (fun inp : ThrMajBlockIn =>
        [(Unbounded.ExtOp.ac (.and 0), ([] : List ℕ)), (.ac (.or 0), []),
          (thresholdOpToOption inp.gate.1).elim
            (.ac .not, [Circuit.simulateWireNumber inp.n 3 (inp.gate.2.getD 0 0)])
            fun mj => (.gate (mj.1 + (mj.1 + 2)),
              inp.gate.2.map (Circuit.simulateWireNumber inp.n 3) ++
                (List.range (mj.1 + 2)).map fun r =>
                  if r < mj.1 + 1 - min (mj.1 + 1) mj.2 then inp.n + inp.idx * 3
                  else inp.n + inp.idx * 3 + 1)])
        encThrMajBlockIn (encList (Circuit.encGate Unbounded.encExtOp)) by polytime).of_enc_eq
      fun inp => by
        cases h : inp.gate.1 with
        | not => simp [thresholdOpToOption, thrMajBlockCode, h]
        | threshold m j => simp [thresholdOpToOption, thrMajBlockCode, h, Nat.min_comm]
  have _ : ComputableInPolyTime
      (fun p : ℕ × ((Threshold.Op × List ℕ) × ℕ) => thrMajBlockCode p.1 p.2.2 p.2.1)
      (encProd encUnary (encProd (Circuit.encGate encThresholdOp) encUnary))
      (encList (Circuit.encGate Unbounded.encExtOp)) :=
    hblock.comp (show ComputableInPolyTime
      (fun p : ℕ × ((Threshold.Op × List ℕ) × ℕ) => ThrMajBlockIn.mk p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (Circuit.encGate encThresholdOp) encUnary))
      encThrMajBlockIn by polytime)
  have _ := zip (Circuit.encGate encThresholdOp) encUnary
  have hcode : ComputableInPolyTime
      (fun c : ℕ × (List (Threshold.Op × List ℕ) × List ℕ) =>
        (c.1,
          ((c.2.1.zip (List.range c.2.1.length)).flatMap (fun p => thrMajBlockCode c.1 p.2 p.1),
            c.2.2.map (Circuit.simulateWireNumber c.1 3))))
      (encProd encUnary (Circuit.encCode encThresholdOp))
      (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) := by polytime
  exact (hcode.comp (Circuit.computableInPolyTime_arity_code (σ := Threshold.signature)
    encThresholdOp 1)).of_enc_eq fun c => by
    rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply, code_thresholdToMajoritySigma]
    rfl

end Cslib.Circuits.Boolean.WeightedThreshold
