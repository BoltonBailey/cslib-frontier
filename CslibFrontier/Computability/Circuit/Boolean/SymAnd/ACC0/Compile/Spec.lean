/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Specifications and primitives for algorithmic `ACC⁰ → SYM ∘ AND` compilation

Defines the public output-gate decoders, multi-output circuit wrapper, and unary power helper
re-exported by `CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.Compile`.

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.SymOutParam`, `.encSymOutParam`, `.SymOutParam.nestedMod`,
  `.SymOutParam.eval`: nested-modulus majority output gate of a collapsed `SYM ∘ AND` circuit.
* `Cslib.Circuits.Boolean.SymAnd.SymCountParam`, `.encSymCountParam`,
  `.SymCountParam.decodeCount`: seed-averaged rounding decoder for multi-output sum compilation.
* `Cslib.Circuits.Boolean.SymAnd.MultiOutACC0`, `.encMultiOutACC0`, `.MultiOutACC0.sumEval`:
  multi-output `Unbounded.extSignature` circuits and their exact output sum.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.length_encSymOutParam_le`,
  `Cslib.Circuits.Boolean.SymAnd.SymOutParam.computableInPolyTime_eval`,
  `Cslib.Circuits.Boolean.SymAnd.SymCountParam.computableInPolyTime_decodeCount`,
  `Cslib.Circuits.Boolean.SymAnd.computableInO_pow2_unary`,
  `Cslib.Circuits.Boolean.SymAnd.binary_min_unary_left'`.

## References

* [R. Beigel, J. Tarui, *On ACC*][BeigelTarui1994]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open BitString Turing.MultiTapeTM
open Cslib.Circuits Cslib.Circuits.Boolean

/-- Parameters of the symmetric output gate of a collapsed `ACC⁰ → SYM ∘ AND` circuit:
a majority threshold `thresh` (specifically `2 ^ (2 * ℓ + 2)`) and the list `mods` of
collapse-step moduli `[M₀, …, M_{L-1}]` applied right-to-left (`z ↦ (((z % M_{L-1}) …) % M₀)`). -/
structure SymOutParam where
  /-- Majority threshold (`thresh < 2 * reducedCount`). -/
  thresh : ℕ
  /-- Moduli applied right-to-left to the satisfied-AND count. -/
  mods : List ℕ
  deriving DecidableEq

/-- Binary-tape encoding of `SymOutParam`: binary threshold `thresh` (`encNat`) paired with
the framed list of binary moduli (`encList encNat`). -/
enc_structure encSymOutParam : SymOutParam where
  thresh : encNat, mods : (encList encNat)

/-- Encoding length bound for `SymOutParam` in terms of `thresh`, `mods.length`, and max modulus
bit-length. -/
theorem length_encSymOutParam_le (p : SymOutParam) {B : ℕ}
    (hB : ∀ M ∈ p.mods, M.size ≤ B) :
    (encSymOutParam p).length ≤ 2 * p.thresh.size + p.mods.length * (2 * B + 1) + 1 := by
  have hth : (encNat p.thresh).length = p.thresh.size := Nat.size_eq_bits_len p.thresh
  have hmods := length_encList_le encNat p.mods (b := B) fun M hM => by
    rw [encNat_apply]
    simpa only [← Nat.size_eq_bits_len] using hB M hM
  enc_len [encSymOutParam_apply]

/-- Apply a list of moduli right-to-left:
`nestedMod [M₀, …, M_{r-1}] z = (((z % M_{r-1}) …) % M₀)`. -/
@[expose] def SymOutParam.nestedMod (mods : List ℕ) (z : ℕ) : ℕ :=
  mods.foldr (fun M acc => acc % M) z

/-- `nestedMod` on `M :: mods` reduces `nestedMod mods z` modulo `M`. -/
@[simp]
theorem SymOutParam.nestedMod_cons (M : ℕ) (mods : List ℕ) (z : ℕ) :
    SymOutParam.nestedMod (M :: mods) z = SymOutParam.nestedMod mods z % M := rfl

/-- Evaluate the collapsed symmetric output gate at satisfied-AND count `z`. -/
@[expose] def SymOutParam.eval (p : SymOutParam) (z : ℕ) : Bool :=
  decide (p.thresh < 2 * SymOutParam.nestedMod p.mods z)

private theorem computableInPolyTime_nestedMod {α : Type} {encA : α ↪ List Bool}
    {f : α → List ℕ} (hf : ComputableInPolyTime f encA (encList encNat)) :
    ComputableInPolyTime (fun q : α × ℕ => SymOutParam.nestedMod (f q.1) q.2)
      (encProd encA encNat) encNat :=
  (ComputableInPolyTime.foldl_inv (list := fun q : α × ℕ => (f q.1).reverse)
    (by polytime) (by fun_prop) ComputableInPolyTime.binary_mod
    (fun q acc => acc ≤ q.2) (fun _ => le_rfl)
    (fun _ _ _ _ h => (Nat.mod_le _ _).trans h)
    (ComputableInPolyTime.snd encA encNat).polyBounded_length
    (fun _ _ h => length_encNat_mono h)).of_enc_eq fun q =>
      congrArg encNat (by simp only [SymOutParam.nestedMod, List.foldl_reverse])

/-- Evaluating `SymOutParam.eval` is polynomial-time in the binary encodings of `p` and `z`. -/
theorem SymOutParam.computableInPolyTime_eval :
    ComputableInPolyTime (fun q : SymOutParam × ℕ => q.1.eval q.2)
      (encProd encSymOutParam encNat) encBool := by
  have _ := computableInPolyTime_nestedMod (f := SymOutParam.mods) (by fun_prop)
  unfold SymOutParam.eval
  fun_prop

/-- Parameters decoding the exact integer count `∑ j : Fin M, (C.eval x j).toNat` from the
satisfied-AND count `z` of a seed-averaged collapsed `SymAnd` circuit via right-to-left nested
modular reduction followed by nearest-multiple-of-`2 ^ seedBits` rounding. -/
structure SymCountParam where
  /-- Binary field degree `κ ≥ 1` (number of seeds is `2 ^ seedBits`, encoded in unary). -/
  seedBits : ℕ
  /-- Prime-power collapse moduli `[M₀, …, M_{L - 1}]` applied right-to-left. -/
  mods : List ℕ
  deriving DecidableEq

/-- Binary-tape encoding of `SymCountParam`: unary `seedBits` (`encUnary`) paired with the framed
list of binary moduli (`encList encNat`). -/
enc_structure encSymCountParam : SymCountParam where
  seedBits : encUnary, mods : (encList encNat)

/-- Decode the exact number of `true` outputs in `{0, …, M}` from a collapsed satisfied-AND
count `z`. -/
@[expose] def SymCountParam.decodeCount (p : SymCountParam) (z : ℕ) : ℕ :=
  (SymOutParam.nestedMod p.mods z + 2 ^ (p.seedBits - 1)) / 2 ^ p.seedBits

/-- Evaluating `SymCountParam.decodeCount` is polynomial-time in `encSymCountParam` and binary
`z`. -/
theorem SymCountParam.computableInPolyTime_decodeCount :
    ComputableInPolyTime (fun q : SymCountParam × ℕ => q.1.decodeCount q.2)
      (encProd encSymCountParam encNat) encNat :=
  (ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_add'
      (computableInPolyTime_nestedMod (f := SymCountParam.mods) (by fun_prop))
      (ComputableInPolyTime.binary_two_pow.comp (by polytime)))
    (ComputableInPolyTime.binary_two_pow.comp (by fun_prop))).of_enc_eq fun _ => rfl

/-- A multi-output circuit over `Unbounded.extSignature` with `numInputs` Boolean inputs and
`numOutputs` Boolean outputs. -/
structure MultiOutACC0 where
  /-- Number of Boolean inputs `n` (encoded in unary). -/
  numInputs : ℕ
  /-- Number of Boolean outputs `M` (encoded in unary). -/
  numOutputs : ℕ
  /-- Underlying multi-output circuit over `Unbounded.extSignature`. -/
  circuit : Circuit Unbounded.extSignature numInputs numOutputs

/-- Binary-tape encoding of `MultiOutACC0`: unary `numInputs`, unary `numOutputs`, and
`Circuit.encCode Unbounded.encExtOp c.circuit.code`. -/
def encMultiOutACC0 : MultiOutACC0 ↪ List Bool :=
  ⟨fun c => encProd encUnary (encProd encUnary (Circuit.encCode Unbounded.encExtOp))
      (c.numInputs, (c.numOutputs, c.circuit.code)), by
    rintro ⟨n₁, M₁, C₁⟩ ⟨n₂, M₂, C₂⟩ h
    have ⟨hn, hp2⟩ := Prod.mk.inj <| (encProd encUnary
      (encProd encUnary (Circuit.encCode Unbounded.encExtOp))).injective h
    have ⟨hM, hc⟩ := Prod.mk.inj hp2
    subst hn hM
    exact congrArg (MultiOutACC0.mk _ _) (Circuit.code_injective hc)⟩

/-- Unfolding formula for `encMultiOutACC0`. -/
theorem encMultiOutACC0_apply (c : MultiOutACC0) :
    encMultiOutACC0 c = encProd encUnary (encProd encUnary (Circuit.encCode Unbounded.encExtOp))
      (c.numInputs, (c.numOutputs, c.circuit.code)) := by
  rfl

/-- Exact integer sum of the `c.numOutputs` Boolean outputs of `c` under `modGate m` on input `x`.
-/
@[expose] def MultiOutACC0.sumEval (c : MultiOutACC0) (m : ℕ) (x : BitString c.numInputs) : ℕ :=
  ∑ j : Fin c.numOutputs, (c.circuit.eval (Unbounded.extInterpretation (modGate m)) x j).toNat

private theorem iterate_double (k : ℕ) : (fun u : ℕ => u + u)^[k] 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    omega

/-- Materializing `2 ^ k` in unary (`encUnary`) from `k` in binary (`encNat`) runs in time
`O((k + 1) * (2 ^ k + (k + 1) ^ 2))` and space `O(2 ^ k + k)` via `k` doubling passes. -/
theorem computableInO_pow2_unary :
    ComputableInOWithOutput (fun k : ℕ => 2 ^ k) encNat encUnary
      (fun k => (k + 1) * (2 ^ k + (k + 1) ^ 2))
      (fun k => 2 ^ k + k) := by
  have hstep : ComputableInOWithOutput (fun u : ℕ => u + u) encUnary encUnary
      (fun u => u + u) (fun u => u + u) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (ComputableInOWithOutput.id' (encMid := encUnary)).append (g := fun u => u + u)
        (enc₂ := encUnary) (ComputableInOWithOutput.id' (encMid := encUnary))
        fun u => by simp only [encUnary_apply, List.replicate_append_replicate]
  have hpow : ∀ k j, j ≤ k → 2 ^ j + 2 ^ j ≤ 2 * 2 ^ k := fun k j hj => by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    omega
  have hit := (ComputableInOWithOutput.iterate
    (hn := ComputableInOWithOutput.id' (encMid := encNat))
    (hinit := ComputableInOWithOutput.const (encIn := encNat) (encMid := encUnary) 1)
    (hstep := hstep) (R := fun k => 2 * 2 ^ k) (Q := fun k => 2 * 2 ^ k) (B := fun k => 2 ^ k)
    (fun k j hj => iterate_double j ▸ hpow k j hj)
    (fun k j hj => iterate_double j ▸ hpow k j hj)
    (fun k j hj => by
      rw [iterate_double, encUnary_apply, List.length_replicate]
      exact Nat.pow_le_pow_right (by decide) hj)).of_enc_eq fun k =>
        congrArg encUnary (iterate_double k).symm
  have hlen (k : ℕ) : (encNat k).length ≤ k :=
    (encNat_apply k ▸ Nat.size_eq_bits_len k).le.trans (Nat.size_le_self k)
  refine hit.mono 6 (fun k => ?_) fun k => ?_
  · have hlk := hlen k
    have h1 := Nat.mul_le_mul_left (k + 1)
      (Nat.pow_le_pow_left (by omega : (encNat k).length + 1 ≤ k + 1) 2)
    have h2 : k ≤ (k + 1) * (k + 1) ^ 2 :=
      (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have h3 : (k + 1) * (2 * 2 ^ k + 2 ^ k + ((encNat k).length + 1) ^ 2) =
        3 * ((k + 1) * 2 ^ k) + (k + 1) * ((encNat k).length + 1) ^ 2 := by ring
    have h4 : (k + 1) * (2 ^ k + (k + 1) ^ 2) = (k + 1) * 2 ^ k + (k + 1) * (k + 1) ^ 2 := by ring
    omega
  · have := hlen k
    omega

/-- `min` of a computed binary natural (left) and a computed unary natural (right), output in unary.
Kept explicit so `Min.min` search on `encUnary` does not branch against `binary_min_unary'`. -/
theorem binary_min_unary_left' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encNat)
    (hright : ComputableInPolyTime right input encUnary) :
    ComputableInPolyTime (fun a => min (left a) (right a)) input encUnary :=
  (ComputableInPolyTime.binary_min_unary' hright hleft).of_enc_eq fun a =>
    congrArg encUnary (Nat.min_comm (left a) (right a))

end Cslib.Circuits.Boolean.SymAnd
