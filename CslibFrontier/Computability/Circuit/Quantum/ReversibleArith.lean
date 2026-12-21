/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Reversible
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.Matrix.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Reversible.Resources
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Multi-bit Bennett reversible compilation and clean uncomputation

This module implements Bennett's compute–copy–uncompute paradigm ([Bennett1973]) for multi-output
De Morgan circuits and polynomial-time classical function families over `GateCode` circuits
(NOT, CNOT, and Toffoli), together with coherent uncomputation error bounds and a concrete
modular lattice-arithmetic specialization for Regev's quantum worst-case to average-case LWE
reduction ([Regev2009], §3.2).

Given a De Morgan circuit `C` on `ℓ` inputs and `m` outputs with `G` gates, `bennettXorCodes`
compiles `C` onto `ℓ + m + G + 1` qubits: inputs reside on `0 .. ℓ - 1`, XOR targets on
`ℓ .. ℓ + m - 1`, and clean ancillas on `ℓ + m .. ℓ + m + G`. Forward evaluation runs
`Reversible.codes` relabelled to skip `ℓ .. ℓ + m - 1`, a CNOT layer XORs the `m` outputs onto
`ℓ .. ℓ + m - 1`, and reversing the forward codes restores every ancilla back to `|0⟩` without
touching the target register (`eval_reversibleXor_ket`).

Composing `F : |x⟩|y⟩|0⟩ ↦ |x⟩|y ⊕ f(x)⟩|0⟩` with `G : |u⟩|v⟩|0⟩ ↦ |u ⊕ g(v)⟩|v⟩|0⟩` cleanly
detaches the first register whenever `g(f(x)) = x` (`eval_uncompute_of_inverse`). In
superposition, if inversion succeeds on a good subset `S`, the L2 distance from the clean
uncomputed state equals the bad-branch amplitude norm (`norm_eval_uncompute_sub_good`), and both
the renormalized unit state and the full ideal superposition (when `f` is injective) lie within
`2 √(∑_{x ∉ S} ‖α_x‖²)` (`norm_eval_uncompute_sub_normalized_le`,
`norm_eval_uncompute_sub_full_le`).

Finally, `reversibleAffineShiftModPow2` instantiates the parameterized compiler for the modular
affine shift `(u, z) ↦ (M • B₀ *ᵥ u + z) mod 2^t` on fixed-width LSB-first bit vectors with
`B₀ : Cslib.LinearAlgebra.IntTable`.

## Main definitions

* `Cslib.Quantum.bennettXorWidth`, `Cslib.Quantum.bennettXorCodes`: Bennett compute–copy–uncompute
  gate codes and register width.
* `Cslib.Quantum.bennettXorCodesSwapped`: Bennett XOR codes with input and target registers
  exchanged for coherent uncomputation.
* `Cslib.Quantum.AffineShiftInstance`, `Cslib.Quantum.encAffineShiftInstance`: classical instance
  parameters `(t, M, B₀)` for modular affine shifts.
* `Cslib.Quantum.encodeVecModPow2`, `Cslib.Quantum.affineShiftModPow2Bits`: fixed-width
  LSB-first bit-vector encoding over `ZMod (2^t)` and its polynomial-time modular affine shift.

## Main results

* `Cslib.Quantum.length_bennettXorCodes_le`, `Cslib.Quantum.length_bennettXorCodesSwapped_le`:
  concrete `≤ 6 * G + m` (and swapped `≤ 6 * G + ℓ`) gate-count bounds.
* `Cslib.Quantum.classicalRun_bennettXorCodes_of_zero_ancillas`,
  `Cslib.Quantum.classicalRun_bennettXorCodesSwapped_of_zero_ancillas`,
  `Cslib.Quantum.eval_reversibleXor_ket`, `Cslib.Quantum.eval_reversibleXorSwapped_ket`: exact
  classical and computational-basis action of `bennettXorCodes` and `bennettXorCodesSwapped` with
  clean ancilla restoration and spectator-qubit preservation.
* `Cslib.Quantum.computableInPolyTime_bennettXorCodes`,
  `Cslib.Quantum.computableInPolyTime_bennettXorCodesSwapped`: polynomial-time uniform generation
  of Bennett reversible XOR circuits.
* `Cslib.Quantum.exists_reversibleXorFamily_param`:
  multi-bit Bennett reversible XOR compilation for parameterized polynomial-time classical
  function families.
* `Cslib.Quantum.eval_compose_reversibleXor_ket`, `Cslib.Quantum.eval_uncompute_of_inverse`:
  basis-state composition and clean detachment via an inverse circuit.
* `Cslib.Quantum.norm_eval_uncompute_sub_good`,
  `Cslib.Quantum.norm_eval_uncompute_sub_normalized_le`,
  `Cslib.Quantum.norm_eval_uncompute_sub_full_le`: L2 uncomputation error bounds in superposition.
* `Cslib.Quantum.reversibleAffineShiftModPow2`: uniform polynomial-time reversible XOR family for
  `(u, z) ↦ (M • B₀ *ᵥ u + z) mod 2^t`.

## References

* [C. H. Bennett, *Logical Reversibility of Computation*][Bennett1973]
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009], §3.2
-/

public section

namespace Cslib.Quantum

open Circuits Circuits.Boolean GateCode Turing.MultiTapeTM Finset
open scoped _root_.Matrix Cslib.LinearAlgebra.IntTable

/-! ### Wire relabellings and register basis states -/

/-- Wire relabelling that keeps input wires `0 .. ℓ - 1` fixed and shifts ancilla wires `q ≥ ℓ`
past the `m`-qubit target block `ℓ .. ℓ + m - 1`. -/
private def skipBlock (ℓ m q : ℕ) : ℕ :=
  if q < ℓ then q else q + m

private theorem skipBlock_ne_of_between {ℓ m q p : ℕ} (h₁ : ℓ ≤ p) (h₂ : p < ℓ + m) :
    skipBlock ℓ m q ≠ p := by
  grind [skipBlock]

private theorem skipBlock_injective (ℓ m : ℕ) : Function.Injective (skipBlock ℓ m) := by
  grind [Function.Injective, skipBlock]

/-- Embedding of `Fin (z + 1)` into `Fin W` along `skipBlock ℓ m`. -/
private def skipBlockEmb (ℓ m z W : ℕ) (hW : z + m + 1 ≤ W) :
    Fin (z + 1) ↪ Fin W :=
  ⟨fun i => ⟨skipBlock ℓ m i.val, by unfold skipBlock; split_ifs <;> omega⟩,
    fun _ _ h => Fin.ext (skipBlock_injective ℓ m (congrArg Fin.val h))⟩

private theorem skipBlockEmb_apply_val (ℓ m z W : ℕ) (hW : z + m + 1 ≤ W)
    (i : Fin (z + 1)) : (skipBlockEmb ℓ m z W hW i : ℕ) = skipBlock ℓ m i.val := rfl

/-- Wire relabelling exchanging the first block `0 .. a - 1` with the second block
`a .. a + b - 1` and leaving all higher wires fixed. -/
private def swapFirstTwo (a b q : ℕ) : ℕ :=
  if q < a then q + b else if q < a + b then q - a else q

private theorem swapFirstTwo_involutive (a b : ℕ) :
    ∀ q, swapFirstTwo b a (swapFirstTwo a b q) = q := by
  grind [swapFirstTwo]

/-- Embedding of `Fin W` into `Fin W` exchanging the first `a` and next `b` wires. -/
private def swapFirstTwoEmb (a b W : ℕ) (hW : a + b ≤ W) : Fin W ↪ Fin W :=
  ⟨fun i => ⟨swapFirstTwo a b i.val, by unfold swapFirstTwo; split_ifs <;> omega⟩,
    fun i j h => Fin.ext <| by
      have hv : swapFirstTwo a b i.val = swapFirstTwo a b j.val := congrArg Fin.val h
      calc i.val = swapFirstTwo b a (swapFirstTwo a b i.val) :=
            (swapFirstTwo_involutive a b i.val).symm
        _ = swapFirstTwo b a (swapFirstTwo a b j.val) := congrArg (swapFirstTwo b a) hv
        _ = j.val := swapFirstTwo_involutive a b j.val⟩

private theorem swapFirstTwoEmb_apply_val (a b W : ℕ) (hW : a + b ≤ W) (i : Fin W) :
    (swapFirstTwoEmb a b W hW i : ℕ) = swapFirstTwo a b i.val := rfl

private theorem glue_swapFirstTwoEmb {a b W : ℕ} (hab : a + b ≤ W) (hba : b + a ≤ W)
    (Z Y : Fin W → Bool) :
    glue (swapFirstTwoEmb a b W hab) Z Y = Z ∘ swapFirstTwoEmb b a W hba := by
  funext i
  have hi : swapFirstTwoEmb a b W hab (swapFirstTwoEmb b a W hba i) = i :=
    Fin.ext (swapFirstTwo_involutive b a i.val)
  conv_lhs => rw [← hi]
  exact glue_apply_emb _ Z Y _

/-- Bit `p` of the concatenated register state `|x⟩|y⟩|0...0⟩`. -/
private theorem readBit_inputState_append {ℓ m W : ℕ} (hW : ℓ + m ≤ W)
    (x : BitString ℓ) (y : BitString m) (p : ℕ) :
    readBit (inputState W (List.ofFn x ++ List.ofFn y)) p =
      if h₁ : p < ℓ then x ⟨p, h₁⟩
      else if h₂ : p < ℓ + m then y ⟨p - ℓ, by omega⟩
      else false := by
  rw [readBit_inputState (by simpa using hW), List.getD_eq_getElem?_getD]
  split_ifs with h₁ h₂
  · simp [List.getElem?_append_left, h₁]
  · simp [List.getElem?_append_right (l₁ := List.ofFn x) (by simpa using not_lt.mp h₁),
      show p - ℓ < m by omega]
  · rw [List.getElem?_eq_none (by simpa using not_lt.mp h₂), Option.getD_none]

/-- Writing `y'` on the target block `ℓ .. ℓ + m - 1` of `|x⟩|y⟩|0...0⟩` replaces `y` by `y'`. -/
private theorem glue_blockEmb_inputState_append {ℓ m W : ℕ} (hW : ℓ + m ≤ W)
    (x : BitString ℓ) (y y' : BitString m) :
    glue (blockEmb ℓ hW) y' (inputState W (List.ofFn x ++ List.ofFn y)) =
      inputState W (List.ofFn x ++ List.ofFn y') := by
  funext p
  rw [glue_blockEmb_apply hW, ← readBit_fin (inputState W (List.ofFn x ++ List.ofFn y)),
    ← readBit_fin (inputState W (List.ofFn x ++ List.ofFn y')),
    readBit_inputState_append hW x y, readBit_inputState_append hW x y']
  split_ifs <;> first | rfl | omega

/-- Distinct pairs `(x, y)` yield distinct basis strings `inputState W (ofFn x ++ ofFn y)`. -/
private theorem inputState_append_inj {ℓ m W : ℕ} (hW : ℓ + m ≤ W)
    {x₁ x₂ : BitString ℓ} {y₁ y₂ : BitString m}
    (h : inputState W (List.ofFn x₁ ++ List.ofFn y₁) =
      inputState W (List.ofFn x₂ ++ List.ofFn y₂)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hbit (p : ℕ) := congrArg (fun z => readBit z p) h
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · simpa [readBit_inputState_append hW, i.isLt] using hbit i.val
  · simpa [readBit_inputState_append hW, show ¬ ℓ + i.val < ℓ by omega,
      show ℓ + i.val < ℓ + m by omega] using hbit (ℓ + i.val)

/-- Swapping the first `ℓ` and next `m` wires of `|x⟩|y⟩|0...0⟩` gives `|y⟩|x⟩|0...0⟩`. -/
private theorem inputState_append_comp_swapFirstTwoEmb {ℓ m W : ℕ} (hW : m + ℓ ≤ W)
    (x : BitString ℓ) (y : BitString m) :
    inputState W (List.ofFn x ++ List.ofFn y) ∘ swapFirstTwoEmb m ℓ W hW =
      inputState W (List.ofFn y ++ List.ofFn x) := by
  funext p
  rw [Function.comp_apply, ← readBit_fin (inputState W (List.ofFn x ++ List.ofFn y)),
    ← readBit_fin (inputState W (List.ofFn y ++ List.ofFn x)), swapFirstTwoEmb_apply_val,
    readBit_inputState_append (by omega), readBit_inputState_append hW]
  unfold swapFirstTwo
  split_ifs <;> first | rfl | omega | exact congrArg y (Fin.ext (Nat.add_sub_cancel p.val ℓ))

/-! ### Multi-bit Bennett reversible XOR compilation -/

/-- Register width for Bennett reversible XOR compilation of a De Morgan circuit on `ℓ` inputs
and `m` outputs: `ℓ` inputs, `m` XOR targets, `code.1.length` gate wires, and `1` zero wire. -/
@[expose] def bennettXorWidth (ℓ m : ℕ) (code : List (Op × List ℕ) × List ℕ) : ℕ :=
  ℓ + m + code.1.length + 1

/-- Bennett compute–copy–uncompute gate codes for a De Morgan circuit code on `ℓ` inputs and `m`
outputs ([Bennett1973]): forward evaluation on wires `0 .. ℓ - 1` and ancillas
`ℓ + m .. ℓ + m + code.1.length`, CNOT copy of the `m` outputs into `ℓ .. ℓ + m - 1`, and
reversed forward evaluation to restore all ancillas cleanly back to `|0⟩`. -/
def bennettXorCodes (ℓ m : ℕ) (code : List (Op × List ℕ) × List ℕ) : List GateCode :=
  let z := ℓ + code.1.length
  let evalG := (Reversible.codes ℓ z code.1).map (GateCode.relabel (skipBlock ℓ m))
  let copyG := (List.range m).map fun j =>
    ⟨false, ℓ + j, [skipBlock ℓ m (Reversible.outQubit z (code.2.getD j 0))]⟩
  evalG ++ copyG ++ evalG.reverse

/-- Swapped-register Bennett XOR gate codes taking input on wires `ℓ .. ℓ + m - 1` and XORing
into wires `0 .. ℓ - 1`, with clean ancillas on `ℓ + m .. w - 1`. -/
def bennettXorCodesSwapped (ℓ m : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    List GateCode :=
  (bennettXorCodes m ℓ code).map (GateCode.relabel (swapFirstTwo m ℓ))

/-- Concrete gate-count bound for `bennettXorCodes`: at most `6 * G + m` elementary gates. -/
theorem length_bennettXorCodes_le (ℓ m : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    (bennettXorCodes ℓ m code).length ≤ 6 * code.1.length + m := by
  have h := Reversible.length_codes_le ℓ (ℓ + code.1.length) code.1
  simp only [bennettXorCodes, List.length_append, List.length_reverse, List.length_map,
    List.length_range]
  omega

/-- Swapping input and target blocks preserves the gate count of `bennettXorCodes`. -/
@[simp] theorem length_bennettXorCodesSwapped (ℓ m : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    (bennettXorCodesSwapped ℓ m code).length = (bennettXorCodes m ℓ code).length :=
  List.length_map _

/-- Concrete gate-count bound for `bennettXorCodesSwapped`: at most `6 * G + ℓ` elementary gates. -/
theorem length_bennettXorCodesSwapped_le (ℓ m : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    (bennettXorCodesSwapped ℓ m code).length ≤ 6 * code.1.length + ℓ := by
  rw [length_bennettXorCodesSwapped]
  exact length_bennettXorCodes_le m ℓ code

/-- Every gate in `bennettXorCodes` is classical and well formed on any register of width at
least `bennettXorWidth ℓ m code`. -/
theorem isClassical_bennettXorCodes {ℓ m W : ℕ} {code : List (Op × List ℕ) × List ℕ}
    (hW : bennettXorWidth ℓ m code ≤ W) :
    IsClassical W (bennettXorCodes ℓ m code) := by
  change ℓ + m + code.1.length + 1 ≤ W at hW
  have heval := isClassical_map_relabel (skipBlockEmb ℓ m (ℓ + code.1.length) W (by omega))
    (skipBlock ℓ m) (fun _ => rfl) (Reversible.isClassical_codes le_rfl (Nat.lt_succ_self _))
  refine IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨heval, ?_⟩, heval.reverse⟩
  refine isClassical_cnotCopy _ _ (fun _ hj => by omega) (fun j _ => ?_)
    (fun _ hj => (skipBlock_ne_of_between (by omega) (by omega)).symm)
  have := Nat.min_le_left (ℓ + code.1.length) (code.2.getD j 0)
  grind [skipBlock, Reversible.outQubit]

/-- Pulling back a register state with zeroed ancillas along `skipBlockEmb` exposes the `ℓ` input
bits padded with `false`. -/
private theorem readBit_comp_skipBlockEmb {ℓ m z W : ℕ} (hℓz : ℓ ≤ z) (hW : z + m + 1 ≤ W)
    (X : Fin W → Bool) (hanc : ∀ k ≤ z - ℓ, readBit X (ℓ + m + k) = false) (p : ℕ) :
    readBit (X ∘ skipBlockEmb ℓ m z W hW) p =
      (List.ofFn fun i : Fin ℓ => readBit X i.val).getD p false := by
  by_cases hp : p < z + 1
  · rw [readBit_of_lt _ hp, Function.comp_apply, ← readBit_fin X, skipBlockEmb_apply_val,
      List.getD_eq_getElem?_getD]
    dsimp only [skipBlock]
    split_ifs with hℓ
    · simp [hℓ]
    · rw [show p + m = ℓ + m + (p - ℓ) by omega, hanc (p - ℓ) (by omega),
        List.getElem?_eq_none (by simpa using not_lt.mp hℓ), Option.getD_none]
  · rw [readBit_of_le _ (not_lt.mp hp),
      List.getD_eq_default _ _ (by simpa using show ℓ ≤ p by omega)]

/-- Classical basis-state action of `bennettXorCodes` on any state whose ancilla block
`ℓ + m .. ℓ + m + C.code.1.length` starts at `false`: XORs `C.eval` into the target block
`ℓ .. ℓ + m - 1` and restores every wire outside the target block (including all ancillas and
spectator wires above `bennettXorWidth`) to its initial value. -/
theorem classicalRun_bennettXorCodes_of_zero_ancillas {ℓ m W : ℕ}
    (C : Circuits.Circuit signature ℓ m) (hW : bennettXorWidth ℓ m C.code ≤ W)
    (X : Fin W → Bool)
    (hanc : ∀ k ≤ C.code.1.length, readBit X (ℓ + m + k) = false) :
    classicalRun (bennettXorCodes ℓ m C.code) X =
      glue (blockEmb ℓ (by dsimp [bennettXorWidth] at hW; omega))
        ((fun j : Fin m => readBit X (ℓ + j.val)) +
          C.eval interpretation (fun i : Fin ℓ => readBit X i.val)) X := by
  change ℓ + m + C.code.1.length + 1 ≤ W at hW
  set z := ℓ + C.code.1.length
  set eEval := skipBlockEmb ℓ m z W (by omega)
  set eTgt := blockEmb (m := m) (N := W) ℓ (by omega)
  have hcls := Reversible.isClassical_codes (n := ℓ) (z := z) (gates := C.code.1)
    le_rfl (Nat.lt_succ_self z)
  have hX₁_eq := classicalRun_map_relabel eEval (skipBlock ℓ m) (fun _ => rfl) hcls X
  obtain ⟨hcopy₁, hcopy₂⟩ := readBit_classicalRun_cnotCopy (m := W) (k := m)
    (fun j => ℓ + j) (fun j => skipBlock ℓ m (Reversible.outQubit z (C.code.2.getD j 0)))
    (fun _ hj => by omega) (fun _ _ _ _ h => by omega)
    (fun _ hi _ _ => (skipBlock_ne_of_between (by omega) (by omega)).symm)
    (classicalRun ((Reversible.codes ℓ z C.code.1).map (GateCode.relabel (skipBlock ℓ m))) X)
  have hnot (q : ℕ) (j : Fin m) : skipBlock ℓ m q ≠ (eTgt j : ℕ) := by
    have : (eTgt j : ℕ) = j.val + ℓ := by simp [eTgt]
    exact skipBlock_ne_of_between (by omega) (by omega)
  rw [bennettXorCodes, classicalRun_append, classicalRun_append]
  refine (congrArg (classicalRun _) (funext fun p => ?_)).trans
    ((classicalRun_glue eTgt (fun g hg j => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
      exact (hnot _ j).symm) (fun g hg j hmem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
      obtain ⟨_, _, hc⟩ := List.mem_map.mp hmem
      exact hnot _ j hc) _ _).trans <| by
      rw [classicalRun_reverse_self
        (isClassical_map_relabel eEval (skipBlock ℓ m) (fun _ => rfl) hcls) X])
  rw [glue_blockEmb_apply (by omega), ← readBit_fin (classicalRun _ _)]
  split_ifs with hblk
  · let j : Fin m := ⟨p.val - ℓ, by omega⟩
    have hout_z : (C.outputs j).toNat ≤ z :=
      (C.outputs j).toNat_lt.le.trans (Nat.add_le_add_left C.length_code_fst.ge ℓ)
    let idx : Fin (z + 1) := ⟨(C.outputs j).toNat, Nat.lt_succ_of_le hout_z⟩
    conv_lhs => rw [← Nat.add_sub_cancel' hblk.1]
    rw [hcopy₁ j.val j.isLt, hX₁_eq,
      readBit_glue_of_forall_ne eEval _ X fun _ => skipBlock_ne_of_between (by omega) (by omega),
      show C.code.2.getD j.val 0 = (C.outputs j).toNat by
        simp [Circuits.Circuit.code, List.getD_eq_getElem?_getD, j.isLt],
      Reversible.outQubit, min_eq_right hout_z, ← skipBlockEmb_apply_val ℓ m z W (by omega) idx,
      readBit_fin, glue_apply_emb,
      ← readBit_fin (classicalRun (Reversible.codes ℓ z C.code.1) (X ∘ eEval)) idx,
      Reversible.readBit_classicalRun_codes le_rfl (Nat.lt_succ_self z) (by simp)
        (readBit_comp_skipBlockEmb (Nat.le_add_right ℓ _) (by omega) X (by simpa [z] using hanc)),
      Pi.add_apply, Circuits.Circuit.eval_eq_evalOutput, Circuits.Boolean.evalOutput]
    rfl
  · rw [← readBit_fin (classicalRun _ X) p]
    exact hcopy₂ p.val fun _ hi => by omega

/-- Classical action of `bennettXorCodes` on the zero-ancilla input state `|x⟩|y⟩|0...0⟩`. -/
private theorem classicalRun_bennettXorCodes_inputState {ℓ m W : ℕ}
    (C : Circuits.Circuit signature ℓ m) (hW : bennettXorWidth ℓ m C.code ≤ W)
    (x : BitString ℓ) (y : BitString m) :
    classicalRun (bennettXorCodes ℓ m C.code) (inputState W (List.ofFn x ++ List.ofFn y)) =
      inputState W (List.ofFn x ++ List.ofFn (y + C.eval interpretation x)) := by
  change ℓ + m + C.code.1.length + 1 ≤ W at hW
  rw [classicalRun_bennettXorCodes_of_zero_ancillas C hW _ fun k _ => by
    simp only [readBit_inputState_append (by omega : ℓ + m ≤ W),
      dite_eq_right (show ¬ ℓ + m + k < ℓ by omega),
      dite_eq_right (show ¬ ℓ + m + k < ℓ + m by omega)]]
  simp only [readBit_inputState_append (by omega : ℓ + m ≤ W), Fin.is_lt, ↓reduceDIte,
    show ∀ j : Fin m, ¬ ℓ + j.val < ℓ by omega, show ∀ j : Fin m, ℓ + j.val < ℓ + m by omega,
    Nat.add_sub_cancel_left, Fin.eta, glue_blockEmb_inputState_append (by omega : ℓ + m ≤ W)]

/-- **Exact computational-basis action of `bennettXorCodes` (`eval_reversibleXor_ket`)**: on
`|x⟩|y⟩|0...0⟩`, the Bennett-compiled circuit XORs `C.eval x` into the `y` register and cleanly
restores every ancilla back to `|0⟩`. -/
theorem eval_reversibleXor_ket {ℓ m W : ℕ} (C : Circuits.Circuit signature ℓ m)
    (hW : bennettXorWidth ℓ m C.code ≤ W) (x : BitString ℓ) (y : BitString m) :
    (Circuit.ofCodes W (bennettXorCodes ℓ m C.code)).eval
      (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
      ket (inputState W (List.ofFn x ++ List.ofFn (y + C.eval interpretation x))) := by
  rw [Circuit.eval_ofCodes_ket (isClassical_bennettXorCodes hW),
    classicalRun_bennettXorCodes_inputState C hW x y]

/-- Swapped-register Bennett XOR codes are classical on any register of width at least
`bennettXorWidth m ℓ code`. -/
theorem isClassical_bennettXorCodesSwapped {ℓ m W : ℕ} {code : List (Op × List ℕ) × List ℕ}
    (hW : bennettXorWidth m ℓ code ≤ W) :
    IsClassical W (bennettXorCodesSwapped ℓ m code) :=
  isClassical_map_relabel
    (swapFirstTwoEmb m ℓ W ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hW)))
    (swapFirstTwo m ℓ) (fun _ => rfl) (isClassical_bennettXorCodes hW)

/-- Classical basis-state action of `bennettXorCodesSwapped` on any state whose ancilla block
`ℓ + m .. ℓ + m + C.code.1.length` starts at `false`: XORs `C.eval` (read from wires
`ℓ .. ℓ + m - 1`) into the first block `0 .. ℓ - 1` and restores every wire outside `0 .. ℓ - 1`
(including all ancillas and spectator wires above `bennettXorWidth`) to its initial value. -/
theorem classicalRun_bennettXorCodesSwapped_of_zero_ancillas {ℓ m W : ℕ}
    (C : Circuits.Circuit signature m ℓ) (hW : bennettXorWidth m ℓ C.code ≤ W)
    (X : Fin W → Bool)
    (hanc : ∀ k ≤ C.code.1.length, readBit X (ℓ + m + k) = false) :
    classicalRun (bennettXorCodesSwapped ℓ m C.code) X =
      glue (blockEmb 0 (by dsimp [bennettXorWidth] at hW; omega))
        ((fun i : Fin ℓ => readBit X i.val) +
          C.eval interpretation (fun j : Fin m => readBit X (ℓ + j.val))) X := by
  change m + ℓ + C.code.1.length + 1 ≤ W at hW
  set eSw := swapFirstTwoEmb m ℓ W (by omega)
  have hread (p : ℕ) (hp : p < W) : readBit (X ∘ eSw) p = readBit X (swapFirstTwo m ℓ p) := by
    rw [readBit_of_lt _ hp, Function.comp_apply, ← readBit_fin X, swapFirstTwoEmb_apply_val]
  rw [bennettXorCodesSwapped,
    classicalRun_map_relabel eSw (swapFirstTwo m ℓ) (fun _ => rfl)
      (isClassical_bennettXorCodes hW) X,
    glue_swapFirstTwoEmb (by omega) (by omega),
    classicalRun_bennettXorCodes_of_zero_ancillas C hW (X ∘ eSw) fun k hk => by
      rw [hread _ (by omega), show swapFirstTwo m ℓ (m + ℓ + k) = ℓ + m + k by grind [swapFirstTwo]]
      exact hanc k hk,
    show (fun j : Fin m => readBit (X ∘ eSw) j.val) = fun j : Fin m => readBit X (ℓ + j.val) from
      funext fun j => by
        rw [hread _ (by omega), show swapFirstTwo m ℓ j.val = ℓ + j.val by grind [swapFirstTwo]],
    show (fun i : Fin ℓ => readBit (X ∘ eSw) (m + i.val)) = fun i : Fin ℓ => readBit X i.val from
      funext fun i => by
        rw [hread _ (by omega), show swapFirstTwo m ℓ (m + i.val) = i.val by grind [swapFirstTwo]]]
  funext p
  rw [Function.comp_apply, glue_blockEmb_apply (by omega), glue_blockEmb_apply (by omega)]
  split_ifs with h₁ h₂ h₂
  · exact congrArg _ (Fin.ext (by grind [swapFirstTwoEmb_apply_val, swapFirstTwo]))
  · grind [swapFirstTwoEmb_apply_val, swapFirstTwo]
  · grind [swapFirstTwoEmb_apply_val, swapFirstTwo]
  · exact congrArg X (Fin.ext (swapFirstTwo_involutive ℓ m p.val))

/-- Exact computational-basis action of `bennettXorCodesSwapped`: on `|u⟩|v⟩|0...0⟩`, it XORs
`C.eval v` into the first register `u` and restores all ancillas cleanly back to `|0⟩`. -/
theorem eval_reversibleXorSwapped_ket {ℓ m W : ℕ} (C : Circuits.Circuit signature m ℓ)
    (hW : bennettXorWidth m ℓ C.code ≤ W) (u : BitString ℓ) (v : BitString m) :
    (Circuit.ofCodes W (bennettXorCodesSwapped ℓ m C.code)).eval
      (ket (inputState W (List.ofFn u ++ List.ofFn v))) =
      ket (inputState W (List.ofFn (u + C.eval interpretation v) ++ List.ofFn v)) := by
  change m + ℓ + C.code.1.length + 1 ≤ W at hW
  rw [Circuit.eval_ofCodes_ket (isClassical_bennettXorCodesSwapped hW), bennettXorCodesSwapped,
    classicalRun_map_relabel (swapFirstTwoEmb m ℓ W (by omega)) (swapFirstTwo m ℓ) (fun _ => rfl)
      (isClassical_bennettXorCodes hW),
    inputState_append_comp_swapFirstTwoEmb (by omega) u v,
    classicalRun_bennettXorCodes_inputState C hW v u,
    glue_swapFirstTwoEmb (by omega) (by omega),
    inputState_append_comp_swapFirstTwoEmb (by omega) v (u + C.eval interpretation v)]

/-! ### Polynomial-time uniformity of Bennett reversible compilation -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

@[local fun_prop]
private theorem computableInPolyTime_skipBlock {ℓ m q : γ → ℕ}
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun c => skipBlock (ℓ c) (m c) (q c)) enc encUnary := by
  polytime [skipBlock]

@[local fun_prop]
private theorem computableInPolyTime_swapFirstTwo {a b q : γ → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun c => swapFirstTwo (a c) (b c) (q c)) enc encUnary := by
  polytime [swapFirstTwo]

/-- Register width for Bennett XOR compilation is computable in polynomial time (in unary). -/
@[fun_prop]
theorem computableInPolyTime_bennettXorWidth {ℓ m : γ → ℕ}
    {code : γ → List (Op × List ℕ) × List ℕ}
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hcode : ComputableInPolyTime code enc encCode) :
    ComputableInPolyTime (fun c => bennettXorWidth (ℓ c) (m c) (code c)) enc encUnary := by
  polytime [bennettXorWidth]

/-- **Bennett reversible XOR compilation runs in polynomial time.** -/
@[fun_prop]
theorem computableInPolyTime_bennettXorCodes {ℓ m : γ → ℕ}
    {code : γ → List (Op × List ℕ) × List ℕ}
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hcode : ComputableInPolyTime code enc encCode) :
    ComputableInPolyTime (fun c => bennettXorCodes (ℓ c) (m c) (code c))
      enc (encList encGateCode) := by
  polytime [bennettXorCodes, GateCode.relabel]

/-- Swapped-register Bennett reversible XOR compilation runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bennettXorCodesSwapped {ℓ m : γ → ℕ}
    {code : γ → List (Op × List ℕ) × List ℕ}
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hcode : ComputableInPolyTime code enc encCode) :
    ComputableInPolyTime (fun c => bennettXorCodesSwapped (ℓ c) (m c) (code c))
      enc (encList encGateCode) := by
  polytime [bennettXorCodesSwapped, GateCode.relabel]

end PolyTime

/-- **Parameterized multi-bit Bennett reversible XOR compilation**: any polynomial-time classical
function family `F : α × List Bool → List Bool` compiles, for polynomial-time unary input and
output widths `n a` and `m a`, into a polynomial-time uniform family of classical `GateCode`
circuits `C a` on `w a ≥ n a + m a` qubits that XORs the first `m a` bits of `F (a, List.ofFn x)`
(zero-padded via `Cslib.BitString.ofList (m a)`) into the target register with clean ancilla
uncomputation and a polynomial size bound. -/
theorem exists_reversibleXorFamily_param {α : Type} {enc : α ↪ List Bool}
    {n m : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encProd enc encBits) encBits) :
    ∃ (w : α → ℕ) (C : α → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime C enc (encList encGateCode) ∧
      (∀ a, n a + m a ≤ w a) ∧
      (∀ a, (C a).length ≤ 6 * p.eval (enc a).length + m a) ∧
      (∀ a, IsClassical (w a) (C a)) ∧
      (∀ a W, w a ≤ W → ∀ (x : BitString (n a)) (y : BitString (m a)),
        (Circuit.ofCodes W (C a)).eval
          (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
          ket (inputState W (List.ofFn x ++
            List.ofFn (y + Cslib.BitString.ofList (m a) (F (a, List.ofFn x)))))) := by
  obtain ⟨circuits, hcode, hsem⟩ :=
    Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily hn hm hF
  obtain ⟨p, hp⟩ := (ComputableInPolyTime.polyBounded
    ((ComputableInPolyTime.length_list encGate).comp hcode.fst')).exists_polynomial
  exact ⟨fun a => bennettXorWidth (n a) (m a) (circuits a).code,
    fun a => bennettXorCodes (n a) (m a) (circuits a).code, p,
    computableInPolyTime_bennettXorWidth hn hm hcode,
    computableInPolyTime_bennettXorCodes hn hm hcode,
    fun a => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
    fun a => (length_bennettXorCodes_le _ _ _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (hp a)) _),
    fun a => isClassical_bennettXorCodes le_rfl, fun a W hW x y => by
      simpa only [(funext (hsem a x) :
        (circuits a).eval interpretation x = Cslib.BitString.ofList (m a) (F (a, List.ofFn x)))]
        using eval_reversibleXor_ket (circuits a) hW x y⟩

/-! ### Reversible bijection and L2 uncomputation error bounds -/

/-- Composing a forward XOR circuit `F : |x⟩|y⟩|0⟩ ↦ |x⟩|y ⊕ f(x)⟩|0⟩` with a backward XOR
circuit `G : |u⟩|v⟩|0⟩ ↦ |u ⊕ g(v)⟩|v⟩|0⟩` maps `|x⟩|0⟩|0⟩` to `|x ⊕ g(f(x))⟩|f(x)⟩|0⟩`. -/
theorem eval_compose_reversibleXor_ket {ℓ m w : ℕ} {F G : Circuit w}
    {f : BitString ℓ → BitString m} {g : BitString m → BitString ℓ}
    (hF : ∀ x y, F.eval (ket (inputState w (List.ofFn x ++ List.ofFn y))) =
      ket (inputState w (List.ofFn x ++ List.ofFn (y + f x))))
    (hG : ∀ u v, G.eval (ket (inputState w (List.ofFn u ++ List.ofFn v))) =
      ket (inputState w (List.ofFn (u + g v) ++ List.ofFn v)))
    (x : BitString ℓ) :
    (F ++ G).eval (ket (inputState w (List.ofFn x ++ List.ofFn (0 : BitString m)))) =
      ket (inputState w (List.ofFn (x + g (f x)) ++ List.ofFn (f x))) := by
  rw [Circuit.eval_append, hF x 0, zero_add, hG x (f x)]

/-- **Reversible bijection / uncomputation theorem (`eval_uncompute_of_inverse`)**: whenever
`g (f x) = x`, composing `F` and `G` cleanly detaches the first register as `|0⟩|f(x)⟩|0⟩`. -/
theorem eval_uncompute_of_inverse {ℓ m w : ℕ} {F G : Circuit w}
    {f : BitString ℓ → BitString m} {g : BitString m → BitString ℓ}
    (hF : ∀ x y, F.eval (ket (inputState w (List.ofFn x ++ List.ofFn y))) =
      ket (inputState w (List.ofFn x ++ List.ofFn (y + f x))))
    (hG : ∀ u v, G.eval (ket (inputState w (List.ofFn u ++ List.ofFn v))) =
      ket (inputState w (List.ofFn (u + g v) ++ List.ofFn v)))
    {x : BitString ℓ} (hinv : g (f x) = x) :
    (F ++ G).eval (ket (inputState w (List.ofFn x ++ List.ofFn (0 : BitString m)))) =
      ket (inputState w (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f x))) := by
  rw [eval_compose_reversibleXor_ket hF hG x, hinv, BitString.add_self]

/-- Euclidean norm of a linear combination of kets indexed by a map injective on `S`. -/
private theorem norm_sum_smul_ket_of_injOn {ι : Type*} {w : ℕ}
    {S : Finset ι} {b : ι → BitString w} (hb : Set.InjOn b S) (α : ι → ℂ) :
    ‖∑ x ∈ S, α x • ket (b x)‖ = Real.sqrt (∑ x ∈ S, ‖α x‖ ^ 2) := by
  have horth : Orthonormal ℂ (fun x : S => ket (b x.val)) :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).comp (fun x : S => b x.val)
      fun x y h => Subtype.ext (hb x.property y.property h)
  refine (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt ?_)
  rw [← Finset.sum_attach S, ← @inner_self_eq_norm_sq ℂ,
    Orthonormal.inner_sum horth (fun x => α x.val) (fun x => α x.val) S.attach, map_sum,
    ← Finset.sum_attach S (fun x => ‖α x‖ ^ 2)]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [RCLike.conj_mul, ← map_pow, RCLike.ofReal_re]

/-- **Exact L2 uncomputation error identity**: on any superposition `∑ x, α x |x⟩|0⟩|0⟩`, if
`g (f x) = x` on `S`, the distance from `(F ++ G).eval ψ` to the clean good-branch state
`∑ x ∈ S, α x |0⟩|f(x)⟩|0⟩` equals `√(∑ x ∈ Sᶜ, ‖α x‖²)`. -/
theorem norm_eval_uncompute_sub_good {ℓ m w : ℕ} (hw : ℓ + m ≤ w) {F G : Circuit w}
    {f : BitString ℓ → BitString m} {g : BitString m → BitString ℓ}
    (hF : ∀ x y, F.eval (ket (inputState w (List.ofFn x ++ List.ofFn y))) =
      ket (inputState w (List.ofFn x ++ List.ofFn (y + f x))))
    (hG : ∀ u v, G.eval (ket (inputState w (List.ofFn u ++ List.ofFn v))) =
      ket (inputState w (List.ofFn (u + g v) ++ List.ofFn v)))
    (S : Finset (BitString ℓ)) (hinv : ∀ x ∈ S, g (f x) = x) (α : BitString ℓ → ℂ) :
    ‖(F ++ G).eval
        (∑ x : BitString ℓ, α x • ket (inputState w (List.ofFn x ++ List.ofFn (0 : BitString m)))) -
      ∑ x ∈ S, α x • ket (inputState w (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f x)))‖ =
      Real.sqrt (∑ x ∈ Sᶜ, ‖α x‖ ^ 2) := by
  let bIn (x : BitString ℓ) := inputState w (List.ofFn x ++ List.ofFn (0 : BitString m))
  rw [← Finset.sum_add_sum_compl S fun x => α x • ket (bIn x), map_add, map_sum,
    Finset.sum_congr rfl fun x hx => by rw [map_smul, eval_uncompute_of_inverse hF hG (hinv x hx)],
    add_sub_cancel_left, Circuit.norm_eval]
  exact norm_sum_smul_ket_of_injOn (b := bIn) (fun _ _ _ _ h => (inputState_append_inj hw h).1) α

/-- **Normalized L2 uncomputation error bound**: for a unit superposition (`∑ x, ‖α x‖² = 1`)
with positive good-branch weight `Z² = ∑ x ∈ S, ‖α x‖²`, the distance from `(F ++ G).eval ψ` to
the unit clean state `Z⁻¹ • ∑ x ∈ S, α x |0⟩|f(x)⟩|0⟩` is at most
`2 * √(∑ x ∈ Sᶜ, ‖α x‖²)`. -/
theorem norm_eval_uncompute_sub_normalized_le {ℓ m w : ℕ} (hw : ℓ + m ≤ w) {F G : Circuit w}
    {f : BitString ℓ → BitString m} {g : BitString m → BitString ℓ}
    (hF : ∀ x y, F.eval (ket (inputState w (List.ofFn x ++ List.ofFn y))) =
      ket (inputState w (List.ofFn x ++ List.ofFn (y + f x))))
    (hG : ∀ u v, G.eval (ket (inputState w (List.ofFn u ++ List.ofFn v))) =
      ket (inputState w (List.ofFn (u + g v) ++ List.ofFn v)))
    (S : Finset (BitString ℓ)) (hinv : ∀ x ∈ S, g (f x) = x) (α : BitString ℓ → ℂ)
    (hunit : ∑ x : BitString ℓ, ‖α x‖ ^ 2 = 1) (hpos : 0 < ∑ x ∈ S, ‖α x‖ ^ 2) :
    let φGood : Qubits w :=
      ∑ x ∈ S, α x • ket (inputState w (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f x)))
    let Z : ℝ := Real.sqrt (∑ x ∈ S, ‖α x‖ ^ 2)
    ‖(F ++ G).eval
        (∑ x : BitString ℓ, α x • ket (inputState w (List.ofFn x ++ List.ofFn (0 : BitString m)))) -
      ((Z⁻¹ : ℝ) : ℂ) • φGood‖ ≤
      2 * Real.sqrt (∑ x ∈ Sᶜ, ‖α x‖ ^ 2) := by
  intro φGood Z
  set p : ℝ := ∑ x ∈ Sᶜ, ‖α x‖ ^ 2
  set q : ℝ := ∑ x ∈ S, ‖α x‖ ^ 2
  have hp_nn : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hqp : q + p = 1 := (Finset.sum_add_sum_compl S _).trans hunit
  have hZ_pos : 0 < Z := Real.sqrt_pos.mpr hpos
  have hφ_norm : ‖φGood‖ = Z :=
    norm_sum_smul_ket_of_injOn
      (b := fun x => inputState w (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f x)))
      (fun a ha b hb h => by rw [← hinv a ha, ← hinv b hb, (inputState_append_inj hw h).2]) α
  have hrenorm : ‖φGood - ((Z⁻¹ : ℝ) : ℂ) • φGood‖ = 1 - Z := by
    rw [show φGood - ((Z⁻¹ : ℝ) : ℂ) • φGood = ((1 - Z⁻¹ : ℝ) : ℂ) • φGood by simp [sub_smul],
      norm_smul, Complex.norm_real, Real.norm_eq_abs, hφ_norm,
      abs_of_nonpos (by linarith [(one_le_inv₀ hZ_pos).mpr (Real.sqrt_le_one.2 (by linarith))]),
      neg_sub, sub_mul, inv_mul_cancel₀ hZ_pos.ne', one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ φGood _).trans ?_
  rw [norm_eval_uncompute_sub_good hw hF hG S hinv α, hrenorm]
  nlinarith [Real.sq_sqrt hpos.le, Real.sq_sqrt hp_nn, Real.sqrt_nonneg p, Real.sqrt_nonneg q]

/-- **Full-sum L2 uncomputation error bound**: when `f` is injective, the distance from
`(F ++ G).eval ψ` to the ideal full uncomputed superposition
`∑ x, α x |0⟩|f(x)⟩|0⟩` is at most `2 * √(∑ x ∈ Sᶜ, ‖α x‖²)`. -/
theorem norm_eval_uncompute_sub_full_le {ℓ m w : ℕ} (hw : ℓ + m ≤ w) {F G : Circuit w}
    {f : BitString ℓ → BitString m} {g : BitString m → BitString ℓ}
    (hf_inj : Function.Injective f)
    (hF : ∀ x y, F.eval (ket (inputState w (List.ofFn x ++ List.ofFn y))) =
      ket (inputState w (List.ofFn x ++ List.ofFn (y + f x))))
    (hG : ∀ u v, G.eval (ket (inputState w (List.ofFn u ++ List.ofFn v))) =
      ket (inputState w (List.ofFn (u + g v) ++ List.ofFn v)))
    (S : Finset (BitString ℓ)) (hinv : ∀ x ∈ S, g (f x) = x) (α : BitString ℓ → ℂ) :
    ‖(F ++ G).eval
        (∑ x : BitString ℓ,
          α x • ket (inputState w (List.ofFn x ++ List.ofFn (0 : BitString m)))) -
      ∑ x : BitString ℓ,
        α x • ket (inputState w (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f x)))‖ ≤
      2 * Real.sqrt (∑ x ∈ Sᶜ, ‖α x‖ ^ 2) := by
  let bOut (x : BitString ℓ) := inputState w (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f x))
  rw [← Finset.sum_add_sum_compl S fun x => α x • ket (bOut x), ← sub_sub]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_eval_uncompute_sub_good hw hF hG S hinv α,
    norm_sum_smul_ket_of_injOn (b := bOut) (fun _ _ _ _ h => hf_inj (inputState_append_inj hw h).2)
      α, two_mul]

/-! ### Concrete specialization: modular affine shift `(u, z) ↦ (M • B₀ *ᵥ u + z) mod 2^t` -/

/-- Classical instance parameters for the modular affine shift
`(u, z) ↦ (M • B₀ *ᵥ u + z) mod 2^t` over `ZMod (2^t)` ([Regev2009], §3.2). -/
@[ext]
structure AffineShiftInstance where
  /-- Bit width `t` per coordinate (modulus `Q = 2^t`). -/
  bitWidth : ℕ
  /-- Integer scalar multiplier `M`. -/
  scale : ℤ
  /-- Integer basis matrix `B₀ : Cslib.LinearAlgebra.IntTable`. -/
  basis : Cslib.LinearAlgebra.IntTable
  deriving @[expose] DecidableEq, Repr

/-- Encoding of `AffineShiftInstance`: unary bit width `t`, binary signed scalar `M`, and
`Cslib.LinearAlgebra.IntTable.enc` for `B₀`. -/
enc_structure encAffineShiftInstance : AffineShiftInstance where
  bitWidth : encUnary,
  scale : encIntBin,
  basis : Cslib.LinearAlgebra.IntTable.enc

/-- Fixed-width LSB-first bit-list encoding of a vector `v : Fin k → ZMod (2 ^ t)` via
`Cslib.Matrix.toBinary` on the `k × 1` column matrix of `v`. -/
abbrev encodeVecModPow2 {k t : ℕ} (v : Fin k → ZMod (2 ^ t)) : List Bool :=
  Cslib.Matrix.toBinary (Matrix.of fun (i : Fin k) (_ : Fin 1) => v i)

private theorem binaryEntry_encodeVecModPow2 {k t : ℕ} (v : Fin k → ZMod (2 ^ t)) (i : Fin k) :
    Cslib.Matrix.binaryEntry 1 t (encodeVecModPow2 v) i.val 0 = (v i).val := by
  rw [← ZMod.val_natCast_of_lt (Cslib.Matrix.binaryEntry_lt 1 t _ i.val 0)]
  exact congrArg ZMod.val <|
    Cslib.Matrix.binaryEntry_toBinary (Matrix.of fun (r : Fin k) (_ : Fin 1) => v r) i 0

/-- Classical bit-level modular affine shift `(u, z) ↦ (M • B₀ *ᵥ u + z) mod 2^t`.
Decodes `u` from the first `B₀.numCols * t` bits and `z` from the next `B₀.numRows * t` bits
(each coordinate as `t` LSB-first bits), evaluates `M * ∑_j B₀[i, j] * u_j + z_i` in `ℤ`,
reduces modulo `2^t`, and emits `B₀.numRows * t` LSB-first output bits. -/
def affineShiftModPow2Bits (inst : AffineShiftInstance) (word : List Bool) : List Bool :=
  let r := inst.basis.numRows
  let c := inst.basis.numCols
  let t := inst.bitWidth
  let uWord := word.take (c * t)
  let zWord := word.drop (c * t)
  let modQ : ℕ := 2 ^ t
  ((List.range r).map fun i =>
    let dot : ℤ := ((List.range c).map fun j =>
      inst.basis.entry i j *
        (Cslib.Matrix.binaryEntry 1 t uWord j 0 : ℤ)).sum
    let val : ℤ := inst.scale * dot + (Cslib.Matrix.binaryEntry 1 t zWord i 0 : ℤ)
    Cslib.BitString.lowBits t (val % (modQ : ℤ)).toNat).flatten

@[simp] theorem length_affineShiftModPow2Bits (inst : AffineShiftInstance) (word : List Bool) :
    (affineShiftModPow2Bits inst word).length = inst.basis.numRows * inst.bitWidth := by
  simp [affineShiftModPow2Bits, List.length_flatten, List.map_map, Function.comp_def,
    List.sum_replicate]

/-- Exact algebraic agreement of `affineShiftModPow2Bits` with
`(M • B₀ *ᵥ u + z) mod 2^t` on encoded vectors. -/
theorem affineShiftModPow2Bits_encodeVec (inst : AffineShiftInstance)
    (u : Fin inst.basis.numCols → ZMod (2 ^ inst.bitWidth))
    (z : Fin inst.basis.numRows → ZMod (2 ^ inst.bitWidth)) :
    affineShiftModPow2Bits inst (encodeVecModPow2 u ++ encodeVecModPow2 z) =
      encodeVecModPow2
        ((inst.scale : ZMod (2 ^ inst.bitWidth)) •
          (inst.basis.toMatrix.map (Int.cast : ℤ → ZMod (2 ^ inst.bitWidth)) *ᵥ u) + z) := by
  conv_rhs => rw [encodeVecModPow2, Cslib.Matrix.toBinary_eq]
  rw [affineShiftModPow2Bits]
  dsimp only
  rw [List.take_left' (by simp [encodeVecModPow2]), List.drop_left' (by simp [encodeVecModPow2])]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  have hir : i < inst.basis.numRows := by simpa using h₁
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.ofFn_succ,
    List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
    ← Cslib.BitString.lowBits_eq_ofFn]
  have hpos : (0 : ℤ) < ((2 ^ inst.bitWidth : ℕ) : ℤ) := by positivity
  rw [← ZMod.val_natCast_of_lt ((Int.toNat_lt (Int.emod_nonneg _ hpos.ne')).mpr
    (Int.emod_lt_of_pos _ hpos))]
  congr 2
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'), ZMod.intCast_mod,
    show ((List.range inst.basis.numCols).map fun j => inst.basis.entry i j *
        (Cslib.Matrix.binaryEntry 1 inst.bitWidth (encodeVecModPow2 u) j 0 : ℤ)).sum =
      ∑ j : Fin inst.basis.numCols, inst.basis.entry i j.val * (u j).val from by
      rw [← List.sum_ofFn]
      exact congrArg List.sum (List.ext_getElem (by simp) fun j hj _ => by
        simp [binaryEntry_encodeVecModPow2 u ⟨j, by simpa using hj⟩])]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast,
    binaryEntry_encodeVecModPow2 z ⟨i, hir⟩, ZMod.natCast_zmod_val, Matrix.of_apply,
    Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- `affineShiftModPow2Bits` is computable in polynomial time. -/
theorem computableInPolyTime_affineShiftModPow2Bits :
    ComputableInPolyTime
      (fun p : AffineShiftInstance × List Bool => affineShiftModPow2Bits p.1 p.2)
      (encProd encAffineShiftInstance encBits) encBits := by
  refine ComputableInPolyTime.bitsFlatten ?_
  polytime [Cslib.RowTable.entry]

/-- **Uniform Bennett reversible XOR family for modular affine shifts
`(u, z) ↦ (M • B₀ *ᵥ u + z) mod 2^t` (`reversibleAffineShiftModPow2`)**: given classical instance
parameters `(t, M, B₀)`, compiles in polynomial time a classical `GateCode` circuit family on
`w inst ≥ (B₀.numCols + B₀.numRows) * t + B₀.numRows * t` qubits that XORs the fixed-width
LSB-first encoding of `(M • B₀ *ᵥ u + z) mod 2^t` into the target register and restores every
ancilla cleanly to `|0⟩` ([Regev2009], §3.2). -/
theorem reversibleAffineShiftModPow2 :
    ∃ (w : AffineShiftInstance → ℕ) (C : AffineShiftInstance → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w encAffineShiftInstance encUnary ∧
      ComputableInPolyTime C encAffineShiftInstance (encList encGateCode) ∧
      (∀ inst, (inst.basis.numCols + inst.basis.numRows) * inst.bitWidth +
        inst.basis.numRows * inst.bitWidth ≤ w inst) ∧
      (∀ inst, (C inst).length ≤
        6 * p.eval (encAffineShiftInstance inst).length + inst.basis.numRows * inst.bitWidth) ∧
      (∀ inst, IsClassical (w inst) (C inst)) ∧
      (∀ inst W, w inst ≤ W →
        ∀ (u : Fin inst.basis.numCols → ZMod (2 ^ inst.bitWidth))
          (z : Fin inst.basis.numRows → ZMod (2 ^ inst.bitWidth))
          (y : BitString (inst.basis.numRows * inst.bitWidth)),
          (Circuit.ofCodes W (C inst)).eval
            (ket (inputState W (encodeVecModPow2 u ++ encodeVecModPow2 z ++ List.ofFn y))) =
            ket (inputState W (encodeVecModPow2 u ++ encodeVecModPow2 z ++
              List.ofFn (y + Cslib.BitString.ofList (inst.basis.numRows * inst.bitWidth)
                (encodeVecModPow2
                  ((inst.scale : ZMod (2 ^ inst.bitWidth)) •
                    (inst.basis.toMatrix.map (Int.cast : ℤ → ZMod (2 ^ inst.bitWidth)) *ᵥ u) +
                    z)))))) := by
  obtain ⟨w, C, p, hw, hC, hle, hlenC, hcls, hket⟩ :=
    exists_reversibleXorFamily_param
      (n := fun inst => (inst.basis.numCols + inst.basis.numRows) * inst.bitWidth)
      (m := fun inst => inst.basis.numRows * inst.bitWidth)
      (by polytime) (by polytime) computableInPolyTime_affineShiftModPow2Bits
  refine ⟨w, C, p, hw, hC, hle, hlenC, hcls, fun inst W hW u z y => ?_⟩
  have huz := Cslib.BitString.ofFn_ofList
    (n := (inst.basis.numCols + inst.basis.numRows) * inst.bitWidth)
    (word := encodeVecModPow2 u ++ encodeVecModPow2 z) (by simp [Nat.add_mul])
  simpa only [huz, affineShiftModPow2Bits_encodeVec inst u z] using
    hket inst W hW (Cslib.BitString.ofList _ (encodeVecModPow2 u ++ encodeVecModPow2 z)) y

/-! ### Checked examples verifying clean ancilla uncomputation -/

/-- Checked 5-qubit Bennett uncomputation example on a 2-input AND gate: on input
`x = ![true, true]`, target `y = ![true]`, and zero ancillas on wires `3, 4`, `bennettXorCodes`
flips target wire `2` to `false` and cleanly uncomputes ancilla wires `3, 4` back to `false`. -/
private example :
    let andC : Circuits.Circuit signature 2 1 := Circuits.Circuit.oneGate .and id
    let x : BitString 2 := ![true, true]
    let y : BitString 1 := ![true]
    let finalState := (Circuit.ofCodes 5 (bennettXorCodes 2 1 andC.code)).eval
      (ket (inputState 5 (List.ofFn x ++ List.ofFn y)))
    finalState = ket (inputState 5 (List.ofFn x ++ List.ofFn (![false] : BitString 1))) ∧
      readBit (classicalRun (bennettXorCodes 2 1 andC.code)
        (inputState 5 (List.ofFn x ++ List.ofFn y))) 3 = false ∧
      readBit (classicalRun (bennettXorCodes 2 1 andC.code)
        (inputState 5 (List.ofFn x ++ List.ofFn y))) 4 = false := by
  intro andC x y finalState
  have hW : bennettXorWidth 2 1 andC.code ≤ 5 := by
    simp [bennettXorWidth, andC, Circuits.Circuit.code, Circuits.Circuit.oneGate]
  have heval : y + andC.eval interpretation x = ![false] := by
    funext i
    fin_cases i
    simp [andC, x, y, Circuits.Circuit.eval_oneGate, interpretation, Bool.add_eq_xor]
  refine ⟨by simpa only [heval] using eval_reversibleXor_ket andC hW x y, ?_, ?_⟩ <;>
  · rw [classicalRun_bennettXorCodes_inputState andC hW x y, heval,
      readBit_inputState_append (by omega)]
    decide

/-- Checked uncomputation example via `eval_uncompute_of_inverse`: composing forward and swapped
Bennett XOR compilations of 1-bit negation (`x ↦ !x`, self-inverse) maps `|x⟩|0⟩|0...0⟩` cleanly
to `|0⟩|!x⟩|0...0⟩`. -/
private example (x : BitString 1) :
    let notC : Circuits.Circuit signature 1 1 := Circuits.Circuit.oneGate .not id
    let F : Circuit 4 := Circuit.ofCodes 4 (bennettXorCodes 1 1 notC.code)
    let G : Circuit 4 := Circuit.ofCodes 4 (bennettXorCodesSwapped 1 1 notC.code)
    (F ++ G).eval (ket (inputState 4 (List.ofFn x ++ List.ofFn (0 : BitString 1)))) =
      ket (inputState 4 (List.ofFn (0 : BitString 1) ++
        List.ofFn (notC.eval interpretation x))) := by
  intro notC F G
  have hW : bennettXorWidth 1 1 notC.code ≤ 4 := by
    simp [bennettXorWidth, notC, Circuits.Circuit.code, Circuits.Circuit.oneGate]
  refine eval_uncompute_of_inverse (eval_reversibleXor_ket notC hW)
    (eval_reversibleXorSwapped_ket notC hW) ?_
  funext i
  fin_cases i
  simp [notC, Circuits.Circuit.eval_oneGate, interpretation]

end Cslib.Quantum
