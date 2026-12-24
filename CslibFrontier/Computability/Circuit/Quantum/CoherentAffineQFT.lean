/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.QFT
public import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Quantum.Measurement.Readout
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Probability.StatisticalDistance.QuantumMeasurement
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Coherent affine shift, approximate uncomputation, and `n`-dimensional QFT

This module is an intermediate step toward the open `ROADMAP.md` line 45 landmark (Regev's
quantum worst-case to average-case LWE reduction, after [Regev2009], tracked by the closed
umbrella issue `#1213`), not a registered cited result in `CslibFrontierResults/`. It assembles the
coherent core of Regev's quantum step over the unbounded-precision dyadic gate set
`Cslib.Quantum.DyadicGateCode`: starting from `∑ α_x |x⟩|0⟩` with `x = (u, z)` on
`(c + r) * t` qubits, it computes the modular affine shift `(M • B₀ *ᵥ u + z) mod 2^t` into an
`r * t`-qubit register (`affineShiftModPow2Bits`), uncomputes `x` with a classical decoder
(Bennett's swapped compilation `bennettXorCodesSwapped`), relocates the output register to wires
`0 .. r * t - 1` while converting the least-significant-bit-first coordinates of
`encodeVecModPow2` into the big-endian blocks of `bitsEquivZModVec`, and applies the
`r`-dimensional QFT `qftNDCodes t r`.

The relocation `relocateRevCodes t r a` uses `2 * (r * t)` CNOTs: a copy layer writes source
wire `a + blockRevIdx t q` into the clean wire `q` (with
`blockRevIdx t (i * t + j) = i * t + (t - 1 - j)`), and a second layer clears the source. Because
every classical stage and the QFT are unitary, the `L²` error of the whole pipeline equals the
uncomputation error of `norm_eval_uncompute_sub_good`, and the normalized bound of
`norm_eval_uncompute_sub_normalized_le` transfers to a total-variation (`CloseTo`) bound on any
classical readout of the measured output.

**Scope.** The decoder `dec` is an arbitrary polynomial-time classical map; the error bounds hold
on any good set `S` on which `dec` inverts the affine shift. Instantiating `dec` with a
bounded-distance decoder, preparing the Gaussian input superposition, and composing with
`QuantumGaussianSampling` (`#21307`) and Grover–Rudolph state preparation into Regev's
discrete-Gaussian sampler is left to follow-up work toward `#1213`. Dyadic rotations inside
`qftNDCodes` are not compiled into a finite gate set here.

## Main definitions

* `Cslib.Quantum.blockRevIdx`, `Cslib.Quantum.relocateRevCodes`: in-block bit reversal and the
  classical register-relocation codes.
* `Cslib.Quantum.affineShiftVec`: the affine-shift output decoded in `(ZMod (2 ^ t)) ^ r`.
* `Cslib.Quantum.coherentAffineQFTCodes`: forward codes, uncomputation codes, and relocation lifted
  to `DyadicGateCode`, followed by `qftNDCodes`.

## Main results

* `Cslib.Quantum.classicalRun_relocateRevCodes`,
  `Cslib.Quantum.ofFn_getD_blockRevIdx_encodeVecModPow2`:
  exact basis-state semantics of the relocation and the endianness bridge from `encodeVecModPow2`
  to `bitsEquivZModVec`.
* `Cslib.Quantum.wellFormed_coherentAffineQFTCodes`,
  `Cslib.Quantum.computableInPolyTime_coherentAffineQFTCodes`: well-formedness and
  polynomial-time uniformity.
* `Cslib.Quantum.norm_eval_coherentAffineQFTCodes_sub_good`,
  `Cslib.Quantum.norm_eval_coherentAffineQFTCodes_sub_normalized_le`,
  `Cslib.Quantum.norm_eval_coherentAffineQFTCodes_sub_of_injOn`: exact, normalized, and
  injective-domain `√2` partial-failure `L²` error bounds of the pipeline.
* `Cslib.Quantum.closeTo_measureOut_coherentAffineQFTCodes`: `CloseTo` bound on measured readouts
  via `Cslib.Probability.closeTo_measureOut_of_norm_sub_le`.
* `Cslib.Quantum.exists_affineShiftUncomputeCodes`,
  `Cslib.Quantum.exists_coherentAffineQFTCodes`: uniform polynomial-time classical
  forward/uncomputation `GateCode` pairs and the assembled well-formed `DyadicGateCode` family.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
* [C. H. Bennett, *Logical Reversibility of Computation*][Bennett1973]
* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010]
-/

public section

namespace Cslib.Quantum

open Circuits Circuits.Boolean GateCode Turing.MultiTapeTM Finset Cslib.Probability
open scoped _root_.Matrix Cslib.LinearAlgebra.IntTable

/-! ### Block bit reversal and register relocation -/

/-- In-block bit-reversal index `i * t + j ↦ i * t + (t - 1 - j)` (for `j = q % t < t`). -/
@[expose] def blockRevIdx (t q : ℕ) : ℕ :=
  q / t * t + (t - 1 - q % t)

private theorem blockRevIdx_div_mod {t q : ℕ} (ht : 0 < t) :
    blockRevIdx t q / t = q / t ∧ blockRevIdx t q % t = t - 1 - q % t := by
  have hlt : t - 1 - q % t < t := by omega
  constructor
  · rw [blockRevIdx, Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hlt, zero_add]
  · rw [blockRevIdx, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- `blockRevIdx t` maps `[0, r * t)` into itself. -/
theorem blockRevIdx_lt {r t q : ℕ} (hq : q < r * t) : blockRevIdx t q < r * t := by
  have ht : 0 < t := Nat.pos_of_ne_zero fun h => by simp [h] at hq
  have hqt : q / t < r := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hq)
  have h1 : q / t * t + t ≤ r * t := by
    calc q / t * t + t = (q / t + 1) * t := by ring
      _ ≤ r * t := Nat.mul_le_mul_right t hqt
  have hmod := Nat.mod_lt q ht
  unfold blockRevIdx
  generalize q / t * t = A at h1 ⊢
  omega

/-- `blockRevIdx t` is an involution for `0 < t`. -/
theorem blockRevIdx_blockRevIdx {t q : ℕ} (ht : 0 < t) :
    blockRevIdx t (blockRevIdx t q) = q := by
  obtain ⟨h1, h2⟩ := blockRevIdx_div_mod (q := q) ht
  have hmod := Nat.mod_lt q ht
  change blockRevIdx t q / t * t + (t - 1 - blockRevIdx t q % t) = q
  rw [h1, h2, show t - 1 - (t - 1 - q % t) = q % t by omega]
  exact Nat.div_add_mod' q t

/-- Classical relocation codes moving the `r * t`-qubit register on wires `a .. a + r * t - 1` to
the clean wires `0 .. r * t - 1` while reversing the bit order inside every `t`-bit block:
`r * t` CNOTs copy wire `a + blockRevIdx t q` into wire `q`, then `r * t` CNOTs clear the source
register. -/
def relocateRevCodes (t r a : ℕ) : List GateCode :=
  (List.range (r * t)).map (fun q => ⟨false, q, [a + blockRevIdx t q]⟩) ++
    (List.range (r * t)).map fun q => ⟨false, a + blockRevIdx t q, [q]⟩

/-- `relocateRevCodes t r a` has exactly `2 * (r * t)` CNOT gates. -/
@[simp] theorem length_relocateRevCodes (t r a : ℕ) :
    (relocateRevCodes t r a).length = 2 * (r * t) := by
  simp only [relocateRevCodes, List.length_append, List.length_map, List.length_range]
  omega

/-- `relocateRevCodes t r a` is classical on `W ≥ a + r * t` wires whenever `r * t ≤ a`. -/
theorem isClassical_relocateRevCodes {t r a W : ℕ} (ha : r * t ≤ a) (hW : a + r * t ≤ W) :
    IsClassical W (relocateRevCodes t r a) :=
  IsClassical.append.mpr
    ⟨isClassical_cnotCopy _ _ (fun _ _ => by omega)
        (fun _ hq => (Nat.add_lt_add_left (blockRevIdx_lt hq) a).trans_le hW) (fun _ _ => by omega),
      isClassical_cnotCopy _ _ (fun _ hq => (Nat.add_lt_add_left (blockRevIdx_lt hq) a).trans_le hW)
        (fun _ _ => by omega) (fun _ _ => by omega)⟩

/-- Bitwise action of `relocateRevCodes`: on any state whose wires `0 .. r * t - 1` are clean, wire
`q < r * t` receives source wire `a + blockRevIdx t q`, the source register is cleared, and every
other wire is unchanged. -/
theorem readBit_classicalRun_relocateRevCodes {t r a W : ℕ} (ha : r * t ≤ a)
    (hW : a + r * t ≤ W) (X : Fin W → Bool) (hX : ∀ q < r * t, readBit X q = false) (p : ℕ) :
    readBit (classicalRun (relocateRevCodes t r a) X) p =
      if p < r * t then readBit X (a + blockRevIdx t p)
      else if a ≤ p ∧ p < a + r * t then false else readBit X p := by
  obtain ⟨h₁, h₂⟩ := readBit_classicalRun_cnotCopy (m := W) (k := r * t) (fun q => q)
    (fun q => a + blockRevIdx t q) (fun _ _ => by omega) (fun _ _ _ _ h => h)
    (fun _ _ _ _ => by omega) X
  set Y := classicalRun ((List.range (r * t)).map
    fun q => (⟨false, q, [a + blockRevIdx t q]⟩ : GateCode)) X
  have hσ (q : ℕ) (hq : q < r * t) := blockRevIdx_lt hq
  obtain ⟨h₃, h₄⟩ := readBit_classicalRun_cnotCopy (m := W) (k := r * t)
    (fun q => a + blockRevIdx t q) (fun q => q)
    (fun q hq => (Nat.add_lt_add_left (hσ q hq) a).trans_le hW)
    (fun i hi j hj h => by
      have hti : 0 < t := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hi
      rw [← blockRevIdx_blockRevIdx (q := i) hti, ← blockRevIdx_blockRevIdx (q := j) hti,
        Nat.add_left_cancel h])
    (fun _ _ _ _ => by omega) Y
  rw [relocateRevCodes, classicalRun_append]
  split_ifs with hp hsrc
  · rw [h₄ p fun _ _ => by omega, h₁ p hp, hX p hp, Bool.false_xor]
  · have ht : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0
        omega
      · exact h0
    obtain ⟨q, hq, rfl⟩ : ∃ q < r * t, p = a + blockRevIdx t q :=
      ⟨blockRevIdx t (p - a), blockRevIdx_lt (by omega), by
        rw [blockRevIdx_blockRevIdx ht]
        omega⟩
    rw [h₃ q hq, h₂ _ fun _ _ => by omega, h₁ q hq, hX q hq, Bool.false_xor, Bool.xor_self]
  · rw [h₄ p fun q hq h => absurd (hσ q hq) (by omega), h₂ p fun _ _ => by omega]

/-- Register-level relocation: `relocateRevCodes t r a` maps the basis state holding `word` (of
length at most `r * t`, zero-padded) on wires `a .. a + r * t - 1` (and zeros elsewhere) to the
basis state holding the block-reversed word `q ↦ word[blockRevIdx t q]` on wires `0 .. r * t - 1`
(and zeros elsewhere). -/
theorem classicalRun_relocateRevCodes {t r a W : ℕ} (ha : r * t ≤ a) (hW : a + r * t ≤ W)
    {word : List Bool} (hword : word.length ≤ r * t) :
    classicalRun (relocateRevCodes t r a) (inputState W (List.replicate a false ++ word)) =
      inputState W (List.ofFn fun q : Fin (r * t) => word.getD (blockRevIdx t q) false) := by
  have hlen₁ : (List.replicate a false ++ word).length ≤ W := by
    simp only [List.length_append, List.length_replicate]
    omega
  have hlen₂ : (List.ofFn fun q : Fin (r * t) => word.getD (blockRevIdx t q) false).length ≤ W := by
    simpa using le_of_add_le_right hW
  have hin (p : ℕ) : readBit (inputState W (List.replicate a false ++ word)) p =
      if a ≤ p then word.getD (p - a) false else false := by
    rw [readBit_inputState hlen₁, List.getD_eq_getElem?_getD]
    split_ifs with h
    · rw [List.getElem?_append_right (by simpa using h), List.length_replicate,
        ← List.getD_eq_getElem?_getD]
    · rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate]
      simp [show p < a by omega]
  funext p
  rw [← readBit_fin (classicalRun _ _) p, ← readBit_fin (inputState W _) p,
    readBit_classicalRun_relocateRevCodes ha hW _
      (fun q hq => (hin q).trans (ite_eq_right_iff.mpr fun h => absurd h (by omega)))]
  simp only [hin]
  rw [readBit_inputState hlen₂]
  by_cases h₁ : p.val < r * t
  · simp [h₁, List.getD_eq_getElem?_getD]
  · have hr : (List.ofFn fun q : Fin (r * t) => word.getD (blockRevIdx t q) false).getD p false =
        false := List.getD_eq_default _ _ (by simpa using not_lt.mp h₁)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h₁), hr]
    split_ifs <;> first | rfl | exact List.getD_eq_default _ _ (by omega)

/-! ### Endianness bridge between `encodeVecModPow2` and `bitsEquivZModVec` -/

private theorem getD_encodeVecModPow2 {r t : ℕ} (v : Fin r → ZMod (2 ^ t)) {q : ℕ}
    (hq : q < r * t) :
    (encodeVecModPow2 v).getD q false =
      (v ⟨q / t, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hq)⟩).val.testBit (q % t) := by
  have hlen : q < (encodeVecModPow2 v).length := by simpa using hq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp only [encodeVecModPow2, Cslib.Matrix.toBinary, List.getElem_ofFn, BitString.blocksEquiv,
    Equiv.coe_fn_symm_mk, finProdFinEquiv_symm_apply, Matrix.of_apply, Fin.coe_modNat, one_mul,
    Fin.val_cast, Nat.mod_mod]
  congr 3
  exact Fin.ext (by simp [Fin.coe_divNat])

/-- **Endianness bridge**: block-reversing the LSB-first encoding `encodeVecModPow2 v` gives the
big-endian register `bitsEquivZModVec t r` of `v` used by `qftNDCodes`. -/
theorem ofFn_getD_blockRevIdx_encodeVecModPow2 {r t : ℕ} (v : Fin r → ZMod (2 ^ t)) :
    (List.ofFn fun q : Fin (r * t) => (encodeVecModPow2 v).getD (blockRevIdx t q) false) =
      List.ofFn ((bitsEquivZModVec t r).symm v) := by
  congr 1
  funext q
  have ht : 0 < t := Nat.pos_of_ne_zero (right_ne_zero_of_mul q.pos.ne')
  obtain ⟨h1, h2⟩ := blockRevIdx_div_mod (q := q.val) ht
  rw [getD_encodeVecModPow2 v (blockRevIdx_lt q.isLt), bitsEquivZModVec_symm_apply]
  simp only [h1, h2]

/-! ### Affine-shift output vector -/

/-- Coordinates in `(ZMod (2 ^ t)) ^ r` of the classical affine shift
`affineShiftModPow2Bits inst x` on a raw `(u, z)` register word `x`; on encoded inputs this is
`M • B₀ *ᵥ u + z`
(`affineShiftVec_encodeVec`). -/
def affineShiftVec (inst : AffineShiftInstance) (x : List Bool) :
    Fin inst.basis.numRows → ZMod (2 ^ inst.bitWidth) :=
  fun i => Cslib.Matrix.ofBinary inst.basis.numRows 1 inst.bitWidth
    (affineShiftModPow2Bits inst x) i 0

/-- Re-encoding `affineShiftVec inst x` recovers the bit-level output of
`affineShiftModPow2Bits inst x`. -/
theorem encodeVecModPow2_affineShiftVec (inst : AffineShiftInstance) (x : List Bool) :
    encodeVecModPow2 (affineShiftVec inst x) = affineShiftModPow2Bits inst x := by
  have hA : (Matrix.of fun i (_ : Fin 1) => affineShiftVec inst x i) =
      Cslib.Matrix.ofBinary inst.basis.numRows 1 inst.bitWidth (affineShiftModPow2Bits inst x) := by
    ext i j
    rw [Matrix.of_apply, Fin.fin_one_eq_zero j, affineShiftVec]
  change Cslib.Matrix.toBinary (Matrix.of fun i (_ : Fin 1) => affineShiftVec inst x i) = _
  rw [hA, Cslib.Matrix.toBinary_ofBinary (by simp)]

/-- On encoded inputs, `affineShiftVec` is the modular affine shift `M • B₀ *ᵥ u + z`. -/
theorem affineShiftVec_encodeVec (inst : AffineShiftInstance)
    (u : Fin inst.basis.numCols → ZMod (2 ^ inst.bitWidth))
    (z : Fin inst.basis.numRows → ZMod (2 ^ inst.bitWidth)) :
    affineShiftVec inst (encodeVecModPow2 u ++ encodeVecModPow2 z) =
      (inst.scale : ZMod (2 ^ inst.bitWidth)) •
        (inst.basis.toMatrix.map (Int.cast : ℤ → ZMod (2 ^ inst.bitWidth)) *ᵥ u) + z := by
  funext i
  rw [affineShiftVec, affineShiftModPow2Bits_encodeVec, encodeVecModPow2,
    Cslib.Matrix.ofBinary_toBinary]
  rfl

/-! ### Coherent affine shift + uncomputation + relocation + `n`-dimensional QFT -/

/-- Coherent affine-shift pipeline over `DyadicGateCode`: classical forward codes `F`, classical
uncomputation codes `G`, and `relocateRevCodes t r a`, all lifted through
`DyadicGateCode.base ⟨false, ·⟩`, followed by the `r`-dimensional QFT `qftNDCodes t r`. -/
def coherentAffineQFTCodes (t r a : ℕ) (F G : List GateCode) : List DyadicGateCode :=
  (F ++ G ++ relocateRevCodes t r a).map (fun g => DyadicGateCode.base ⟨false, g⟩) ++
    qftNDCodes t r

/-- Gate count of the coherent affine-shift pipeline. -/
@[simp] theorem length_coherentAffineQFTCodes (t r a : ℕ) (F G : List GateCode) :
    (coherentAffineQFTCodes t r a F G).length =
      F.length + G.length + 2 * (r * t) + r * (qftCodes t).length := by
  simp only [coherentAffineQFTCodes, List.length_append, List.length_map, length_relocateRevCodes,
    length_qftNDCodes]

/-- Every gate in `coherentAffineQFTCodes t r a F G` is well formed on `W` qubits whenever `F`
and `G` are classical on `W` qubits, `r * t ≤ a`, and `a + r * t ≤ W`. -/
theorem wellFormed_coherentAffineQFTCodes {t r a W : ℕ} {F G : List GateCode}
    (ha : r * t ≤ a) (hW : a + r * t ≤ W) (hF : IsClassical W F) (hG : IsClassical W G) :
    ∀ g ∈ coherentAffineQFTCodes t r a F G, g.WellFormed W := by
  intro g hg
  simp only [coherentAffineQFTCodes, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨g₀, hg₀, rfl⟩ | hg
  · rcases hg₀ with (hg₀ | hg₀) | hg₀
    · exact (hF g₀ hg₀).2
    · exact (hG g₀ hg₀).2
    · exact (isClassical_relocateRevCodes ha hW g₀ hg₀).2
  · have hg' := (wellFormed_qftNDCodes t r g hg).shift (by omega : 0 + r * t ≤ W)
    rwa [DyadicGateCode.shift_zero] at hg'

/-- The coherent affine-shift pipeline is computable in polynomial time from polynomial-time
widths and classical code lists. -/
@[fun_prop]
theorem computableInPolyTime_coherentAffineQFTCodes {γ : Type} {enc : γ ↪ List Bool}
    {t r a : γ → ℕ} {F G : γ → List GateCode}
    (ht : ComputableInPolyTime t enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary)
    (hF : ComputableInPolyTime F enc (encList encGateCode))
    (hG : ComputableInPolyTime G enc (encList encGateCode)) :
    ComputableInPolyTime (fun c => coherentAffineQFTCodes (t c) (r c) (a c) (F c) (G c))
      enc (encList encDyadicGateCode) := by
  have hrel : ComputableInPolyTime (fun c => relocateRevCodes (t c) (r c) (a c))
      enc (encList encGateCode) := by
    polytime [relocateRevCodes, blockRevIdx]
  have hq : ComputableInPolyTime (fun c => qftNDCodes (t c) (r c))
      enc (encList encDyadicGateCode) :=
    ComputableInPolyTime.comp' computableInPolyTime_qftNDCodes (ComputableInPolyTime.pair ht hr)
  polytime [coherentAffineQFTCodes]

private theorem ofDyadicCodes_coherentAffineQFTCodes (W t r a : ℕ) (F G : List GateCode) :
    Circuit.ofDyadicCodes W (coherentAffineQFTCodes t r a F G) =
      Circuit.ofCodes W F ++ Circuit.ofCodes W G ++ Circuit.ofCodes W (relocateRevCodes t r a) ++
        Circuit.ofDyadicCodes W (qftNDCodes t r) := by
  rw [coherentAffineQFTCodes, Circuit.ofDyadicCodes_append, Circuit.ofDyadicCodes_map_gateCode,
    Circuit.ofCodes_append, Circuit.ofCodes_append]

private theorem ofFn_zero_bitString (ℓ : ℕ) :
    List.ofFn (0 : BitString ℓ) = List.replicate ℓ false :=
  List.ofFn_const ℓ false

/-- Unitarity reduction: the pipeline output distance to `c •` the QFT of the relocated ideal state
equals the distance after `F` and `G` to `c •` the clean ideal state `|0⟩|enc (f x)⟩|0⟩`. -/
private theorem norm_eval_coherentAffineQFTCodes_sub {ι : Type*} {t r ℓ W : ℕ}
    {F G : List GateCode} (hℓ : r * t ≤ ℓ) (hW : ℓ + r * t ≤ W)
    (f : ι → Fin r → ZMod (2 ^ t)) (ψ : Qubits W) (S : Finset ι) (α : ι → ℂ) (c : ℂ) :
    ‖(Circuit.ofDyadicCodes W (coherentAffineQFTCodes t r ℓ F G)).eval ψ -
        c • (Circuit.ofDyadicCodes W (qftNDCodes t r)).eval
          (∑ x ∈ S, α x • ket (inputState W (List.ofFn ((bitsEquivZModVec t r).symm (f x)))))‖ =
      ‖(Circuit.ofCodes W F ++ Circuit.ofCodes W G).eval ψ -
        c • ∑ x ∈ S, α x • ket (inputState W (List.ofFn (0 : BitString ℓ) ++
          List.ofFn (BitString.ofList (r * t) (encodeVecModPow2 (f x)))))‖ := by
  have hR (x : ι) : (Circuit.ofCodes W (relocateRevCodes t r ℓ)).eval
      (ket (inputState W (List.ofFn (0 : BitString ℓ) ++
        List.ofFn (BitString.ofList (r * t) (encodeVecModPow2 (f x)))))) =
      ket (inputState W (List.ofFn ((bitsEquivZModVec t r).symm (f x)))) := by
    rw [Circuit.eval_ofCodes_ket (isClassical_relocateRevCodes hℓ hW),
      BitString.ofFn_ofList (by simp), ofFn_zero_bitString,
      classicalRun_relocateRevCodes hℓ hW (by simp), ofFn_getD_blockRevIdx_encodeVecModPow2]
  simp_rw [← hR, ← map_smul, ← map_sum, ← map_smul]
  rw [ofDyadicCodes_coherentAffineQFTCodes, Circuit.eval_append, Circuit.eval_append, ← map_sub,
    Circuit.norm_eval, ← map_sub, Circuit.norm_eval]

/-- **Exact `L²` error of the coherent affine-shift QFT pipeline**: if `F` XORs the encoded affine
output `enc (f x)` into the target register, `G` XORs a decoder `g` back into the input register,
and `g` inverts `f` on `S`, then the pipeline maps `∑ x, α x |x⟩|0⟩|0⟩` to within `L²` distance
exactly `√(∑ x ∉ S, ‖α x‖²)` of `qftNDCodes t r` applied to the good-branch state
`∑ x ∈ S, α x |bitsEquivZModVec.symm (f x)⟩|0⟩`. -/
theorem norm_eval_coherentAffineQFTCodes_sub_good {t r ℓ W : ℕ} {F G : List GateCode}
    (hℓ : r * t ≤ ℓ) (hW : ℓ + r * t ≤ W)
    {f : BitString ℓ → Fin r → ZMod (2 ^ t)} {g : BitString (r * t) → BitString ℓ}
    (hF : ∀ x y, (Circuit.ofCodes W F).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
      ket (inputState W (List.ofFn x ++
        List.ofFn (y + BitString.ofList (r * t) (encodeVecModPow2 (f x))))))
    (hG : ∀ u v, (Circuit.ofCodes W G).eval (ket (inputState W (List.ofFn u ++ List.ofFn v))) =
      ket (inputState W (List.ofFn (u + g v) ++ List.ofFn v)))
    (S : Finset (BitString ℓ))
    (hinv : ∀ x ∈ S, g (BitString.ofList (r * t) (encodeVecModPow2 (f x))) = x)
    (α : BitString ℓ → ℂ) :
    ‖(Circuit.ofDyadicCodes W (coherentAffineQFTCodes t r ℓ F G)).eval
        (∑ x, α x • ket (inputState W (List.ofFn x ++ List.ofFn (0 : BitString (r * t))))) -
      (Circuit.ofDyadicCodes W (qftNDCodes t r)).eval
        (∑ x ∈ S, α x • ket (inputState W (List.ofFn ((bitsEquivZModVec t r).symm (f x)))))‖ =
      Real.sqrt (∑ x ∈ Sᶜ, ‖α x‖ ^ 2) := by
  have h := norm_eval_coherentAffineQFTCodes_sub (F := F) (G := G) hℓ hW f
    (∑ x, α x • ket (inputState W (List.ofFn x ++ List.ofFn (0 : BitString (r * t))))) S α 1
  rw [one_smul, one_smul] at h
  rw [h]
  exact norm_eval_uncompute_sub_good hW hF hG S hinv α

/-- **Normalized `L²` error of the coherent affine-shift QFT pipeline**: for a unit input
superposition with positive good-branch weight `Z² = ∑ x ∈ S, ‖α x‖²`, the pipeline output lies
within `2 * √(∑ x ∉ S, ‖α x‖²)` of the unit state `Z⁻¹ •` (`qftNDCodes t r` applied to the
good-branch state). -/
theorem norm_eval_coherentAffineQFTCodes_sub_normalized_le {t r ℓ W : ℕ} {F G : List GateCode}
    (hℓ : r * t ≤ ℓ) (hW : ℓ + r * t ≤ W)
    {f : BitString ℓ → Fin r → ZMod (2 ^ t)} {g : BitString (r * t) → BitString ℓ}
    (hF : ∀ x y, (Circuit.ofCodes W F).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
      ket (inputState W (List.ofFn x ++
        List.ofFn (y + BitString.ofList (r * t) (encodeVecModPow2 (f x))))))
    (hG : ∀ u v, (Circuit.ofCodes W G).eval (ket (inputState W (List.ofFn u ++ List.ofFn v))) =
      ket (inputState W (List.ofFn (u + g v) ++ List.ofFn v)))
    (S : Finset (BitString ℓ))
    (hinv : ∀ x ∈ S, g (BitString.ofList (r * t) (encodeVecModPow2 (f x))) = x)
    (α : BitString ℓ → ℂ) (hunit : ∑ x, ‖α x‖ ^ 2 = 1) (hpos : 0 < ∑ x ∈ S, ‖α x‖ ^ 2) :
    ‖(Circuit.ofDyadicCodes W (coherentAffineQFTCodes t r ℓ F G)).eval
        (∑ x, α x • ket (inputState W (List.ofFn x ++ List.ofFn (0 : BitString (r * t))))) -
      (((Real.sqrt (∑ x ∈ S, ‖α x‖ ^ 2))⁻¹ : ℝ) : ℂ) •
        (Circuit.ofDyadicCodes W (qftNDCodes t r)).eval
        (∑ x ∈ S, α x • ket (inputState W (List.ofFn ((bitsEquivZModVec t r).symm (f x)))))‖ ≤
      2 * Real.sqrt (∑ x ∈ Sᶜ, ‖α x‖ ^ 2) := by
  rw [norm_eval_coherentAffineQFTCodes_sub hℓ hW f _ S α]
  exact norm_eval_uncompute_sub_normalized_le hW hF hG S hinv α hunit hpos

/-- **Partial-failure `L²` error on an injective domain**: for any index set `B : Finset ι` and
input encoding `enc : ι → BitString ℓ` (take `enc = id` for raw bit strings), if `i ↦ f (enc i)` is
injective on `B` and `g` inverts `encodeVecModPow2 ∘ f` on `enc '' S`, then the uncomputation error
vectors `(|enc i + g (f' i)⟩ - |0⟩) ⊗ |f' i⟩` are pairwise orthogonal across distinct `i ∈ B` with
squared norm `2` where `g (f' i) ≠ enc i` and `0` otherwise, so the pipeline output lies within
`√2 * √(∑ i ∈ B \ S, ‖α i‖²)` of `qftNDCodes t r` applied to the full `B`-branch ideal state. -/
theorem norm_eval_coherentAffineQFTCodes_sub_of_injOn {ι : Type*} [DecidableEq ι]
    {t r ℓ W : ℕ} {F G : List GateCode} (hℓ : r * t ≤ ℓ) (hW : ℓ + r * t ≤ W)
    {f : BitString ℓ → Fin r → ZMod (2 ^ t)} {g : BitString (r * t) → BitString ℓ}
    (hF : ∀ x y, (Circuit.ofCodes W F).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
      ket (inputState W (List.ofFn x ++
        List.ofFn (y + BitString.ofList (r * t) (encodeVecModPow2 (f x))))))
    (hG : ∀ u v, (Circuit.ofCodes W G).eval (ket (inputState W (List.ofFn u ++ List.ofFn v))) =
      ket (inputState W (List.ofFn (u + g v) ++ List.ofFn v)))
    (enc : ι → BitString ℓ) (B S : Finset ι) (hf_inj : Set.InjOn (fun i => f (enc i)) B)
    (hinv : ∀ i ∈ S, g (BitString.ofList (r * t) (encodeVecModPow2 (f (enc i)))) = enc i)
    (α : ι → ℂ) :
    ‖(Circuit.ofDyadicCodes W (coherentAffineQFTCodes t r ℓ F G)).eval
        (∑ i ∈ B, α i • ket (inputState W (List.ofFn (enc i) ++
          List.ofFn (0 : BitString (r * t))))) -
      (Circuit.ofDyadicCodes W (qftNDCodes t r)).eval
        (∑ i ∈ B, α i • ket (inputState W (List.ofFn
          ((bitsEquivZModVec t r).symm (f (enc i))))))‖ ≤
      Real.sqrt 2 * Real.sqrt (∑ i ∈ B \ S, ‖α i‖ ^ 2) := by
  let f' (i : ι) : BitString (r * t) :=
    BitString.ofList (r * t) (encodeVecModPow2 (f (enc i)))
  have hred := norm_eval_coherentAffineQFTCodes_sub (F := F) (G := G) hℓ hW (fun i => f (enc i))
    (∑ i ∈ B, α i • ket (inputState W (List.ofFn (enc i) ++ List.ofFn (0 : BitString (r * t)))))
    B α 1
  rw [one_smul, one_smul] at hred
  rw [hred, map_sum, ← Finset.sum_sub_distrib]
  let D : Finset ι := B.filter fun i => g (f' i) ≠ enc i
  let b (q : ι × Bool) : BitString W :=
    inputState W (List.ofFn (if q.2 then enc q.1 + g (f' q.1) else 0) ++ List.ofFn (f' q.1))
  let c (q : ι × Bool) : ℂ := if q.2 then α q.1 else -α q.1
  have hsum : (∑ i ∈ B, ((Circuit.ofCodes W F ++ Circuit.ofCodes W G).eval
        (α i • ket (inputState W (List.ofFn (enc i) ++ List.ofFn (0 : BitString (r * t))))) -
      α i • ket (inputState W (List.ofFn (0 : BitString ℓ) ++ List.ofFn (f' i))))) =
      ∑ q ∈ D ×ˢ (Finset.univ : Finset Bool), c q • ket (b q) := by
    rw [Finset.sum_product, ← Finset.sum_filter_add_sum_filter_not B (fun i => g (f' i) ≠ enc i),
      Finset.sum_eq_zero (s := B.filter fun i => ¬g (f' i) ≠ enc i) (fun i hi => by
        rw [map_smul, eval_uncompute_of_inverse hF hG (not_not.mp (Finset.mem_filter.mp hi).2),
          sub_self]), add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, eval_compose_reversibleXor_ket hF hG (enc i), Fintype.sum_bool]
    simp only [c, b, ↓reduceIte, Bool.false_eq_true, neg_smul, sub_eq_add_neg, f']
  have hbinj : Set.InjOn b ((D ×ˢ (Finset.univ : Finset Bool) : Finset _) : Set _) := by
    rintro ⟨i₁, s₁⟩ h₁ ⟨i₂, s₂⟩ h₂ heq
    obtain ⟨hi₁B, hi₁ne⟩ := Finset.mem_filter.mp (Finset.mem_product.mp h₁).1
    have hi₂B := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).1
    have hlist := List.append_inj (inputState_inj (by simp) (by simp [hW]) heq) (by simp)
    have hlen (v : Fin r → ZMod (2 ^ t)) : (encodeVecModPow2 v).length = r * t := by simp
    have henc : encodeVecModPow2 (f (enc i₁)) = encodeVecModPow2 (f (enc i₂)) := by
      simpa only [f', BitString.ofFn_ofList (hlen _)] using hlist.2
    have hfeq : f (enc i₁) = f (enc i₂) := funext fun j => by
      simpa only [encodeVecModPow2, Cslib.Matrix.ofBinary_toBinary, Matrix.of_apply] using
        congrArg (fun w => Cslib.Matrix.ofBinary r 1 t w j 0) henc
    have hi : i₁ = i₂ := hf_inj hi₁B hi₂B hfeq
    subst hi
    have hfst := List.ofFn_injective hlist.1
    have hne0 : enc i₁ + g (f' i₁) ≠ 0 := fun h0 => hi₁ne <| by
      have h := congrArg (enc i₁ + ·) h0
      rwa [← add_assoc, BitString.add_self, zero_add, add_zero] at h
    cases s₁ <;> cases s₂
    · rfl
    · exact absurd hfst.symm hne0
    · exact absurd hfst hne0
    · rfl
  rw [hsum, norm_sum_smul_ket_of_injOn hbinj c, Finset.sum_product, ← Real.sqrt_mul zero_le_two]
  refine Real.sqrt_le_sqrt ?_
  have htwo : (∑ i ∈ D, ∑ s : Bool, ‖c (i, s)‖ ^ 2) = 2 * ∑ i ∈ D, ‖α i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [c, two_mul]
  rw [htwo]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
    fun _ _ _ => sq_nonneg _) zero_le_two
  obtain ⟨hiB, hine⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_sdiff.mpr ⟨hiB, fun hiS => hine (hinv i hiS)⟩

/-! ### Measurement: total-variation bound on the readout distribution -/

private theorem injOn_inputState_append_zero {ℓ m W : ℕ} (hW : ℓ + m ≤ W)
    (S : Set (BitString ℓ)) :
    Set.InjOn (fun x : BitString ℓ => inputState W (List.ofFn x ++ List.ofFn (0 : BitString m)))
      S := fun x₁ _ x₂ _ h => funext fun i => by
  simpa [readBit_inputState_append hW, i.isLt] using congrArg (fun X => readBit X i.val) h

private theorem inputState_ofFn_injective {k W : ℕ} (hk : k ≤ W) :
    Function.Injective fun y : BitString k => inputState W (List.ofFn y) := fun y₁ y₂ h =>
  funext fun i => by
    simpa [readBit_inputState (by simpa using hk : (List.ofFn y₁).length ≤ W),
      readBit_inputState (by simpa using hk : (List.ofFn y₂).length ≤ W),
      List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, i.isLt] using congrArg (fun X => readBit X i.val) h

/-- **Total-variation bound for the coherent affine-shift QFT pipeline**: under the hypotheses of
`norm_eval_coherentAffineQFTCodes_sub_normalized_le`, both the pipeline output and the normalized
ideal good-branch QFT state are unit vectors, and measuring them with any classical readout `out`
(for instance `bitsEquivZModVec t r` on wires `0 .. r * t - 1`) gives distributions within
`CloseTo` distance `2 * √(∑ x ∉ S, ‖α x‖²)`. -/
theorem closeTo_measureOut_coherentAffineQFTCodes {β : Type*} {t r ℓ W : ℕ}
    {F G : List GateCode} (hℓ : r * t ≤ ℓ) (hW : ℓ + r * t ≤ W)
    {f : BitString ℓ → Fin r → ZMod (2 ^ t)} {g : BitString (r * t) → BitString ℓ}
    (hF : ∀ x y, (Circuit.ofCodes W F).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
      ket (inputState W (List.ofFn x ++
        List.ofFn (y + BitString.ofList (r * t) (encodeVecModPow2 (f x))))))
    (hG : ∀ u v, (Circuit.ofCodes W G).eval (ket (inputState W (List.ofFn u ++ List.ofFn v))) =
      ket (inputState W (List.ofFn (u + g v) ++ List.ofFn v)))
    (S : Finset (BitString ℓ))
    (hinv : ∀ x ∈ S, g (BitString.ofList (r * t) (encodeVecModPow2 (f x))) = x)
    (α : BitString ℓ → ℂ) (hunit : ∑ x, ‖α x‖ ^ 2 = 1) (hpos : 0 < ∑ x ∈ S, ‖α x‖ ^ 2)
    (out : (Fin W → Bool) → β) :
    ∃ (hψ : ‖(Circuit.ofDyadicCodes W (coherentAffineQFTCodes t r ℓ F G)).eval
        (∑ x, α x • ket (inputState W (List.ofFn x ++ List.ofFn (0 : BitString (r * t)))))‖ = 1)
      (hφ : ‖(((Real.sqrt (∑ x ∈ S, ‖α x‖ ^ 2))⁻¹ : ℝ) : ℂ) •
        (Circuit.ofDyadicCodes W (qftNDCodes t r)).eval
          (∑ x ∈ S, α x • ket (inputState W (List.ofFn ((bitsEquivZModVec t r).symm (f x)))))‖ =
        1),
      CloseTo (measureOut _ hψ out) (measureOut _ hφ out)
        (ENNReal.ofReal (2 * Real.sqrt (∑ x ∈ Sᶜ, ‖α x‖ ^ 2))) := by
  have hZ : 0 < Real.sqrt (∑ x ∈ S, ‖α x‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have hψ := norm_sum_smul_ket_of_injOn (S := Finset.univ)
    (injOn_inputState_append_zero (m := r * t) hW _) α
  rw [hunit, Real.sqrt_one] at hψ
  have hgood : Set.InjOn
      (fun x => inputState W (List.ofFn ((bitsEquivZModVec t r).symm (f x)))) S :=
    fun x₁ h₁ x₂ h₂ h => by
      have hf := (bitsEquivZModVec t r).symm.injective (inputState_ofFn_injective (by omega) h)
      rw [← hinv x₁ h₁, ← hinv x₂ h₂, hf]
  have hφ := norm_sum_smul_ket_of_injOn hgood α
  refine ⟨by rw [Circuit.norm_eval, hψ], ?_, closeTo_measureOut_of_norm_sub_le _ _ out
    (norm_eval_coherentAffineQFTCodes_sub_normalized_le hℓ hW hF hG S hinv α hunit hpos)⟩
  rw [norm_smul, Circuit.norm_eval, hφ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hZ), inv_mul_cancel₀ hZ.ne']

/-! ### Uniform polynomial-time family -/

/-- **Uniform polynomial-time forward and uncomputation `GateCode` families**: for polynomial-time
instance parameters `inst a = (t, M, B₀)` and any polynomial-time classical decoder
`dec : α × List Bool → List Bool`, produces polynomial-time uniform classical `GateCode` families
`F a` (forward XOR of `affineShiftModPow2Bits (inst a)`) and `G a` (swapped XOR of `dec (a, ·)`)
sharing a unary register width `w a ≥ (c + r) * t + r * t` and restoring all ancillas to `|0⟩`. -/
theorem exists_affineShiftUncomputeCodes {α : Type} {enc : α ↪ List Bool}
    {inst : α → AffineShiftInstance} {dec : α × List Bool → List Bool}
    (hinst : ComputableInPolyTime inst enc encAffineShiftInstance)
    (hdec : ComputableInPolyTime dec (encProd enc encBits) encBits) :
    ∃ (w : α → ℕ) (F G : α → List GateCode),
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime F enc (encList encGateCode) ∧
      ComputableInPolyTime G enc (encList encGateCode) ∧
      (∀ a, ((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth +
        (inst a).basis.numRows * (inst a).bitWidth ≤ w a) ∧
      (∀ a, IsClassical (w a) (F a)) ∧
      (∀ a, IsClassical (w a) (G a)) ∧
      (∀ a W, w a ≤ W →
        ∀ (x : BitString (((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth))
          (y : BitString ((inst a).basis.numRows * (inst a).bitWidth)),
          (Circuit.ofCodes W (F a)).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
            ket (inputState W (List.ofFn x ++
              List.ofFn (y + BitString.ofList _
                (affineShiftModPow2Bits (inst a) (List.ofFn x)))))) ∧
      (∀ a W, w a ≤ W →
        ∀ (u : BitString (((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth))
          (v : BitString ((inst a).basis.numRows * (inst a).bitWidth)),
          (Circuit.ofCodes W (G a)).eval (ket (inputState W (List.ofFn u ++ List.ofFn v))) =
            ket (inputState W (List.ofFn (u + BitString.ofList _ (dec (a, List.ofFn v))) ++
              List.ofFn v))) := by
  have hℓ : ComputableInPolyTime
      (fun a => ((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth)
      enc encUnary := by polytime
  have hm : ComputableInPolyTime (fun a => (inst a).basis.numRows * (inst a).bitWidth)
      enc encUnary := by polytime
  obtain ⟨wF, F, -, hwF, hF, hleF, -, hclsF, hFket⟩ := exists_reversibleXorFamily_param hℓ hm
    (F := fun p => affineShiftModPow2Bits (inst p.1) p.2)
    (computableInPolyTime_affineShiftModPow2Bits.comp (ComputableInPolyTime.prod
      (hinst.comp (ComputableInPolyTime.fst enc encBits)) (ComputableInPolyTime.snd enc encBits)))
  obtain ⟨circ, hcode, hsem⟩ :=
    Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily hm hℓ hdec
  refine ⟨fun a => wF a + bennettXorWidth _ _ (circ a).code, F,
    fun a => bennettXorCodesSwapped _ _ (circ a).code,
    by
      have := computableInPolyTime_bennettXorWidth hm hℓ hcode
      polytime,
    hF, computableInPolyTime_bennettXorCodesSwapped hℓ hm hcode,
    fun a => (hleF a).trans (Nat.le_add_right _ _),
    fun a => (hclsF a).mono (Nat.le_add_right _ _),
    fun a => (isClassical_bennettXorCodesSwapped le_rfl).mono (Nat.le_add_left _ _),
    fun a W hW => hFket a W ((Nat.le_add_right _ _).trans hW),
    fun a W hW u v => ?_⟩
  have hg : (circ a).eval interpretation = fun v => BitString.ofList _ (dec (a, List.ofFn v)) :=
    funext fun v => funext (hsem a v)
  simpa only [hg] using eval_reversibleXorSwapped_ket (circ a) ((Nat.le_add_left _ _).trans hW) u v

/-- **Uniform polynomial-time coherent affine-shift QFT family (`exists_coherentAffineQFTCodes`)**:
for polynomial-time instance parameters `inst a = (t, M, B₀)` and any polynomial-time classical
decoder `dec : α × List Bool → List Bool` (meant to recover the `(u, z)` register word from the
encoded affine output, as in a bounded-distance decoder), there is a polynomial-time uniform family
`C a` of well-formed `DyadicGateCode` lists on `w a ≥ (c + r) * t + r * t` qubits such that, for
every `W ≥ w a`, every set `S` on which `dec` inverts `affineShiftModPow2Bits (inst a)`, and every
amplitude vector `amp`, `C a` maps `∑ x, amp x |x⟩|0⟩` to within `L²` distance exactly
`√(∑ x ∉ S, ‖amp x‖²)` of `qftNDCodes t r` applied to
`∑ x ∈ S, amp x |bitsEquivZModVec.symm (affineShiftVec (inst a) x)⟩`. -/
theorem exists_coherentAffineQFTCodes {α : Type} {enc : α ↪ List Bool}
    {inst : α → AffineShiftInstance} {dec : α × List Bool → List Bool}
    (hinst : ComputableInPolyTime inst enc encAffineShiftInstance)
    (hdec : ComputableInPolyTime dec (encProd enc encBits) encBits) :
    ∃ (w : α → ℕ) (C : α → List DyadicGateCode),
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime C enc (encList encDyadicGateCode) ∧
      (∀ a, ((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth +
        (inst a).basis.numRows * (inst a).bitWidth ≤ w a) ∧
      (∀ a, ∀ g ∈ C a, g.WellFormed (w a)) ∧
      ∀ a W, w a ≤ W →
        ∀ (S : Finset (BitString
            (((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth)))
          (amp : BitString
            (((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth) → ℂ),
          (∀ x ∈ S,
            BitString.ofList _ (dec (a, affineShiftModPow2Bits (inst a) (List.ofFn x))) = x) →
          ‖(Circuit.ofDyadicCodes W (C a)).eval
              (∑ x, amp x • ket (inputState W (List.ofFn x ++
                List.ofFn (0 : BitString ((inst a).basis.numRows * (inst a).bitWidth))))) -
            (Circuit.ofDyadicCodes W (qftNDCodes (inst a).bitWidth (inst a).basis.numRows)).eval
              (∑ x ∈ S, amp x • ket (inputState W (List.ofFn
                ((bitsEquivZModVec (inst a).bitWidth (inst a).basis.numRows).symm
                  (affineShiftVec (inst a) (List.ofFn x))))))‖ =
            Real.sqrt (∑ x ∈ Sᶜ, ‖amp x‖ ^ 2) := by
  obtain ⟨w, F, G, hw, hF, hG, hle, hclsF, hclsG, hFket, hGket⟩ :=
    exists_affineShiftUncomputeCodes hinst hdec
  refine ⟨w, fun a => coherentAffineQFTCodes (inst a).bitWidth (inst a).basis.numRows _ (F a) (G a),
    hw, computableInPolyTime_coherentAffineQFTCodes (by polytime) (by polytime) (by polytime) hF hG,
    hle, fun a => wellFormed_coherentAffineQFTCodes (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      (hle a) (hclsF a) (hclsG a), fun a W hW S amp hinv => ?_⟩
  refine norm_eval_coherentAffineQFTCodes_sub_good
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) ((hle a).trans hW)
    (fun x y => by simpa only [encodeVecModPow2_affineShiftVec] using hFket a W hW x y)
    (hGket a W hW) S (fun x hx => ?_) amp
  simpa only [encodeVecModPow2_affineShiftVec,
    BitString.ofFn_ofList (length_affineShiftModPow2Bits _ _)] using hinv x hx

end Cslib.Quantum

end

/-! ### Checked examples -/

namespace Cslib.Quantum

open GateCode Turing.MultiTapeTM

/-- In-block reversal on `t = 3`: `4 = 1 · 3 + 1 ↦ 1 · 3 + 1` and `3 = 1 · 3 + 0 ↦ 1 · 3 + 2`. -/
private example : blockRevIdx 3 4 = 4 ∧ blockRevIdx 3 3 = 5 ∧ blockRevIdx 3 0 = 2 := by decide

/-- Boundary `t = 0`: relocation has no gates. -/
private example (r a : ℕ) : relocateRevCodes 0 r a = [] := by simp [relocateRevCodes]

/-- Endianness bridge for `r = 1, t = 2` and `v = ![1]`: the LSB-first word `[true, false]` (or
its zero-padded prefix `[true]`) on wires `2, 3` relocates to the big-endian register
`[false, true] = bitsEquivZModVec.symm ![1]`. -/
private example :
    classicalRun (relocateRevCodes 2 1 2) (inputState 4 (List.replicate 2 false ++ [true, false])) =
        inputState 4 [false, true] ∧
      classicalRun (relocateRevCodes 2 1 2) (inputState 4 (List.replicate 2 false ++ [true])) =
        inputState 4 [false, true] ∧
      List.ofFn ((bitsEquivZModVec 2 1).symm ![1]) = [false, true] := by
  have h₁ := classicalRun_relocateRevCodes (t := 2) (r := 1) (a := 2) (W := 4) le_rfl le_rfl
    (word := [true, false]) le_rfl
  have h₂ := classicalRun_relocateRevCodes (t := 2) (r := 1) (a := 2) (W := 4) le_rfl le_rfl
    (word := [true]) (by decide)
  refine ⟨h₁.trans (by decide), h₂.trans (by decide), ?_⟩
  rw [← ofFn_getD_blockRevIdx_encodeVecModPow2]
  decide

/-- Joint non-vacuity of the polynomial-time well-formed family and the exact `L²` identity: with
the trivial polynomial-time decoder `dec = fun _ => []` (which inverts the affine shift on
`S = {0}`), the family maps `|0⟩|0⟩` exactly to `qftNDCodes t r` applied to
`|bitsEquivZModVec.symm (affineShiftVec inst 0)⟩`. -/
private example : ∃ (w : AffineShiftInstance → ℕ) (C : AffineShiftInstance → List DyadicGateCode),
    ComputableInPolyTime C encAffineShiftInstance (encList encDyadicGateCode) ∧
    (∀ inst, ∀ g ∈ C inst, g.WellFormed (w inst)) ∧
    ∀ inst W, w inst ≤ W →
      (Circuit.ofDyadicCodes W (C inst)).eval (ket (inputState W
          (List.ofFn (0 : BitString ((inst.basis.numCols + inst.basis.numRows) * inst.bitWidth)) ++
            List.ofFn (0 : BitString (inst.basis.numRows * inst.bitWidth))))) =
        (Circuit.ofDyadicCodes W (qftNDCodes inst.bitWidth inst.basis.numRows)).eval
          (ket (inputState W (List.ofFn ((bitsEquivZModVec inst.bitWidth inst.basis.numRows).symm
            (affineShiftVec inst (List.ofFn (0 : BitString
              ((inst.basis.numCols + inst.basis.numRows) * inst.bitWidth)))))))) := by
  obtain ⟨w, C, -, hC, -, hWF, hsem⟩ := exists_coherentAffineQFTCodes
    (enc := encAffineShiftInstance) (inst := id) (dec := fun _ => []) (by polytime) (by polytime)
  refine ⟨w, C, hC, hWF, fun inst W hW => ?_⟩
  have h := hsem inst W hW {0} (fun x => if x = 0 then 1 else 0) fun x hx => by
    rw [Finset.mem_singleton.mp hx]
    rfl
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    Finset.mem_singleton, ↓reduceIte] at h
  rw [Finset.sum_eq_zero fun x hx => by simp [show x ≠ 0 by simpa using hx]] at h
  simpa [sub_eq_zero] using h

end Cslib.Quantum
