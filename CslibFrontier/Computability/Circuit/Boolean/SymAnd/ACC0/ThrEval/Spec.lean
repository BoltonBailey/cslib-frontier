/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Specification and time envelope for `AND_K ∘ THR` all-input count-table evaluation

This module supports an **intermediate evaluation step** toward `#13025`, serving the
`ACC⁰[m] ∘ THR` evaluation and SAT pipeline of [Williams2014Thr] (Section 2,
Theorems 1.1–1.2) and [MurrayWilliams2018] (Theorem 1.3); it is not the cited circuit lower bound
or full `ACC⁰ ∘ THR` SAT theorem.

Defines the input structure `SymAndThrInstance`, its weight-counting binary encoding
`encSymAndThrInstance`, the exact all-input satisfied-AND count list `SymAndThrInstance.countList`,
the structural parameters `maxFanIn` and `maxWeightBits`, and the runtime envelope
`symAndThrEvalTime` for split-half threshold bucketing with `BigO/RectMatMul`.

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.SymAndThrInstance`, `.encSymAndThrInstance`: `AND ∘ THR`
  evaluation instance and weight-counting binary-tape encoding.
* `Cslib.Circuits.Boolean.SymAnd.evalIntLTFCode`: total evaluation of an `IntLTFCode` on `n` bits.
* `Cslib.Circuits.Boolean.SymAnd.SymAndThrInstance.count`, `.countList`: exact satisfied-AND count
  and all-`2 ^ n`-input count table.
* `Cslib.Circuits.Boolean.SymAnd.ltfBits`, `.SymAndThrInstance.maxFanIn`, `.maxWeightBits`,
  `Cslib.Circuits.Boolean.SymAnd.symAndThrEvalTime`: structural parameters and time/space envelope.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.evalIntLTFCode_code`: agreement between `evalIntLTFCode` and
  `IntLTF.eval`.
* `Cslib.Circuits.Boolean.SymAnd.computableInPolyTime_ltfBits`: polynomial-time computability of
  `ltfBits` in unary output.
* `Cslib.Circuits.Boolean.SymAnd.SymAndThrInstance.getElem_countList`: exact entrywise count
  specification across all `2 ^ x.n` inputs.
* `Cslib.Circuits.Boolean.SymAnd.symAndThrEvalTime_le_of_regime`: simplification of
  `symAndThrEvalTime` to `O((2 ^ n + 1) * (n + K + maxWeightBits + 1) ^ (c + 1))` in the
  rectangular matrix-multiplication regime.

## References

* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*,
  Section 2, Theorems 1.1–1.2][Williams2014Thr]
* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*, Theorem 1.3][MurrayWilliams2018]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open Finset Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### 1. Input structure, encoding, specification, and complexity envelope -/

/-- Input instance for evaluating a `SYM ∘ AND ∘ THR` circuit on all `2 ^ n` inputs: the number of
Boolean inputs `n` together with the list of AND gates, each represented as a list of constituent
integer-weight linear threshold gate codes (`IntLTFCode`). -/
structure SymAndThrInstance where
  /-- Number of Boolean inputs to the circuit. -/
  n : ℕ
  /-- List of AND gates, each a list of integer-weight linear threshold gate codes. -/
  gates : List (List IntLTFCode)
  deriving DecidableEq

/-- Weight-counting binary-tape encoding of `SymAndThrInstance`: binary input arity `n` (`encNat`)
paired with the framed list of framed lists of binary-weight threshold gate codes
(`encList (encList encIntLTFCode)`). -/
enc_structure encSymAndThrInstance : SymAndThrInstance where
  n : encNat, gates : (encList (encList encIntLTFCode))

/-- Evaluate a serialized integer linear threshold gate code `L` on an `n`-bit input `x`, reading
missing weights as `0` and ignoring trailing weights beyond `n` (ties accept). -/
@[expose] def evalIntLTFCode (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) : Bool :=
  decide (L.threshold ≤ ∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0)

/-- Evaluating the serialized code `g.code` of `g : IntLTF n` agrees with `g.eval`. -/
@[simp] theorem evalIntLTFCode_code {n : ℕ} (g : IntLTF n) (x : Fin n → Bool) :
    evalIntLTFCode n g.code x = g.eval x := by
  simp only [evalIntLTFCode, IntLTF.eval, IntLTF.code]
  congr 1
  refine congrArg (g.threshold ≤ ·) (Finset.sum_congr rfl fun i _ => ?_)
  have hi : i.val < (List.ofFn g.weights).length := by simp
  rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]

/-- Number of AND-of-threshold gates of `x` satisfied by `inp : Fin x.n → Bool`. -/
@[expose] def SymAndThrInstance.count (x : SymAndThrInstance) (inp : Fin x.n → Bool) : ℕ :=
  x.gates.countP fun g => g.all fun L => evalIntLTFCode x.n L inp

/-- Exact list of satisfied-AND counts of `x` across all `2 ^ x.n` inputs, in
`BitString.equivFin x.n` order `0, …, 2 ^ x.n - 1`. -/
@[expose] def SymAndThrInstance.countList (x : SymAndThrInstance) : List ℕ :=
  List.ofFn fun k : Fin (2 ^ x.n) => x.count ((BitString.equivFin x.n).symm k)

/-- `x.countList` has length `2 ^ x.n`. -/
@[simp] theorem SymAndThrInstance.length_countList (x : SymAndThrInstance) :
    x.countList.length = 2 ^ x.n := by
  simp [SymAndThrInstance.countList]

/-- Entry `k` of `x.countList` equals `x.count` at `(BitString.equivFin x.n).symm k`. -/
theorem SymAndThrInstance.getElem_countList (x : SymAndThrInstance) (k : ℕ)
    (hk : k < x.countList.length) :
    x.countList[k] = x.count ((BitString.equivFin x.n).symm ⟨k, by simpa using hk⟩) := by
  simp [SymAndThrInstance.countList]

/-- Every entry of `x.countList` is at most the number of AND gates `x.gates.length`. -/
theorem SymAndThrInstance.countList_le_gates_length (x : SymAndThrInstance) {c : ℕ}
    (hc : c ∈ x.countList) : c ≤ x.gates.length := by
  rw [SymAndThrInstance.countList, List.mem_ofFn] at hc
  obtain ⟨k, rfl⟩ := hc
  exact List.countP_le_length

/-- Maximum AND-gate fan-in `K = max_{g ∈ x.gates} g.length` (`0` when `x.gates = []`). -/
@[expose] def SymAndThrInstance.maxFanIn (x : SymAndThrInstance) : ℕ :=
  listMax List.length x.gates

/-- Maximum sign-magnitude bit-width (`natAbs.size + 1`, matching `encIntBin`) of a single
`IntLTFCode`'s threshold and weights. -/
@[expose] def ltfBits (L : IntLTFCode) : ℕ :=
  max (L.threshold.natAbs.size + 1) (listMax (fun w : ℤ => w.natAbs.size + 1) L.weights)

/-- Every gate has positive weight bit-width (`1 ≤ ltfBits L`). -/
theorem one_le_ltfBits (L : IntLTFCode) : 1 ≤ ltfBits L :=
  le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)

/-- The sign-magnitude bit-width `ltfBits L` is at most the encoding length of `L`. -/
theorem ltfBits_le_encIntLTFCode (L : IntLTFCode) : ltfBits L ≤ (encIntLTFCode L).length := by
  have ht : L.threshold.natAbs.size + 1 ≤ (encIntLTFCode L).length := by
    rw [← length_encIntBin]
    exact encIntLTFCode_threshold_length_le L
  have hw : listMax (fun w : ℤ => w.natAbs.size + 1) L.weights ≤ (encIntLTFCode L).length :=
    listMax_le fun w hw => by
      rw [← length_encIntBin]
      exact (length_le_encList_of_mem encIntBin hw).trans (encIntLTFCode_weights_length_le L)
  exact max_le ht hw

/-- Computing `ltfBits L` in unary runs in polynomial time in `encIntLTFCode L`. -/
theorem computableInPolyTime_ltfBits : ComputableInPolyTime ltfBits encIntLTFCode encUnary := by
  have ht : ComputableInPolyTime (fun L : IntLTFCode => L.threshold.natAbs.size + 1)
      encIntLTFCode encUnary := by polytime
  have hmap : ComputableInPolyTime (fun w : ℤ => w.natAbs.size + 1) encIntBin encUnary := by
    polytime
  have hw : ComputableInPolyTime (fun L : IntLTFCode =>
      listMax (fun w : ℤ => w.natAbs.size + 1) L.weights) encIntLTFCode encUnary :=
    ((ComputableInPolyTime.unary_foldl_max 0).comp
      ((ComputableInPolyTime.map hmap).comp (encIntLTFCode_weights_polyTime
        ComputableInPolyTime.id'))).of_enc_eq fun L =>
          congrArg encUnary (by simp only [Function.comp_apply, List.foldl_map,
            foldl_max_eq_listMax, Nat.zero_max])
  exact ComputableInPolyTime.unary_max' ht hw

/-- Compositional polynomial-time certificate for `ltfBits`. -/
@[fun_prop]
theorem computableInPolyTime_ltfBits' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → IntLTFCode}
    (hf : ComputableInPolyTime f encIn encIntLTFCode) :
    ComputableInPolyTime (fun x => ltfBits (f x)) encIn encUnary :=
  computableInPolyTime_ltfBits.comp hf

/-- Every weight entry `L.weights.getD i 0` (including out-of-bounds `0`) satisfies
`(L.weights.getD i 0).natAbs.size + 1 ≤ ltfBits L`. -/
theorem natAbs_getD_size_succ_le_ltfBits (L : IntLTFCode) (i : ℕ) :
    (L.weights.getD i 0).natAbs.size + 1 ≤ ltfBits L := by
  by_cases hi : i < L.weights.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact (le_listMax (f := fun w : ℤ => w.natAbs.size + 1) (List.getElem_mem hi)).trans
      (le_max_right _ _)
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
      Option.getD_none, Int.natAbs_zero, Nat.size_zero, Nat.zero_add]
    exact (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left _ _)

/-- Negating all weights and the threshold of an `IntLTFCode` preserves `ltfBits`. -/
@[simp, scoped grind =]
theorem ltfBits_neg (L : IntLTFCode) :
    ltfBits ⟨L.weights.map (-·), -L.threshold⟩ = ltfBits L := by
  simp [ltfBits, listMax, List.map_map, Function.comp_def, Int.natAbs_neg]

/-- Encoded bit-length bound for an `IntLTFCode` with at most `n` weights and `ltfBits L ≤ W`. -/
theorem length_encIntLTFCode_le_of_bits {n W : ℕ} {L : IntLTFCode}
    (hw : L.weights.length ≤ n) (hb : ltfBits L ≤ W) :
    (encIntLTFCode L).length ≤ (4 * n + 1) * (W + 1) := by
  have hws : (encList encIntBin L.weights).length ≤ n * (2 * W + 1) :=
    (length_encList_le encIntBin L.weights fun w hm => by
      rw [length_encIntBin]
      exact ((le_listMax (f := fun w : ℤ => w.natAbs.size + 1) hm).trans
        (le_max_right _ _)).trans hb).trans (Nat.mul_le_mul_right _ hw)
  have hth : (encIntBin L.threshold).length ≤ W :=
    (length_encIntBin L.threshold).le.trans ((le_max_left _ _).trans hb)
  rw [encIntLTFCode_apply, encIntLTFCodeFields, length_encProd]
  dsimp only
  nlinarith

/-- Maximum binary sign-magnitude bit-width (`natAbs.size + 1`, matching `encIntBin`) across all
thresholds and weights of all linear threshold gates in `x.gates` (`0` when no LTFs exist). -/
@[expose] def SymAndThrInstance.maxWeightBits (x : SymAndThrInstance) : ℕ :=
  listMax (fun g => listMax ltfBits g) x.gates

/-- Time and space envelope for `SymAndThrInstance.countList`: near-`2 ^ n` in Williams's
rectangular matrix-multiplication regime
`(4 * M * (max 1 (M * K)) ^ K) ^ 9 ≤ 2 ^ ((n + 1) / 2)` with weight lengths `≤ n`, and brute-force
otherwise. -/
@[expose] def symAndThrEvalTime (c : ℕ) (x : SymAndThrInstance) : ℕ :=
  if (4 * x.gates.length *
        (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) ^ 9 ≤
      2 ^ ((x.n + 1) / 2) ∧
    (∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) then
    (2 ^ x.n + (encSymAndThrInstance x).length + 1) *
      (x.n + x.maxFanIn + x.maxWeightBits + (encSymAndThrInstance x).length.size + 1) ^ c
  else
    (2 ^ x.n + 1) * ((encSymAndThrInstance x).length + x.n + 1) ^ c

private theorem length_encSymAndThrInstance_le_of_valid (x : SymAndThrInstance)
    (hw : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    (encSymAndThrInstance x).length ≤
      2 * x.n + 1 +
        21 * (x.gates.length * x.maxFanIn + x.gates.length) * (x.n + 1) *
          (x.maxWeightBits + 1) := by
  let W := x.maxWeightBits
  let K := x.maxFanIn
  have hgate : ∀ g ∈ x.gates,
      (encList encIntLTFCode g).length ≤ 10 * K * (x.n + 1) * (W + 1) := fun g hg => by
    have hW_g := le_listMax (f := fun g => listMax (fun L : IntLTFCode =>
      max (L.threshold.natAbs.size + 1)
        (listMax (fun w : ℤ => w.natAbs.size + 1) L.weights)) g) hg
    have hL : ∀ L ∈ g, (encIntLTFCode L).length ≤ (4 * x.n + 1) * (W + 1) := fun L hLg =>
      length_encIntLTFCode_le_of_bits (hw g hg L hLg)
        ((le_listMax (f := ltfBits) hLg).trans hW_g)
    have h1 : (encList encIntLTFCode g).length ≤ K * (2 * ((4 * x.n + 1) * (W + 1)) + 1) :=
      (length_encList_le encIntLTFCode g hL).trans
        (Nat.mul_le_mul_right _ (le_listMax (f := List.length) hg))
    nlinarith [Nat.mul_le_mul_left K (by nlinarith : 2 * ((4 * x.n + 1) * (W + 1)) + 1 ≤
      10 * (x.n + 1) * (W + 1))]
  have hlist := length_encList_le (encList encIntLTFCode) x.gates hgate
  have hnsz : (encNat x.n).length ≤ x.n := length_encNat_eq_size x.n ▸ Nat.size_le_self x.n
  rw [encSymAndThrInstance_apply, encSymAndThrInstanceFields, length_encProd]
  dsimp only
  have h1 : 1 ≤ (x.n + 1) * (W + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  nlinarith

/-- In the rectangular matrix-multiplication regime with valid weight lengths `≤ x.n`,
`symAndThrEvalTime c x` simplifies to `O((2 ^ x.n + 1) * (x.n + K + maxWeightBits + 1) ^ (c + 1))`.
-/
theorem symAndThrEvalTime_le_of_regime (c : ℕ) {x : SymAndThrInstance}
    (hreg : (4 * x.gates.length *
      (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) ^ 9 ≤ 2 ^ ((x.n + 1) / 2))
    (hw : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    symAndThrEvalTime c x ≤
      46 * 11 ^ c * ((2 ^ x.n + 1) * (x.n + x.maxFanIn + x.maxWeightBits + 1) ^ (c + 1)) := by
  let M := x.gates.length
  let K := x.maxFanIn
  let W := x.maxWeightBits
  let E := (encSymAndThrInstance x).length
  let P := x.n + K + W + 1
  have hE_raw := length_encSymAndThrInstance_le_of_valid x hw
  have hE_le : E ≤ 45 * (2 ^ x.n + 1) * P := by
    have h2n : 1 ≤ 2 ^ x.n := Nat.one_le_two_pow
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · have : 21 * (M * K + M) * (x.n + 1) * (W + 1) = 0 := by simp [hM0]
      dsimp only [M, K, W, E, P] at hE_raw this ⊢
      nlinarith
    · let B := max 1 (M * K)
      have hBK1 : 1 ≤ B ^ K := Nat.one_le_pow K B (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _))
      have hbase : 4 * M * B ^ K ≤ 2 ^ ((x.n + 1) / 2) :=
        (Nat.le_self_pow (by decide : 9 ≠ 0) _).trans hreg
      have hMK : M * K ≤ 2 ^ ((x.n + 1) / 2) := by
        rcases Nat.eq_zero_or_pos K with hK0 | hKp
        · simp [hK0]
        · exact ((le_max_right 1 (M * K)).trans (Nat.le_self_pow hKp.ne' B)).trans
            ((Nat.le_mul_of_pos_left _ (by omega)).trans hbase)
      have hn1 : 18 ≤ (x.n + 1) / 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        ((show 2 ^ 18 = 4 ^ 9 by norm_num).trans_le
          ((Nat.pow_le_pow_left (by dsimp only [M, K, B] at hMpos hBK1 ⊢; nlinarith) 9).trans hreg))
      have hn_le : x.n + 1 ≤ 2 ^ (x.n / 2) := by
        have hlt := Nat.lt_two_pow_self (n := x.n / 2 - 2)
        have hpow : 4 * 2 ^ (x.n / 2 - 2) = 2 ^ (x.n / 2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
          exact congrArg (2 ^ ·) (by omega)
        omega
      have hsplit : 2 ^ ((x.n + 1) / 2) * 2 ^ (x.n / 2) = 2 ^ x.n := by
        rw [← pow_add]
        exact congrArg (2 ^ ·) (by omega)
      have hprod : (M * K + M) * (x.n + 1) ≤ 2 * 2 ^ x.n := calc
        (M * K + M) * (x.n + 1) ≤ (2 * 2 ^ ((x.n + 1) / 2)) * 2 ^ (x.n / 2) :=
          Nat.mul_le_mul (by nlinarith) hn_le
        _ = 2 * 2 ^ x.n := by rw [Nat.mul_assoc, hsplit]
      have hterm := Nat.mul_le_mul_right (W + 1) (Nat.mul_le_mul_left 21 hprod)
      dsimp only [M, K, W, E, P] at hE_raw hterm ⊢
      nlinarith
  have hE_sz : E.size ≤ 10 * P := by
    have h1 := (Nat.size_le_size hE_le).trans (Nat.size_mul_le _ _)
    have h2 := Nat.size_mul_le 45 (2 ^ x.n + 1)
    have h45 : (45 : ℕ).size = 6 := by decide
    have h2n_sz : (2 ^ x.n + 1).size ≤ x.n + 2 := Nat.size_le.mpr (by
      have := Nat.one_le_two_pow (n := x.n)
      rw [pow_succ, pow_succ]
      omega)
    have hP_sz := Nat.size_le_self P
    have hP_xn : x.n + 1 ≤ P := by dsimp only [P]; omega
    omega
  rw [symAndThrEvalTime, ite_eq_left ⟨hreg, hw⟩]
  have hP1 : 1 ≤ P := by dsimp only [P]; omega
  calc (2 ^ x.n + E + 1) * (x.n + K + W + E.size + 1) ^ c
      ≤ (46 * (2 ^ x.n + 1) * P) * (11 * P) ^ c :=
        Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) c)
    _ = 46 * 11 ^ c * ((2 ^ x.n + 1) * P ^ (c + 1)) := by
        rw [Nat.mul_pow, pow_succ]
        ring

/-! ### Checked concrete witness -/

private example :
    SymAndThrInstance.countList
      ⟨3, [ [⟨[2, -1, 3], 2⟩, ⟨[-2, 2, -1], -1⟩],
            [⟨[1, 1, -2], 0⟩, ⟨[-1, 3, 1], 1⟩] ]⟩ =
      [0, 0, 1, 1, 1, 0, 1, 2] ∧
    ltfBits ⟨[3, -4], 5⟩ = 4 := by
  decide

end Cslib.Circuits.Boolean.SymAnd
